#!/usr/bin/env python3
"""Restart-safe private staging. Prove2Me's own history is the durable ledger.

Only GETs are repeated. POSTs are never retried automatically. Exact private
source read-back is required before reusing records. Private identifiers stay
in process/runner-temp; the public progress report contains hashes only.
"""
import hashlib
import json
import os
from pathlib import Path
import time
from urllib.parse import quote, urlencode

PUBLISH_BUSY = {"PENDING", "COMPILING"}
PROOF_BUSY = {"PENDING"}
PUBLISH_END = {"PUBLISHED", "FAILED", "ERROR"}
PROOF_END = {"ACCEPTED", "SKETCH_ACCEPTED", "FAILED", "ERROR", "CE", "WA", "SORRY"}
POLL_SECONDS = 25
PER_JOB_SECONDS = 70 * 60
RUN_SECONDS = 320 * 60
MAX_PAGES = 100

class Stop(RuntimeError):
    """Requires inspection; no subsequent POST is attempted."""

class Pause(RuntimeError):
    """A pending request or time budget; resume from the service ledger."""

def require(ok, msg):
    if not ok:
        raise Stop(msg)

def norm(s):
    require(isinstance(s, str), "Missing text in server read-back")
    return s.replace("\r\n", "\n").strip()

def encoded(identifier):
    require(isinstance(identifier, str) and 0 < len(identifier) < 200,
            "Invalid server identifier")
    return quote(identifier, safe="")

def tag_id(identifier):
    return hashlib.sha256(identifier.encode()).hexdigest()[:16]

def identifier(row, keys):
    ids = [row[k] for k in keys if isinstance(row.get(k), str) and row[k]]
    require(ids and len(set(ids)) == 1, "Missing or inconsistent server identifier")
    return ids[0]

def page_rows(api, endpoint, params, keys):
    """Read the full bounded history; never silently accept a truncated list."""
    rows, previous = [], set()
    limit = 100
    for _ in range(MAX_PAGES):
        data = api.call(endpoint + "?" + urlencode({**params,"limit":limit,"offset":len(rows)}))
        if isinstance(data, list):
            part, total = data, None
        else:
            require(isinstance(data,dict), "Unexpected history response")
            choices=[data[k] for k in keys if isinstance(data.get(k),list)]
            require(len(choices)==1, "Unrecognized history list")
            part=choices[0]
            total=data.get("total")
            if total is None and isinstance(data.get("pagination"),dict):
                total=data["pagination"].get("total")
        require(len(part)<=limit and all(isinstance(x,dict) for x in part),"Malformed history page")
        if part:
            sig=hashlib.sha256(json.dumps(part,sort_keys=True).encode()).hexdigest()
            require(sig not in previous,"History pagination repeated; stop before writes")
            previous.add(sig)
        rows.extend(part)
        if total is not None:
            require(isinstance(total,int) and total>=len(rows),"Invalid history total")
            if len(rows)==total:return rows
            require(bool(part),"Incomplete history")
        elif len(part)<limit:
            return rows
    raise Stop("History exceeds safe pagination bound")

class Resume:
    def __init__(self, api, items, env, report, save, *,
                 poll_seconds=POLL_SECONDS, per_job=PER_JOB_SECONDS,
                 run_seconds=RUN_SECONDS, clock=time.monotonic, sleep=time.sleep):
        self.api,self.items,self.env=api,items,env
        self.report,self.save=report,save
        self.clock,self.sleep=clock,sleep
        self.poll_seconds,self.per_job=poll_seconds,per_job
        self.deadline=clock()+run_seconds
        self.report["completed"]=[]
        self.report["events"]=[]
        # Raw IDs remain in this non-uploaded file only. The account's history
        # provides the same IDs on a fresh runner after a cancellation.
        self.journal={}
        self.journal_file=None
        if os.environ.get("RUNNER_TEMP"):
            self.journal_file=Path(os.environ["RUNNER_TEMP"])/"prove2me-private-journal.json"

    def event(self, item, phase, status, ident=None):
        name=item["name"]
        entry={"name":name,"phase":phase,"status":status}
        if ident:
            entry["reference_hash"]=tag_id(ident)
            self.journal[name+":"+phase]=ident
        self.report["current"]=entry
        self.report["events"].append(entry)
        if self.journal_file:
            fd=os.open(str(self.journal_file),os.O_WRONLY|os.O_CREAT|os.O_TRUNC,0o600)
            with os.fdopen(fd,"w") as f: json.dump(self.journal,f)
        self.save()
        print(f"{name}: {phase} {status}",flush=True)

    def budget(self):
        if self.clock()>=self.deadline:
            raise Pause("Run budget exhausted; resume using existing account history")

    def poll(self,item,path,phase,ident,good,busy,terminal):
        end=min(self.deadline,self.clock()+self.per_job)
        last=None
        while self.clock()<end:
            row=self.api.call(path)
            status=row.get("status")
            if status!=last:
                # Do not print an unknown, arbitrary string returned by a server.
                require(status==good or status in busy or status in terminal,
                        item["name"]+": unrecognized "+phase+" status")
                self.event(item,phase,status,ident)
                last=status
            if status==good:return row
            require(status in busy,item["name"]+": "+phase+" terminal "+str(status)+"; inspect server history")
            self.sleep(min(self.poll_seconds,max(0,end-self.clock())))
        self.event(item,phase,"still-pending-at-deadline",ident)
        raise Pause(item["name"]+": existing "+phase+" may still be running; no resubmission")

    def get_record(self,item):
        rows=self.api.lookup(item)
        return rows[0] if rows else None

    def validate_record(self,item,row):
        k=item["kind"]; req=item["request"]; name=item["name"]
        require(row.get(k+"_name")==name,name+": exact name mismatch")
        require(row.get("visibility")=="private" and row.get("mathlib_rev")==self.env,
                name+": visibility or environment mismatch")
        require(not row.get("deprecated_at") and not row.get("deprecated"),
                name+": existing record deprecated")
        for field in (("definition",) if k=="definition" else ("preamble","formal_statement")):
            require(norm(row.get(field))==norm(req[field]),name+": existing "+field+" mismatch")
        require(norm(row.get("source"))==norm(req["source"]),name+": existing source attribution mismatch")
        require(norm(row.get(k+"_title"))==norm(req[k+"_title"]),name+": existing title mismatch")
        require(norm(row.get("natural_language_statement"))==norm(req["natural_language_statement"]),
                name+": existing mathematical description mismatch")
        require(set(row.get("tags") or [])==set(req["tags"]),name+": existing tags mismatch")
        return identifier(row,(k+"_id",))

    def history(self,item):
        name=item["name"]; k=item["kind"]
        jobs=page_rows(self.api,"/publish-jobs",{"kind":"definition" if k=="definition" else "problem"},
                       ("jobs","publish_jobs","items","results"))
        result=[]
        for j in jobs:
            if name not in (j.get("definition_name"),j.get("theorem_name"),j.get("name")):
                continue
            env=j.get("mathlib_rev") or j.get("env")
            if env and env!=self.env: continue
            jid=identifier(j,("id","job_id"))
            detail=self.api.call("/publish-jobs/"+encoded(jid))
            require(identifier(detail,("id","job_id"))==jid,name+": history ID mismatch")
            actual=detail.get("mathlib_rev") or detail.get("env")
            if actual and actual!=self.env:continue
            require(name in (detail.get("definition_name"),detail.get("theorem_name"),detail.get("name")),
                    name+": job name mismatch")
            require(detail.get("status") in PUBLISH_BUSY|PUBLISH_END,
                    name+": unrecognized publish-job state")
            result.append((jid,detail))
        return result

    def validate_job(self,item,detail):
        name=item["name"]; req=item["request"]; k=item["kind"]
        require(detail.get("visibility")=="private" or
                (detail.get("visibility") is None and detail.get("private") is True),
                name+": cannot establish existing job is private")
        body=detail.get("definition") if k=="definition" else detail.get("preamble")
        if body is None:body=detail.get("definitions")
        field="definition" if k=="definition" else "preamble"
        require(norm(body)==norm(req[field]),name+": existing queued code mismatch")
        if k=="theorem":
            require(norm(detail.get("formal_statement"))==norm(req["formal_statement"]),
                    name+": existing queued statement mismatch")
        require(norm(detail.get("source"))==norm(req["source"]),name+": existing queued source mismatch")

    def create_or_resume(self,item):
        self.budget()
        name=item["name"]; k=item["kind"]; req=item["request"]
        require(req["private"] is True and req["env"]==self.env,"Public or mismatched environment write forbidden")
        record=self.get_record(item)
        jobs=self.history(item)
        active=[(j,d) for j,d in jobs if d["status"] in PUBLISH_BUSY]
        published=[(j,d) for j,d in jobs if d["status"]=="PUBLISHED"]
        require(len(active)<=1 and len(published)<=1,name+": multiple active or published jobs; inspect manually")
        if record is not None:
            rid=self.validate_record(item,record)
            require(not active,name+": existing record plus active job; inspect manually")
            require(len(published)==1,name+": existing record not attributable to this account's publish history")
            jid,d=published[0]
            reported=d.get(k+"_id") or d.get("theorem_id")
            if reported is not None:
                require(reported==rid,name+": published record ID mismatch")
            self.event(item,"publish","reused-verified-record",jid)
            return record,rid
        if published:
            raise Pause(name+": published job is not yet visible; do not create another")
        if active:
            jid,detail=active[0]
            self.validate_job(item,detail)
            self.event(item,"publish","resuming-existing-job",jid)
        else:
            # Terminal failed jobs require a deliberate repair or explicit
            # reconciliation. Do not automatically retry a rejected write.
            require(not jobs,name+": prior terminal publish attempt needs inspection")
            self.budget()
            self.event(item,"publish","intent")
            try:
                ans=self.api.call("/submit-definition" if k=="definition" else "/submit-problem","POST",req)
                require(not ans.get("errors"),name+": publish request rejected")
                jid=ans.get("job_id") or identifier(ans["jobs"][0],("job_id","id"))
                encoded(jid)
            except Exception:
                self.event(item,"publish","ambiguous-or-rejected-write")
                raise Stop(name+": publish write not confirmed; inspect history before resuming") from None
            self.event(item,"publish","queued",jid)
        result=self.poll(item,"/publish-jobs/"+encoded(jid),"publish",jid,
                         "PUBLISHED",PUBLISH_BUSY,PUBLISH_END)
        require(result.get("visibility")=="private",name+": publish visibility mismatch")
        record=self.get_record(item)
        if not record:raise Pause(name+": published job not visible yet")
        rid=self.validate_record(item,record)
        reported=result.get(k+"_id") or result.get("theorem_id")
        if reported is not None:require(reported==rid,name+": published ID mismatch")
        self.event(item,"publish","verified-record",jid)
        return record,rid

    def exact_solution(self,sub,item):
        raw=self.api.call("/submissions/"+encoded(sub)+"/solution")
        require(norm(raw.get("content"))==norm(item["solution"]),
                item["name"]+": existing proof source differs")

    def proof_or_resume(self,item,record,rid):
        name=item["name"]
        attempts=page_rows(self.api,"/theorems/"+encoded(rid)+"/submissions",{},
                           ("submissions",))
        for s in attempts:
            require(s.get("theorem_id")==rid,name+": foreign proof history entry")
            require(s.get("status") in PROOF_BUSY|PROOF_END,name+": unknown proof status")
        accepted=[s for s in attempts if s["status"]=="ACCEPTED" and not s.get("deprecated_at")]
        pending=[s for s in attempts if s["status"] in PROOF_BUSY]
        require(len(pending)<=1,name+": multiple pending proofs")
        if record.get("status")=="Proved":
            require(not pending,name+": proved theorem also has a pending proof; inspect")
            matching=[]
            for s in accepted:
                sid=identifier(s,("id","submission_id"))
                raw=self.api.call("/submissions/"+encoded(sid)+"/solution")
                if norm(raw.get("content"))==norm(item["solution"]):
                    matching.append(sid)
            require(bool(matching),name+": Proved without the exact verified solution; inspect")
            self.event(item,"proof","reused-exact-accepted",matching[0])
            return
        require(record.get("status")=="Open",name+": unexpected theorem status")
        if accepted:
            raise Pause(name+": accepted proof and theorem status not synchronized")
        if pending:
            sid=identifier(pending[0],("id","submission_id"))
            self.exact_solution(sid,item)
            self.event(item,"proof","resuming-existing-proof",sid)
        else:
            require(not attempts,name+": prior proof attempt needs inspection; no automatic retry")
            self.budget()
            self.event(item,"proof","intent")
            try:
                ans=self.api.proof(rid,item["solution"],item["explanation"])
                sid=identifier(ans,("submission_id","id"))
                encoded(sid)
            except Exception:
                self.event(item,"proof","ambiguous-or-rejected-write")
                raise Stop(name+": proof write not confirmed; inspect history before resuming") from None
            self.event(item,"proof","queued",sid)
        result=self.poll(item,"/verify?"+urlencode({"submission_id":sid}),"proof",sid,
                         "ACCEPTED",PROOF_BUSY,PROOF_END)
        require(result.get("theorem_id")==rid,name+": accepted proof target mismatch")
        self.exact_solution(sid,item)
        row=self.get_record(item)
        if not row:raise Pause(name+": proved record not visible yet")
        require(self.validate_record(item,row)==rid,name+": theorem ID changed")
        if row.get("status")!="Proved":raise Pause(name+": proof accepted; waiting for Proved status")
        self.event(item,"proof","verified-accepted",sid)

    def run(self):
        for item in self.items:
            record,rid=self.create_or_resume(item)
            if item["kind"]=="theorem":
                self.proof_or_resume(item,record,rid)
            self.report["completed"].append(item["name"])
            self.event(item,"node","complete",rid)
        self.report["status"]="all-private-verified"
        self.save()
        print("All four definitions and nine theorem proofs verified privately.",flush=True)
