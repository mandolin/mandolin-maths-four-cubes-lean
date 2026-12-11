#!/usr/bin/env python3
"""Audit the accepted private proof tree; curate only a PRIVATE Draft proposal.

No submit-proposal, make-public, share, anonymous-link, proof submission, or
theorem/definition creation endpoint is available in this program.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
from urllib.parse import urlencode
from prove2me_upload import API, ENV, TOOLCHAIN, prepare, ARCHIVE_SHA
from prove2me_resume import Resume, page_rows, identifier, encoded, norm, require, Stop
from prove2me_mission_metadata import NAME, GOAL, READING_ORDER, DESCRIPTION, MILESTONES

class PrivateAPI(API):
    def call(self,path,method="GET",obj=None,**kwargs):
        if method=="GET":
            pass
        elif method=="POST" and path=="/agent/refresh":
            pass
        elif method=="POST" and path=="/mission-proposals":
            require(isinstance(obj,dict) and obj.get("visibility")=="private",
                    "Proposal must be explicitly private")
        elif method=="POST" and re.fullmatch(r"/mission-proposals/[A-Za-z0-9%_-]+/items",path):
            require(isinstance(obj,dict) and obj.get("kind")=="reference",
                    "Only existing references allowed")
        elif method=="POST" and re.fullmatch(r"/mission-proposals/[A-Za-z0-9%_-]+/milestones",path):
            pass
        elif method=="PATCH" and re.fullmatch(r"/mission-proposals/[A-Za-z0-9%_-]+",path):
            require(obj.get("visibility","private")=="private","Public visibility prohibited")
        else:
            raise Stop("Write endpoint forbidden in mission preparation")
        return super().call(path,method,obj,**kwargs)

def validate_metadata(items):
    by={item["name"]:item for item in items}
    require(len(by)==13 and set(READING_ORDER)==set(by) and len(READING_ORDER)==13,"Wrong reference inventory")
    require(by[GOAL]["kind"]=="theorem" and set(MILESTONES)=={i["name"] for i in items if i["kind"]=="theorem"}-{GOAL},
            "Wrong goal or milestones")
    require(all(by[n]["kind"]=="definition" for n in READING_ORDER[:4]),"Definitions must come first")
    seen=set()
    for n in READING_ORDER:
        require(set(by[n].get("children",[]))<=seen,"Reading order not topological")
        seen.add(n)
    require(READING_ORDER[-1]==GOAL,"Goal must conclude proof path")
    return by

def imports(item):
    body=item["request"].get("definition","") if item["kind"]=="definition" else item["solution"]
    return set(re.findall(r"^import Definitions\.Def_(\S+)",body,re.M))

def audit_tree(api,items,by,report,save):
    ids,accepted,records={}, {}, {}
    audit=Resume(api,items,ENV,{},lambda:None)
    for item in items:
        name=item["name"]; k=item["kind"]
        rows=api.lookup(item)
        require(len(rows)==1,name+": expected existing private record")
        row=rows[0]; rid=audit.validate_record(item,row)
        ids[name]=rid; records[name]=row
        require(len(set(ids.values()))==len(ids),"Duplicate platform record ID")
        jobs=audit.history(item)
        pub=[(j,d) for j,d in jobs if d["status"]=="PUBLISHED"]
        require(len(pub)==1 and not any(d["status"] in {"PENDING","COMPILING"} for _,d in jobs),
                name+": unexpected publication history")
        reported=pub[0][1].get(k+"_id") or pub[0][1].get("theorem_id")
        if reported is not None:require(reported==rid,name+": inconsistent publish receipt")
        if k=="theorem":
            require(row.get("status")=="Proved",name+": theorem is not Proved")
            attempts=page_rows(api,"/theorems/"+encoded(rid)+"/submissions",{},("submissions",))
            require(not any(s.get("status")=="PENDING" for s in attempts),name+": pending proof")
            matches=[]
            for s in attempts:
                require(s.get("theorem_id")==rid,name+": proof history target mismatch")
                if s.get("status")!="ACCEPTED" or s.get("deprecated_at"):continue
                sid=identifier(s,("id","submission_id"))
                raw=api.call("/submissions/"+encoded(sid)+"/solution")
                if norm(raw.get("content"))==norm(item["solution"]):matches.append(sid)
            require(len(matches)==1,name+": exactly one accepted matching solution required")
            accepted[name]=matches[0]
        print("AUDIT matched private "+k+": "+name,flush=True)
        report["matched"].append({"name":name,"kind":k,"proof":k=="theorem"})
        save()
    id_names={v:k for k,v in ids.items()}
    graph={}
    # The accepted solution source is the exact server-side import evidence.
    # Inspect the platform's recorded decomposition for that very submission.
    for item in items:
        name=item["name"]
        defs=imports(item)
        require(defs<={n for n,i in by.items() if i["kind"]=="definition"},
                name+": unknown definition import")
        children=set(item.get("children",[]))
        graph[name]={"theorems":sorted(children),"definitions":sorted(defs)}
        if item["kind"]=="definition":continue
        pre=set(re.findall(r"^import Definitions\.Def_(\S+)",item["request"]["preamble"],re.M))
        require(pre<=defs,name+": declaration imports not covered by solution")
        path="/theorems/"+encoded(ids[name])+"/decompositions"
        d=api.call(path)
        ds=d.get("decompositions") if isinstance(d,dict) else None
        require(isinstance(ds,list),name+": unrecognized decomposition response")
        matches=[x for x in ds if x.get("submission_id")==accepted[name]]
        require(len(matches)<=1,name+": duplicate decomposition")
        got_t,got_d=set(),set()
        for x in (matches[0].get("children",[]) if matches else []):
            key="theorem_id" if x.get("theorem_id") else "definition_id"
            ref=x.get(key)
            require(ref in id_names,name+": external dependency in server decomposition")
            dep=id_names[ref]
            require(by[dep]["kind"]==("theorem" if key=="theorem_id" else "definition"),name+": dependency kind mismatch")
            require(not x.get("deprecated_at") and x.get("mathlib_rev",ENV)==ENV,
                    name+": deprecated or cross-environment dependency")
            if key=="theorem_id":
                require(x.get("status")=="Proved",name+": non-proved dependency")
                got_t.add(dep)
            else:got_d.add(dep)
        # All direct theorem dependencies must appear in the accepted
        # decomposition. Definitions can be transitive or omitted by UI.
        graph[name]["server_theorem_edges"]=sorted(got_t)
        graph[name]["server_definition_edges"]=sorted(got_d)
        report["graph"]=graph
        save()
        require(got_t==children,name+": server theorem edges disagree with exact accepted proof imports")
        allowed=set(defs)
        work=list(defs)
        while work:
            dname=work.pop()
            for extra in imports(by[dname])-allowed:
                allowed.add(extra);work.append(extra)
        require(got_d<=allowed,name+": unexpected definition edge")
        print("AUDIT dependencies: "+name+"; "+str(len(got_t))+" theorem edges, "+str(len(defs))+" direct definition imports",flush=True)
    # Every one of the nine theorem nodes must be reachable from the goal.
    reachable=set()
    pending=[GOAL]
    while pending:
        n=pending.pop()
        if n in reachable:continue
        reachable.add(n)
        pending.extend(graph[n]["theorems"]+graph[n]["definitions"])
    require(reachable==set(by),"Root dependency tree does not cover all 13 references")
    report["audit"]={"status":"passed","definitions":4,"theorems":9,"accepted_exact_proofs":9,
                     "theorem_edges":sum(len(x["theorems"]) for x in graph.values()),
                     "direct_definition_imports":sum(len(x["definitions"]) for x in graph.values()),
                     "root_closure":len(reachable),"all_private":True}
    save()
    return ids

def field_ids(api):
    rows=page_rows(api,"/fields",{"q":"number"},("fields",))
    matches=[r for r in rows if r.get("slug")=="number-theory" or r.get("name","").casefold()=="number theory"]
    require(len(matches)==1,"No unique established Number Theory field; no new public field will be created")
    return [identifier(matches[0],("id",))]

def proposal_detail(api,pid):
    return api.call("/mission-proposals/"+encoded(pid))

def validate_proposal(p,ids,fields):
    require(p.get("name")==NAME and p.get("visibility")=="private",
            "Existing proposal is not the intended private draft")
    require(p.get("status")=="Draft","Proposal is not editable Draft")
    require(p.get("mission_type")=="ResearchPaper","Wrong proposal type")
    require((p.get("env") or p.get("mathlib_rev"))==ENV,"Proposal environment mismatch")
    require(norm(p.get("description"))==norm(DESCRIPTION),"Proposal description differs")
    require({f["id"] for f in p.get("fields",[])}==set(fields),"Proposal field mismatch")
    rows=p.get("items")
    require(isinstance(rows,list),"Missing proposal items")
    known=set(ids.values())
    require(all(i.get("kind")=="reference" and i.get("theorem_id") in known for i in rows),
            "Unexpected draft or foreign reference in proposal")
    result={i["theorem_id"]:identifier(i,("id","item_id")) for i in rows}
    require(len(result)==len(rows),"Duplicate reference item")
    return result

def organize(api,ids,report,save):
    fields=field_ids(api)
    # Never create a second mission for this paper.
    live=page_rows(api,"/missions",{"q":"Four-Cube Equation"},("missions",))
    require(not any(m.get("name")==NAME or any(g.get("theorem_id")==ids[GOAL] for g in m.get("goals",[])) for m in live),
            "A live mission already exists; inspect rather than duplicate")
    drafts=page_rows(api,"/mission-proposals",{},("proposals","mission_proposals","items","results"))
    matches=[p for p in drafts if p.get("name")==NAME]
    require(len(matches)<=1,"Duplicate existing proposal name")
    if matches:
        pid=identifier(matches[0],("id",))
        print("Reusing existing proposal, subject to exact read-back checks",flush=True)
    else:
        p=api.call("/mission-proposals","POST",{"name":NAME,"description":DESCRIPTION,
                   "mission_type":"ResearchPaper","field_ids":fields,"env":ENV,"visibility":"private"})
        pid=identifier(p,("id",))
        print("Private proposal created; not submitted or launched",flush=True)
    path="/mission-proposals/"+encoded(pid)
    report["proposal_reference_hash"]=hashlib.sha256(pid.encode()).hexdigest()[:16]
    p=proposal_detail(api,pid)
    existing=validate_proposal(p,ids,fields)
    report["status"]="private-draft-created"
    save()
    for name in READING_ORDER:
        rid=ids[name]
        if rid not in existing:
            api.call(path+"/items","POST",{"kind":"reference","theorem_id":rid})
            p=proposal_detail(api,pid)
            existing=validate_proposal(p,ids,fields)
            require(rid in existing,name+": proposal reference missing after create")
        print("PROPOSAL reference verified: "+name,flush=True)
        report["references"]=len(existing);save()
    require(len(existing)==13,"Incomplete reference inventory")
    order=[existing[ids[n]] for n in READING_ORDER]
    goals=[existing[ids[GOAL]]]
    if p.get("item_order")!=order or p.get("goal_item_ids")!=goals:
        api.call(path,"PATCH",{"goal_item_ids":goals,"item_order":order})
        p=proposal_detail(api,pid)
    require(validate_proposal(p,ids,fields)==existing,"Proposal reference set changed")
    require(p.get("goal_item_ids")==goals and p.get("item_order")==order,"Goal or item order mismatch")
    # Read current milestones before each non-idempotent edit. POST on this
    # endpoint is documented as upsert; still never retry ambiguous writes.
    def read_milestones():
        x=api.call(path+"/milestones")
        rows=x if isinstance(x,list) else x.get("milestones")
        require(isinstance(rows,list),"Unrecognized proposal milestone list")
        by_item={identifier(m,("item_id",)):m for m in rows}
        require(len(by_item)==len(rows),"Duplicate milestone")
        return by_item
    def validate_milestone(row,title,desc):
        # The proposal write schema names milestone_title, while the
        # read schema can use the live-milestone title field. Normalize
        # only documented field aliases, not the actual stored text.
        fields=(("title","milestone_title"),("description","milestone_description"))
        wanted=(title,desc)
        for aliases,expected in zip(fields,wanted):
            texts=[row[k] for k in aliases if isinstance(row.get(k),str)]
            if not texts or not all(norm(v)==norm(expected) for v in texts):
                diagnostic={k:{"length":len(row[k]),"matches_expected":norm(row[k])==norm(expected)}
                            for k in aliases if isinstance(row.get(k),str)}
                print("MILESTONE_TEXT_CHECK="+json.dumps({
                    "fields":sorted(k for k in row if re.fullmatch(r"[a-z_]{1,40}",k)),
                    "expected_field":aliases[0],"comparison":diagnostic}),flush=True)
                raise Stop("Milestone text read-back differs; do not overwrite")
    desired={existing[ids[n]]:MILESTONES[n] for n in READING_ORDER if n in MILESTONES}
    current=read_milestones()
    require(set(current)<=set(desired),"Unexpected existing milestone")
    for iid,(title,desc) in desired.items():
        old=current.get(iid)
        if old is None:
            api.call(path+"/milestones","POST",{"item_id":iid,"milestone_title":title,"milestone_description":desc})
        else:
            validate_milestone(old,title,desc)
    current=read_milestones()
    require(set(current)==set(desired),"Incomplete milestone list")
    for iid,(title,desc) in desired.items():
        validate_milestone(current[iid],title,desc)
    p=proposal_detail(api,pid)
    require(validate_proposal(p,ids,fields)==existing and p.get("goal_item_ids")==goals and p.get("item_order")==order,
            "Final proposal structure changed")
    report["proposal"]={"name":NAME,"status":"Draft","visibility":"private","references":13,
                        "goals":1,"goal_name":GOAL,"milestones":8,"reading_order":READING_ORDER,
                        "submitted":False,"released":False,"shared":False}
    report["status"]="private-proposal-ready-for-human-audit"
    save()
    print("PRIVATE_PROPOSAL_READY: 13 references, one goal, eight milestones; Draft; no launch or release.",flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--prior-archive",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--mode",choices=["offline","audit","organize-private"],default="offline")
    args=p.parse_args()
    items,port=prepare(args.archive,args.prior_archive)
    by=validate_metadata(items)
    args.out.mkdir(parents=True,exist_ok=True)
    report={"archive_sha256":ARCHIVE_SHA,"mode":args.mode,"status":"offline-checked","matched":[],
            "public_release":False}
    def save():
        tmp=args.out/"status.tmp"
        tmp.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
        tmp.replace(args.out/"status.json")
    save()
    (args.out/"mission-description.md").write_text(DESCRIPTION+"\n",encoding="utf-8")
    (args.out/"mission-milestones.json").write_text(json.dumps(MILESTONES,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
    print("Offline payload and topological reading-order checks passed.",flush=True)
    if args.mode=="offline":return
    try:
        api=PrivateAPI()
        profile=api.call("/me")
        print("Authenticated; licensing status:",(profile.get("licensing") or {}).get("status"),flush=True)
        require(any(e["mathlib_rev"]==ENV and e["toolchain"]==TOOLCHAIN for e in api.call("/environments")["environments"]),
                "Live environment changed")
        ids=audit_tree(api,items,by,report,save)
        report["status"]="server-audit-passed";save()
        print("SERVER_AUDIT_PASS="+json.dumps(report["audit"]),flush=True)
        if args.mode=="organize-private":organize(api,ids,report,save)
    except (Stop,RuntimeError) as e:
        report["status"]="inspection-required"
        report["reason"]=str(e);save()
        print("STOP: "+str(e),flush=True)
        raise SystemExit(1) from None
    except Exception as e:
        # Avoid leaking response data or private IDs into the public run.
        report["status"]="unexpected-response"
        report["exception_type"]=type(e).__name__;save()
        print("STOP: unexpected API/schema response; inspect safely before retrying: "+type(e).__name__,flush=True)
        raise SystemExit(1) from None

if __name__=="__main__":
    main()
