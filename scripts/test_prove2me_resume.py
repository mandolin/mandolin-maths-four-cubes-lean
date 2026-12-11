#!/usr/bin/env python3
"""Credential-free regression tests for the private upload state machine."""
import copy
import unittest
from urllib.parse import urlsplit, parse_qs
from prove2me_resume import Resume, Stop, Pause

ENV="pinned-env"

def payload(kind,name):
    req={kind+"_name":name,kind+"_title":name,
         "source":"fixed source","natural_language_statement":"statement",
         "tags":["number-theory"],"env":ENV,"private":True}
    if kind=="definition":req["definition"]="def exampleValue := 1\n"
    else:req.update(preamble="import Mathlib\n",formal_statement="theorem example : True := by sorry\n")
    return {"name":name,"kind":kind,"request":req,
            "solution":"theorem solution : True := by trivial\n","explanation":"Proof."}

class Fake:
    def __init__(self,items):
        self.items={i["name"]:i for i in items}
        self.records={}; self.jobs={}; self.attempts={}; self.posts=[]
        self.pending_forever=False; self.counter=0
    def next_id(self):
        self.counter+=1;return "fake-"+str(self.counter)
    def lookup(self,item):
        return [copy.deepcopy(self.records[item["name"]])] if item["name"] in self.records else []
    def publish(self,item,status="PENDING"):
        k=item["kind"];n=item["name"];jid=self.next_id()
        d={**item["request"],"id":jid,"kind":"definition" if k=="definition" else "problem",
           "visibility":"private","mathlib_rev":ENV,"status":status}
        self.jobs[jid]=d
        if status=="PUBLISHED":self.finish(jid)
        return jid
    def finish(self,jid):
        d=self.jobs[jid]
        k="definition" if d["kind"]=="definition" else "theorem"
        name=d[k+"_name"]
        rid=d.get(k+"_id",self.next_id())
        d[k+"_id"]=rid;d["status"]="PUBLISHED"
        self.records[name]={**d,k+"_id":rid,"status":"Open" if k=="theorem" else "PUBLISHED"}
    def proof(self,rid,solution,explanation):
        self.posts.append(("proof",rid))
        sid=self.next_id();self.attempts[sid]={"id":sid,"theorem_id":rid,"status":"PENDING","content":solution}
        return {"submission_id":sid}
    def call(self,path,method="GET",obj=None):
        url=urlsplit(path);p=url.path;q=parse_qs(url.query)
        if method=="POST":
            self.posts.append((p,obj))
            k="definition" if p=="/submit-definition" else "theorem"
            j=self.publish(self.items[obj[k+"_name"]])
            return {"job_id":j}
        if p=="/publish-jobs":
            jobs=[copy.deepcopy(x) for x in self.jobs.values() if x["kind"]==q["kind"][0]]
            return {"jobs":jobs,"total":len(jobs)}
        if p.startswith("/publish-jobs/"):
            jid=p.rsplit("/",1)[1]
            # When queried by the poller, progress the same existing job.
            if self.jobs[jid]["status"]=="PENDING" and not self.pending_forever:self.finish(jid)
            return copy.deepcopy(self.jobs[jid])
        if p.startswith("/theorems/") and p.endswith("/submissions"):
            rid=p.split("/")[2];xs=[s for s in self.attempts.values() if s["theorem_id"]==rid]
            return {"submissions":copy.deepcopy(xs),"total":len(xs)}
        if p.startswith("/submissions/") and p.endswith("/solution"):
            return {"content":self.attempts[p.split("/")[2]]["content"]}
        if p=="/verify":
            s=self.attempts[q["submission_id"][0]]
            if not self.pending_forever:
                s["status"]="ACCEPTED"
                for r in self.records.values():
                    if r.get("theorem_id")==s["theorem_id"]:r["status"]="Proved"
            return copy.deepcopy(s)
        raise AssertionError("Unexpected simulated request: "+p)

class Tests(unittest.TestCase):
    def session(self,api,items,seconds=10):
        report={}; now=[0.]
        def sleep(n):now[0]+=n
        return Resume(api,items,ENV,report,lambda:None,poll_seconds=1,
                      per_job=seconds,run_seconds=100,clock=lambda:now[0],sleep=sleep),report
    def test_existing_definition_and_new_theorem(self):
        d,t=payload("definition","D"),payload("theorem","T")
        a=Fake([d,t]);a.publish(d,"PUBLISHED")
        s,r=self.session(a,[d,t]);s.run()
        self.assertEqual(r["completed"],["D","T"])
        self.assertEqual([x[0] for x in a.posts],["/submit-problem","proof"])
        a.posts=[]
        s,r=self.session(a,[d,t]);s.run()
        self.assertEqual(a.posts,[])
        self.assertEqual(r["status"],"all-private-verified")
    def test_resume_inflight_publish_timeout(self):
        d=payload("definition","D");a=Fake([d]);a.pending_forever=True
        a.publish(d)
        s,r=self.session(a,[d],seconds=3)
        with self.assertRaises(Pause):s.run()
        self.assertEqual(a.posts,[])
        self.assertEqual(r["current"]["status"],"still-pending-at-deadline")
        # Complete the original job, then restart from the server ledger.
        a.pending_forever=False;a.finish(next(iter(a.jobs)))
        s,r=self.session(a,[d]);s.run()
        self.assertEqual(a.posts,[])
    def test_resume_inflight_proof(self):
        t=payload("theorem","T");a=Fake([t]);a.publish(t,"PUBLISHED")
        rid=a.records["T"]["theorem_id"]
        a.proof(rid,t["solution"],t["explanation"]);a.posts=[]
        s,r=self.session(a,[t]);s.run()
        self.assertEqual(a.posts,[])
        self.assertEqual(r["status"],"all-private-verified")
    def test_conflicting_definition_stops(self):
        d=payload("definition","D");a=Fake([d]);a.publish(d,"PUBLISHED")
        a.records["D"]["definition"]="def different := 2"
        s,r=self.session(a,[d])
        with self.assertRaises(Stop):s.run()
        self.assertEqual(a.posts,[])
    def test_proved_but_different_proof_stops(self):
        t=payload("theorem","T");a=Fake([t]);a.publish(t,"PUBLISHED")
        a.proof(a.records["T"]["theorem_id"],"different proof","")
        for v in a.attempts.values():v["status"]="ACCEPTED"
        a.records["T"]["status"]="Proved";a.posts=[]
        s,r=self.session(a,[t])
        with self.assertRaises(Stop):s.run()
        self.assertEqual(a.posts,[])
    def test_terminal_job_does_not_resubmit(self):
        d=payload("definition","D");a=Fake([d]);a.publish(d,"FAILED")
        s,r=self.session(a,[d])
        with self.assertRaises(Stop):s.run()
        self.assertEqual(a.posts,[])
    def test_no_public_write(self):
        d=payload("definition","D");d["request"]["private"]=False;a=Fake([d])
        s,r=self.session(a,[d])
        with self.assertRaises(Stop):s.run()
        self.assertEqual(a.posts,[])

if __name__=="__main__":
    unittest.main()
