#!/usr/bin/env python3
"""Prepare and optionally stage the exact validated FourCubes payload privately.

No public publishing endpoint is implemented. No credential is stored on disk.
Write requests are never retried automatically. A collision or ambiguous
response stops the run for reconciliation with the account's publish history.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zipfile
from prove2me_cross_version import compare as compare_port

BASE = "https://prove2.me/api/v1"
SOURCE_COMMIT = "654c1e2b3b4821971a741781142a89a53731413a"
STAGE_COMMIT = "5a99186cc5dc6592fd5a67541e0c7504b97d348b"
ARCHIVE_SHA = "5e85e2d4f1c49cc48e5f70c6689af70d7be29e55c1afbb4b524e79246c462da7"
ENV = "0df444a360eaa60ab8c11dca51a86af692955474"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
PAPER = "Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1"
ROOT = "https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/" + SOURCE_COMMIT + "/"
TAG = "mandolin-four-cubes"
TAGS = ["number-theory", "diophantine-equations", "polynomial-parametrization", TAG]
PROVENANCE = "\n\nSource: " + PAPER + ". Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here."
ROT = r"The rotation is $\rho(x,y,z,w)=(x,z,w,y)$; $\rho^2(x,y,z,w)=(x,w,y,z)$."
MAP = r"Let $G:\mathbb Z^{11}\to\mathbb Z^4$ denote the concrete map formula in the linked definition module, with integer parameters $(u,v,n,r_1,s_1,r_2,s_2,r_3,s_3,t,k)$ as in equations (1)–(2) of the preprint. All eleven inputs are unrestricted."
DEFS = {
    "Forward": ("The eleven-parameter four-cube map and arithmetic", r"Coefficient-pair arithmetic in the basis $1,\omega$, where $\omega^2=-1-\omega$, and the structures for eleven parameters, triples and ordered quadruples. Defines the concrete polynomial map $G$, its six factors, its auxiliary cubic and recovery vector, the sum of four cubes, and the rotation of the last three coordinates. This is the formula of Section 1; the other arithmetic definitions support its proof.", "Section 1, equations (1)–(2), and Section 3"),
    "CommonFactor": ("Integer content and the three recovery factors", r"Defines $\gcd(a,b,c)=\gcd(a,\gcd(b,c))$ using the nonnegative integer gcd, the content of a quadruple, and recovery quantities for $v=(a,b,c)$: $h=a-b$, $P=a^2+ab+b^2$, $J=c(a+b-c)$, $Q=P-3J$, and $d_1=\gcd(c,P)$, $d_2=\gcd(a+b-c,P)$, $d_3=\gcd(h,a^2-ac+c^2)$. These quantities encode the exact common-factor theorem.", "Section 3"),
    "Ordered": ("Good order for an integer four-cube solution", r"For an ordered integer quadruple $(x,y,z,w)$, GoodOrder means $x+y\equiv0\pmod3$, $x+z\equiv-y-w\pmod3$, and $x+z\not\equiv0\pmod3$. Includes residue helpers for proving that one of the three cyclic orders has this property.", "Section 2"),
    "EisensteinNorm": ("Eisenstein norm and congruence kernel", r"For an Eisenstein coefficient pair $(a,b)$ representing $a+b\omega$, defines its norm $a^2-ab+b^2$, an integer nearest-quotient helper, the congruence kernel $d\mid a+zb$, and the determinant of two pairs. These are auxiliary definitions used in the norm-direction lemma.", "Section 4"),
}
NODES = {
    "FourCubes.formula_cubeSum": ("Soundness of the eleven-parameter four-cube map", MAP+r" Every value $G(p)=(x,y,z,w)$ satisfies $$x^3+y^3+z^3+w^3=0.$$ This holds also when norm factors vanish or $k=0$. It is the soundness half of the finite polynomial cover.", "Section 1", "Prove the auxiliary cubic identity and the polynomial identity relating the reconstructed cubic to G. Cancel the nonzero polynomial in the multivariate polynomial ring, then specialize to arbitrary integer inputs, including zero norm factors."),
    "FourCubes.formula_of_recovered_cubic": ("Cancellation of the recovered common factor", MAP+r" Let $p$ be a parameter tuple, $q$ an integer quadruple, $D$ the product of its three parameter norms, and $R$ its recovery vector. If $D\ne0$ and $F(R)=Dq$ for the defined auxiliary cubic $F$, then $G(p)=kq$. This connects the integer lift to exact coordinate recovery.", "Section 5", "Use the factorization identity D G(p) = k F(R), substitute the assumed recovered cubic, and cancel the same nonzero integer D in every coordinate."),
    "FourCubes.Recovery.cubic_content": ("Exact content of the auxiliary cubic", r"Let $v=(a,b,c)\in\mathbb Z^3$ with $\gcd(a,b,c)=1$, $h=a-b>0$ and $3\nmid h$. For the auxiliary cubic $F(v)$ and the three gcd factors $d_1,d_2,d_3$ defined in the CommonFactor module, $$\operatorname{content}(F(v))=d_1d_2d_3.$$ Moreover all three pairs $(d_1,d_2),(d_1,d_3),(d_2,d_3)$ are coprime. This gives the full integer common factor and enables simultaneous congruence reconstruction.", "Section 3, Common factor theorem", "Relate the gcd of P and Q to the first two factors, establish coprimality with the height, and use the integer coordinate identities to determine the content including prime-power multiplicities."),
    "FourCubes.Recovery.exists_good_order": ("Existence of a good cyclic order modulo three", r"Let $q=(x,y,z,w)\in\mathbb Z^4$ satisfy $x^3+y^3+z^3+w^3=0$, with not all four coordinates divisible by 3. "+ROT+r" At least one of $q,\rho(q),\rho^2(q)$ satisfies GoodOrder as defined in the Ordered module. This permits the subsequent ratio recovery.", "Section 2", "Use the signed residues of cubes modulo 9, derive the residue balance, verify the finite residue-order cases, and lift the selected order back to the integer quadruple."),
    "FourCubes.Eisenstein.exists_norm_direction": ("Eisenstein norm-direction lemma for arbitrary positive modulus", r"Write $N(r,s)=r^2+rs+s^2$. For integers $d,m,n$ with $d>0$, $d\mid N(m,n)$ and $\gcd(d,m,n)=1$, there exist integers $r,s,t$ such that $$N(r,s)=d,\quad d\mid m-tr,\quad d\mid n-ts,\quad \gcd(d,s)=1.$$ The result applies to composite moduli and prime powers, not merely primes. It provides the norm pairs used in the lift.", "Section 4, norm-direction lemma", "Use a root of the Eisenstein quadratic modulo d. Choose a nonzero element of least positive norm in the corresponding congruence kernel; Euclidean division and a determinant argument give the exact norm d and the desired congruences."),
    "FourCubes.Recovery.exists_cubic_direction": ("Recovery of a primitive auxiliary cubic direction", r"Let $x=(x_1,x_2,x_3,x_4)\in\mathbb Z^4$ have cube sum zero and satisfy GoodOrder. There is an integer triple $v=(a,b,c)$ such that $h=a-b>0$, $3\nmid h$, $\gcd(a,b,c)=1$, and $$(-x_2-x_4)F(v)=hP(v)x,$$ where $F$ is the defined auxiliary cubic and $P(v)=a^2+ab+b^2$. This is a cleared-denominator direction identity, not yet exact polynomial coverage.", "Sections 2–3", "Rationalize the Eisenstein ratio, reduce its integer numerator and denominator by their gcd, and establish the primitive triple and exact cleared-denominator identity using the cube-sum and GoodOrder hypotheses."),
    "FourCubes.Recovery.exists_lift": ("Simultaneous integer lift of three Eisenstein norm pairs", r"Let $v=(a,b,c)\in\mathbb Z^3$ satisfy $\gcd(a,b,c)=1$, $h=a-b>0$ and $3\nmid h$. Given any integer $k$, there exists an eleven-parameter tuple $p$ whose recovery vector is exactly $v$, whose product of parameter norms is $\operatorname{content}(F(v))$, and whose scale coordinate equals $k$. This is the integer lift that absorbs the common factor before evaluating $G$.", "Section 4", "Invoke the exact content and norm-direction theorems, reconstruct three norm pairs, and use the coprime congruence moduli to choose one simultaneous lift with the prescribed scale."),
    "FourCubes.ordered_solution_preimage": ("Every ordered four-cube solution has a polynomial preimage", MAP+" "+ROT+r" For every ordered integer quadruple $x$ satisfying $\sum_{i=1}^4x_i^3=0$, there exists $p\in\mathbb Z^{11}$ such that $$x=G(p)\ \lor\ x=\rho(G(p))\ \lor\ x=\rho^2(G(p)).$$ This is exact equality, including zero and nonprimitive solutions; it asserts existence, not a computable inverse API.", "Section 5", "Handle zero separately. Reduce a nonzero quadruple to primitive content, select a good rotation, recover its cubic direction, compute the exact content and integer lift, then cancel and restore the scale and original output order."),
    "FourCubes.ordered_four_cube_equation": ("Complete integer polynomial parametrization of the four-cube equation", MAP+" "+ROT+r" For every ordered integer quadruple $x$, $$\sum_{i=1}^4x_i^3=0\ \Longleftrightarrow\ \exists p\in\mathbb Z^{11}:\ x=G(p)\lor x=\rho(G(p))\lor x=\rho^2(G(p)).$$ This answers the finite integer polynomial cover question of Vaserstein (2010), Example 11, for this concrete map. It includes all signs, zero coordinates and all integer scales. Neither a minimum number of maps nor a minimum number of parameters is asserted.", "Section 1, main theorem; Section 5", "Combine the exact preimage theorem with soundness of G and invariance of the cube sum under each of the two rotations. Both directions are proved."),
}

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def norm(s):
    return s.replace("\r\n", "\n").strip()

def prepare(archive, prior_archive):
    require(hashlib.sha256(archive.read_bytes()).hexdigest()==ARCHIVE_SHA, "Validated archive digest mismatch")
    with zipfile.ZipFile(archive) as z:
        require(len(z.namelist())==len(set(z.namelist())), "Duplicate archive entry")
        port_audit=compare_port(prior_archive,z.read,z.namelist())
        read=lambda p:z.read(p).decode("utf-8")
        audit=json.loads(read("validation/PASS.json"))
        require(audit=={"status":"passed","nodes":9,"original_and_staged_type_printouts":"identical","solution_vs_statement":"Lean definitional equality","all_proved_replay":"built; allowed axioms only","published":False}, "Unexpected audit record")
        require(read("source-commit.txt").strip()==SOURCE_COMMIT,"Source commit mismatch")
        require(read("validation/types-original.txt")==read("validation/types-staged.txt"),"Type comparison mismatch")
        plan=json.loads(read("staging/plan.json"))
        require(set(plan["upload_order"])==set(NODES) and len(plan["upload_order"])==9,"Unexpected theorem set")
        require(set(plan["definitions"])=={"Definitions.Def_FourCubes_"+k for k in DEFS},"Unexpected definition set")
        payload=[]
        seen=set()
        for mod in plan["definitions"]:
            key=mod.rsplit("_",1)[1]
            name=mod.split(".Def_",1)[1]
            body=read("staging/platform/"+mod.replace(".","/")+".lean")
            require(not re.search(r"\b(sorry|admit|sorryAx)\b",body),"Definition proof hole: "+name)
            require(set(re.findall(r"^import (Definitions\.[^\s]+)",body,re.M))<=seen,"Definition order mismatch")
            seen.add(mod)
            title,desc,section=DEFS[key]
            payload.append({"kind":"definition","name":name,"request":{"definition_name":name,"definition_title":title,"definition":body,"natural_language_statement":desc+PROVENANCE,"source":PAPER+"; "+section+"; "+ROOT+"FourCubes/"+key+".lean","tags":TAGS,"env":ENV,"private":True}})
        by={n["name"]:n for n in plan["nodes"]}
        seen=set()
        for name in plan["upload_order"]:
            n=by[name]
            require(set(n["children"])<=seen,"Non-topological proof order")
            seen.add(name)
            body=read("staging/platform/"+n["solution_module"].replace(".","/")+".lean")
            stub=read("staging/platform/"+n["statement_module"].replace(".","/")+".lean")
            require(norm(stub)==norm(n["preamble"]+"\n"+n["formal_statement"]),"Stub bytes mismatch")
            require(n["formal_statement"].strip().endswith(":= by sorry"),"Unexpected challenge syntax")
            require(not re.search(r"\b(sorry|admit|sorryAx)\b",body),"Own solution proof hole: "+name)
            require(set(re.findall(r"^import Theorems\.Thm_(\S+)",body,re.M))=={x.replace(".","_") for x in n["children"]},"Unexpected theorem imports")
            check=read("validation/proved-"+name.replace(".","_")+".txt")
            require("sorryAx" not in check and "depends on axioms:" in check,"Closed proof audit missing")
            title,desc,section,explain=NODES[name]
            payload.append({"kind":"theorem","name":name,"children":n["children"],"request":{"theorem_name":name,"theorem_title":title,"preamble":n["preamble"],"formal_statement":n["formal_statement"],"natural_language_statement":desc+PROVENANCE,"source":PAPER+"; "+section+"; "+n["source"],"tags":TAGS,"env":ENV,"private":True},"solution":body,"explanation":explain+PROVENANCE})
    return payload, port_audit

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kw):
        return None

class API:
    def __init__(self):
        self.key=os.environ.get("PROVE2ME_API_KEY","").strip()
        require(self.key.startswith("p2m_"),"Configure PROVE2ME_API_KEY as a GitHub secret")
        self.token=""
        self.expires=0
        self.opener=urllib.request.build_opener(NoRedirect())
    def call(self,path,method="GET",obj=None,body=None,content_type="application/json",auth=True):
        require(path.startswith("/") and not path.startswith("//"),"Invalid API path")
        if auth and time.monotonic()>=self.expires:
            ans=self.call("/agent/refresh","POST",{"api_key":self.key},auth=False)
            self.token=ans["access_token"]
            self.expires=time.monotonic()+3000
        hdr={"Accept":"application/json"}
        if auth: hdr["Authorization"]="Bearer "+self.token
        if obj is not None: body=json.dumps(obj,ensure_ascii=False).encode()
        if body is not None: hdr["Content-Type"]=content_type
        request=urllib.request.Request(BASE+path,data=body,headers=hdr,method=method)
        try:
            with self.opener.open(request,timeout=60) as res:
                return json.loads(res.read(10_000_000))
        except urllib.error.HTTPError as exc:
            # Never print server body: an authentication error might echo secrets.
            raise RuntimeError(f"{method} {path.split('?')[0]} returned HTTP {exc.code}; inspect account history before retrying a write") from None
        except (urllib.error.URLError,TimeoutError):
            raise RuntimeError(f"{method} {path.split('?')[0]} transport failure; reconcile history before retrying a write") from None
    def lookup(self,item):
        k=item["kind"]
        collection="definitions" if k=="definition" else "theorems"
        q=urllib.parse.urlencode({k+"_name":item["name"],"env":ENV,"include_deprecated":"true","limit":2})
        data=self.call("/"+collection+"?"+q)
        records=data[collection]
        require(isinstance(records,list) and len(records)<=1 and int(data["total"])==len(records),"Unexpected exact-name search response")
        require(all(x[k+"_name"]==item["name"] for x in records),"Exact-name search returned unrelated record")
        return records
    def wait(self,path,good,busy,label):
        until=time.monotonic()+900
        while time.monotonic()<until:
            r=self.call(path)
            s=r["status"]
            if s==good:return r
            require(s in busy,f"{label}: server status {s}; inspect publish or proof history")
            time.sleep(8)
        raise RuntimeError(label+": poll deadline; request may remain active, do not resubmit")
    def proof(self,ident,solution,explanation):
        boundary="p2m"+uuid.uuid4().hex
        chunks=[]
        for k,v in {"theorem_id":ident,"proof_type":"prove","explanation":explanation}.items():
            chunks.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"{k}\"\r\n\r\n{v}\r\n".encode())
        chunks.append((f"--{boundary}\r\nContent-Disposition: form-data; name=\"file\"; filename=\"solution.lean\"\r\nContent-Type: text/plain\r\n\r\n"+solution+"\r\n").encode())
        chunks.append(f"--{boundary}--\r\n".encode())
        return self.call("/verify","POST",body=b"".join(chunks),content_type="multipart/form-data; boundary="+boundary)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--prior-archive",type=Path,required=True)
    p.add_argument("--mode",choices=["dry-run","preflight","stage-private"],default="dry-run")
    p.add_argument("--confirmation",default="")
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    items,port_audit=prepare(a.archive,a.prior_archive)
    a.out.mkdir(parents=True,exist_ok=True)
    (a.out/"payload.json").write_text(json.dumps(items,indent=2,ensure_ascii=False)+"\n")
    (a.out/"port-audit.json").write_text(json.dumps(port_audit,indent=2)+"\n")
    report={"source_commit":SOURCE_COMMIT,"validated_commit":STAGE_COMMIT,"archive_sha256":ARCHIVE_SHA,"definitions":4,"theorems":9,"mode":a.mode,"public_release":False,"status":"payload-checked"}
    def save():
        (a.out/"status.json").write_text(json.dumps(report,indent=2)+"\n")
    save()
    print("Exact validated archive and all 13 private payloads checked; no public writes.")
    if a.mode=="dry-run":return
    require(a.mode!="stage-private" or a.confirmation=="STAGE PRIVATE","Explicit private staging confirmation required")
    api=API()
    profile=api.call("/me")
    licensing=(profile.get("licensing") or {}).get("status")
    print("Authenticated account; earlier-contribution license status:",licensing)
    # Never accept licensing terms on the user's behalf.
    envs=api.call("/environments")["environments"]
    require(any(x["mathlib_rev"]==ENV and x["toolchain"]==TOOLCHAIN for x in envs),"Pinned Lean/Mathlib environment unavailable")
    occupied=[]
    for item in items:
        if api.lookup(item): occupied.append(item["name"])
    report["occupied_names"]=occupied
    report["status"]="preflight-complete"
    save()
    print("Environment confirmed; occupied exact names:",len(occupied))
    for name in occupied:print("Occupied:",name)
    if a.mode=="preflight":return
    require(not occupied,"Stop before writing: existing names require reconciliation; no duplicate submissions")
    report["status"]="private-staging"
    report["completed"]=[]
    save()
    for item in items:
        name=item["name"]
        k=item["kind"]
        require(not api.lookup(item),"Name appeared after preflight; stop")
        req=item["request"]
        require(req["private"] is True,"Public write forbidden")
        if k=="definition":
            ans=api.call("/submit-definition","POST",req)
            job=ans["job_id"]
        else:
            ans=api.call("/submit-problem","POST",req)
            require(not ans.get("errors"),"Problem rejected before queueing")
            job=ans.get("job_id") or ans["jobs"][0]["job_id"]
        # Jobs are retained by Prove2Me. No retry on ambiguous writes.
        print("Queued private "+k+": "+name)
        result=api.wait("/publish-jobs/"+urllib.parse.quote(job,safe=""),"PUBLISHED",{"PENDING","COMPILING"},name)
        require(result.get("visibility")=="private","Unexpected publish visibility; stop")
        records=api.lookup(item)
        require(len(records)==1,"Published record not found")
        row=records[0]
        require(row.get("visibility")=="private" and row.get("mathlib_rev")==ENV,"Read-back environment/visibility mismatch")
        if k=="definition":
            require(norm(row["definition"])==norm(req["definition"]),"Definition read-back mismatch")
        else:
            require(norm(row["preamble"])==norm(req["preamble"]) and norm(row["formal_statement"])==norm(req["formal_statement"]),"Statement read-back mismatch")
            ident=row["theorem_id"]
            require(ident==result["theorem_id"],"Published theorem ID mismatch")
            ans=api.proof(ident,item["solution"],item["explanation"])
            sub=ans["submission_id"]
            api.wait("/verify?"+urllib.parse.urlencode({"submission_id":sub}),"ACCEPTED",{"PENDING"},name)
            require(api.lookup(item)[0]["status"]=="Proved","Proof accepted but node is not Proved")
        report["completed"].append(name)
        save()
        print("Private "+k+" verified: "+name)
    report["status"]="all-private-verified"
    save()
    print("All four definitions and nine theorems verified privately; public release requires separate consent.")

if __name__=="__main__":
    main()
