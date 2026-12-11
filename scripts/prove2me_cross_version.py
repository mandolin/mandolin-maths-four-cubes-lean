#!/usr/bin/env python3
"""Audit cross-toolchain migration without comparing pretty-printer text.

A byte-identical statement/definition surface, exact enumerated proof-body
repairs, and successful compilation/audits in each pinned environment are
required. The textual cross-version #check diff is retained as evidence, not
treated as a semantic equivalence test.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile
from prove2me_repair_433 import GROUPS

OLD_SHA = "179ffc458fedfe07dc2b3e17b56ebb4a8adcbeb653c911c866ff9525defac3d5"
NEW_ENV = "0df444a360eaa60ab8c11dca51a86af692955474"
SOURCE = "654c1e2b3b4821971a741781142a89a53731413a"
PASS = {"status":"passed","nodes":9,"original_and_staged_type_printouts":"identical",
        "solution_vs_statement":"Lean definitional equality",
        "all_proved_replay":"built; allowed axioms only","published":False}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def compare(old_path, read_new, new_names):
    require(digest(old_path)==OLD_SHA, "Old validated archive digest mismatch")
    with zipfile.ZipFile(old_path) as old:
        require(len(old.namelist())==len(set(old.namelist())), "Duplicate archive entry")
        require(json.loads(old.read("validation/PASS.json"))==PASS, "Old validation missing")
        require(old.read("source-commit.txt").decode().strip()==SOURCE, "Old source pin")
        require(read_new("source-commit.txt").decode().strip()==SOURCE, "New source pin")
        require(json.loads(read_new("validation/PASS.json"))==PASS, "New full proof validation missing")
        require(read_new("ported-lean-toolchain.txt").decode().strip()=="leanprover/lean4:v4.33.1", "Wrong toolchain")
        manifest=json.loads(read_new("ported-lake-manifest.json"))
        mathlib=[p for p in manifest["packages"] if p["name"]=="mathlib"]
        require(len(mathlib)==1 and mathlib[0]["rev"]==NEW_ENV,"Wrong Mathlib revision")
        for read in (old.read, read_new):
            require(read("validation/types-original.txt")==read("validation/types-staged.txt"),
                    "Original and staged type checks disagree within a toolchain")
        require(read_new("types-original-430.txt")==old.read("validation/types-original.txt"),
                "Prior type inventory not preserved")
        prefix="staging/"
        before={p for p in old.namelist() if p.startswith(prefix) and not p.endswith("/")}
        after={p for p in new_names if p.startswith(prefix) and not p.endswith("/")}
        require(before==after, "Staging inventory changed")
        expected={}
        for module,suffix,repairs in GROUPS:
            name="FourCubes_"+suffix
            for path in (prefix+"platform/Solutions/Sol_"+name+".lean",
                         prefix+"replay/Theorems/Thm_"+name+".lean"):
                require(path in before, "Proof missing: "+path)
                content=old.read(path).decode("utf-8")
                for src,dst in repairs:
                    require(content.count(src)==1,"Nonunique proof repair: "+path)
                    content=content.replace(src,dst,1)
                expected[path]=content.encode("utf-8")
        for path in sorted(before):
            require(read_new(path)==expected.get(path,old.read(path)), "Unexpected payload change: "+path)
        plan=json.loads(read_new("staging/plan.json"))
        require(len(plan["definitions"])==4 and len(plan["nodes"])==9,"Unexpected node count")
        require(len(set(plan["upload_order"]))==9,"Duplicate nodes")
        for n in plan["nodes"]:
            name=n["name"].replace(".","_")
            check=read_new("validation/proved-"+name+".txt").decode()
            m=re.fullmatch(r"'solution' depends on axioms:\s*\[([^\]]*)\]\s*",check)
            require(bool(m) and {s.strip() for s in m[1].split(",")}<=ALLOWED,
                    "Final axiom audit failure: "+name)
        return {**PASS,
            "mathlib_rev":NEW_ENV,
            "toolchain":"leanprover/lean4:v4.33.1",
            "cross_version_statement_and_definition_sources":"byte-identical",
            "cross_version_type_printouts":"retained as diagnostic only; not claimed identical",
            "changed_proof_files":sorted(expected),
            "guarded_proof_repairs":sum(len(x[2]) for x in GROUPS),
            "previous_payload_sha256":OLD_SHA}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--old",type=Path,required=True)
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--new-archive",type=Path)
    group.add_argument("--new-dir",type=Path)
    parser.add_argument("--out",type=Path,required=True)
    args=parser.parse_args()
    if args.new_archive:
        with zipfile.ZipFile(args.new_archive) as z:
            require(len(z.namelist())==len(set(z.namelist())), "Duplicate new archive entry")
            report=compare(args.old,z.read,z.namelist())
        report["validated_archive_sha256"]=digest(args.new_archive)
    else:
        root=args.new_dir
        report=compare(args.old,lambda p:(root/p).read_bytes(),
            [p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()])
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))

if __name__=="__main__":
    main()
