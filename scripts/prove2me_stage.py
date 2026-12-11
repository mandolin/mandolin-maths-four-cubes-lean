#!/usr/bin/env python3
"""Generate a conservative Prove2Me staging tree from Lean's two extractors.

No network or publication. Source declaration selection and edits are driven
by the elaborated graph and exact UTF-8 ranges, never regex proof splitting.
The candidate uses substantial milestones and inlines small/private helpers.
"""
import argparse
import collections
import json
from pathlib import Path

MODULES = ["Forward", "CommonFactor", "Ordered", "EisensteinNorm",
           "CubicDirection", "IntegerLift", "Coverage"]
TARGETS = [
    "FourCubes.formula_cubeSum",
    "FourCubes.formula_of_recovered_cubic",
    "FourCubes.Recovery.cubic_content",
    "FourCubes.Recovery.exists_good_order",
    "FourCubes.Eisenstein.exists_norm_direction",
    "FourCubes.Recovery.exists_cubic_direction",
    "FourCubes.Recovery.exists_lift",
    "FourCubes.ordered_solution_preimage",
    "FourCubes.ordered_four_cube_equation",
]
STRUCTURAL = {"FourCubes.Eisenstein." + n for n in
              ("mul_re", "mul_im", "add_re", "add_im", "sub_re", "sub_im")}
SOURCE = "https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/"

def read_jsonl(path):
    return [json.loads(x) for x in path.read_text().splitlines() if x.strip()]

def bounds(f):
    return f["declStart"]["offset"], f["declEnd"]["offset"]

def inside(f, ref):
    a, b = bounds(f)
    return a <= ref["start"]["offset"] <= ref["end"]["offset"] <= b

def apply_edits(data, edits):
    last = len(data)
    for a, b, repl in sorted(edits, reverse=True):
        if not 0 <= a <= b <= last:
            raise ValueError(("overlapping or invalid edits", a, b, last))
        data = data[:a] + repl + data[b:]
        last = a
    return data

def slug(n):
    return n.replace(".", "_")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--facts", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    out = args.out
    rows = read_jsonl(args.facts / "decl_graph.jsonl")
    graph = {r["name"]: r for r in rows}
    by_user = collections.defaultdict(list)
    for r in rows:
        by_user[r["userName"]].append(r["name"])
    src, facts, refs, imports, mathimports = {}, {}, {}, {}, {}
    commands, owners, member = {}, {}, collections.defaultdict(list)
    def resolve(n, mod):
        if n in graph:
            return n
        # The standalone oracle and imported environment have different
        # private prefixes. Join on the original fully qualified user name.
        if n.startswith("_private.") and "FourCubes." in n:
            user = n[n.rfind("FourCubes."):]
            candidates = [x for x in by_user[user] if graph[x]["module"] == mod]
            if len(candidates) == 1:
                return candidates[0]
        return None
    for m in MODULES:
        mod = "FourCubes." + m
        src[m] = Path("FourCubes", m + ".lean").read_bytes()
        fs = read_jsonl(args.facts / "sketch" / ("FourCubes_" + m + ".jsonl"))
        facts[m] = [f for f in fs if f["kind"] == "decl"]
        refs[m] = [f for f in fs if f["kind"] == "ref"]
        imports[m] = []
        mathimports[m] = []
        for line in src[m].decode().splitlines():
            if line.startswith("import FourCubes."):
                imports[m].append(line.split()[1].split(".")[-1])
            elif line.startswith("import "):
                mathimports[m].append(line)
        for i, f in enumerate(facts[m]):
            k = (m, i)
            commands[k] = f
        for r in rows:
            if r["module"] != mod or not r["startLine"]:
                continue
            matches = [(m, i) for i, f in enumerate(facts[m])
                       if f["declStart"]["line"] <= r["startLine"] <= f["declEnd"]["line"]]
            if len(matches) == 1:
                owners[r["name"]] = matches[0]
                member[matches[0]].append(r)
            elif matches:
                raise ValueError(("ambiguous span", r["name"], matches))
    nodes = {owners[n]: n for n in TARGETS}
    assert len(nodes) == len(TARGETS)
    for k, n in nodes.items():
        assert graph[n]["kind"] == "theorem" and not graph[n]["isPrivate"]
        assert commands[k]["valKind"] == "simple"
    # A command rather than a generated constant is the atomic unit.
    # Include structural API lemmas and all def/instance commands. Keeping
    # the module's small arithmetic interface also preserves elaboration.
    definitions = {k for k, rs in member.items()
                   if any(r["kind"] in {"def", "inductive", "opaque", "ctor", "rec"}
                          or r["isInstance"] or r["userName"] in STRUCTURAL for r in rs)}
    assert not definitions.intersection(nodes)
    # Exact dependency closure, including explicit source references that may
    # be unused in the final proof term but still needed by elaboration.
    def dep_commands(names):
        seen, result, stack = set(), set(), list(names)
        while stack:
            n = stack.pop()
            if n in seen or n not in graph:
                continue
            seen.add(n)
            if n in owners:
                result.add(owners[n])
            else:
                r = graph[n]
                stack.extend(r["typeDeps"] + r["valueDeps"])
        return result
    edges = {}
    for k, f in commands.items():
        m = k[0]
        names = set()
        for r in member[k]:
            names.update(r["typeDeps"] + r["valueDeps"])
        for ref in refs[m]:
            if inside(f, ref):
                n = resolve(ref["const"], "FourCubes." + m)
                if n:
                    names.add(n)
        edges[k] = dep_commands(names) - {k}
    # Include theorem dependencies actually needed by definition bodies.
    todo = list(definitions)
    while todo:
        k = todo.pop()
        for d in edges[k]:
            if d in definitions:
                continue
            if d in nodes:
                raise ValueError(("definition would depend on theorem stub", k, d))
            definitions.add(d)
            todo.append(d)
    # Preserve the exact source's private helpers in a given proof file,
    # and make originally public inlined lemmas private to avoid name
    # collisions during the all-proved replay. Only definition-side private
    # declarations are exposed, via the extractor's privateTok range.
    def binding(k, name):
        f = commands[k]
        a, b = bounds(f)
        val = f["valStart"]["offset"] if f["valStart"] else b
        rr = [ref for ref in refs[k[0]] if inside(f, ref)
              and ref["end"]["offset"] <= val
              and resolve(ref["const"], "FourCubes." + k[0]) == name
              and src[k[0]][ref["start"]["offset"]:ref["end"]["offset"]].decode() == f["nameText"]]
        if len(rr) != 1:
            raise ValueError(("expected exactly one binding reference", k, name, rr))
        return rr[0]["start"]["offset"], rr[0]["end"]["offset"]
    def private_edit(k):
        f = commands[k]
        if f["privateTok"]:
            return None
        rs = [r for r in member[k] if r["kind"] == "theorem" and
              r["userName"].split(".")[-1] == f["nameText"]]
        if len(rs) != 1:
            raise ValueError(("inline theorem binding", k, [r["name"] for r in rs]))
        a, _ = binding(k, rs[0]["name"])
        # This is a guarded modifier edit adjacent to Lean's binding range,
        # not a search for a declaration or proof boundary.
        prefix = b"theorem "
        if src[k[0]][a-len(prefix):a] != prefix:
            raise ValueError(("unexpected theorem keyword", k))
        return a-len(prefix), a-len(prefix), b"private "
    def skeleton(m, keep, def_mode=False):
        edits = []
        for i, f in enumerate(facts[m]):
            k = (m, i)
            a, b = bounds(f)
            if k not in keep:
                edits.append((a, b, b""))
            elif def_mode and f["privateTok"]:
                p = f["privateTok"]
                edits.append((p["start"]["offset"], p["end"]["offset"], b""))
            elif not def_mode:
                e = private_edit(k)
                if e:
                    edits.append(e)
        body = apply_edits(src[m], edits).decode()
        return "\n".join(l for l in body.splitlines() if not l.startswith("import ")) + "\n"
    def ancestors(m):
        ans = {m}
        for d in imports[m]:
            ans |= ancestors(d)
        return ans
    def import_math(ms):
        return sorted({x for m in ms for x in mathimports[m]})
    def bundle(m):
        return "Definitions.Def_FourCubes_" + m
    def theorem(n):
        return "Theorems.Thm_" + slug(n)
    def module_file(root, mod):
        return root.joinpath(*mod.split(".")).with_suffix(".lean")
    def write(root, mod, code):
        p = module_file(root, mod)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(code, encoding="utf-8")
    def header(imps):
        return "\n".join(imps) + "\n\nset_option autoImplicit false\n\n"
    def_modules = {k[0] for k in definitions}
    def_imps = {}
    for m in MODULES:
        if m not in def_modules:
            continue
        imps = import_math(ancestors(m))
        imps += ["import " + bundle(d) for d in MODULES if d in ancestors(m)-{m} and d in def_modules]
        def_imps[m] = imps
        keep = {k for k in definitions if k[0] == m}
        write(out/"platform", bundle(m), header(imps) + skeleton(m, keep, True))
    plan = []
    for k, n in nodes.items():
        m = k[0]
        f = commands[k]
        # Walk through inline dependencies, stopping at another named node
        # or an importable definition bundle.
        inline, children, seen = set(), set(), {k}
        stack = list(edges[k])
        while stack:
            d = stack.pop()
            if d in seen:
                continue
            seen.add(d)
            if d in definitions:
                continue
            if d in nodes:
                children.add(nodes[d])
                continue
            inline.add(d)
            stack.extend(edges[d])
        ms = ancestors(m)
        for d in inline:
            ms |= ancestors(d[0])
        imps = import_math(ms)
        imps += ["import " + bundle(d) for d in MODULES if d in ms and d in def_modules]
        ns = n.rsplit(".", 1)[0]
        opens = "open FourCubes\n" + ("open " + ns + "\n" if ns != "FourCubes" else "")
        preamble = header(imps) + opens
        # Exact range cut for statement and binding replacement.
        a, b = bounds(f)
        value = f["valStart"]["offset"]
        if src[m][value:value+2] != b":=":
            raise ValueError(("unexpected proof cut", n))
        start = f["docstring"]["end"]["offset"] if f["docstring"] else a
        ba, bb = binding(k, n)
        def head(name):
            return apply_edits(src[m][start:value],
                               [(ba-start, bb-start, name.encode())]).decode().strip()
        statement = head(n) + " := by sorry\n"
        body = src[m][value:b].decode()
        stub = preamble + "\n" + statement
        write(out/"platform", theorem(n), stub)
        helper_parts = [skeleton(d, {x for x in inline if x[0] == d})
                        for d in MODULES if any(x[0] == d for x in inline)]
        proof_imports = imps + ["import " + theorem(c) for c in TARGETS if c in children]
        prefix = header(proof_imports) + "\n".join(helper_parts) + "\n" + opens + "\n"
        solution = prefix + head("solution") + " " + body + "\n"
        replay = prefix + head(n) + " " + body + "\n"
        solmod = "Solutions.Sol_" + slug(n)
        write(out/"platform", solmod, solution)
        write(out/"replay", theorem(n), replay)
        plan.append({"name": n, "source": SOURCE + "FourCubes/" + m + ".lean#L" +
                     str(f["declStart"]["line"]) + "-L" + str(f["declEnd"]["line"]),
                     "statement_module": theorem(n), "solution_module": solmod,
                     "definition_imports": [x[7:] for x in imps if x.startswith("import Definitions.")],
                     "children": sorted(children),
                     "inline_commands": len(inline),
                     "preamble": preamble, "formal_statement": statement})
    # Topological order for server submission, not source order by assumption.
    order, remaining = [], {x["name"]: set(x["children"]) for x in plan}
    while remaining:
        ready = sorted(n for n, ds in remaining.items() if ds.issubset(order))
        if not ready:
            raise ValueError(("cycle", remaining))
        order.extend(ready)
        for n in ready:
            remaining.pop(n)
    manifest = {"status": "candidate; not compiled or uploaded by generator",
                "definitions": [bundle(m) for m in MODULES if m in def_modules],
                "node_count": len(plan), "nodes": plan, "upload_order": order,
                "exposed_definition_commands": [
                    {"module": k[0], "line": commands[k]["declStart"]["line"],
                     "name": commands[k]["nameText"]}
                    for k in sorted(definitions) if commands[k]["privateTok"]]}
    (out/"plan.json").write_text(json.dumps(manifest, indent=2, ensure_ascii=False)+"\n")
    print(json.dumps({k:v for k,v in manifest.items() if k not in ("nodes",)}, indent=2))
    for node in plan:
        print(node["name"], "children:", node["children"], "inline:", node["inline_commands"])

if __name__ == "__main__":
    main()
