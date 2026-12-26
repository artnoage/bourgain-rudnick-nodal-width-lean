#!/usr/bin/env python3
"""Regenerate the compact P256 sources from a built full tree, using Python 3.10+ and Lean."""
import argparse
import hashlib
import re
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_path(module):
    directory = "vendor/" if module == "Access" or module.startswith("OAI.") else ""
    return directory + module.replace(".", "/") + ".lean"


def plain(name):
    return re.sub(r"^_private\..*?\.\d+\.","", name)


def inputs(root, script):
    # The allowlist excludes build products and any local files outside this snapshot.
    paths = {}
    for entry in (script / "full.sha256").read_text().splitlines():
        digest, rel = entry.split("  ", 1)
        if rel.startswith("/") or ".." in Path(rel).parts:
            raise ValueError(rel)
        f = root / rel
        if not f.is_file() or f.is_symlink() or sha(f) != digest:
            raise ValueError(f"source mismatch for {rel}")
        paths[rel] = f
    return paths


def measure(root, out):
    with tempfile.TemporaryDirectory(prefix="width-") as work:
        f = Path(work) / "Measure.lean"
        f.write_text(MEASURE, encoding="utf-8")
        with out.open("xb") as h:
            subprocess.run(["lake", "env", "lean", str(f)], cwd=root, stdout=h, check=True)


def analyze(data):
    # Match the largest source declaration at a location (including its fields or constructors).
    grouped = defaultdict(set)
    parents = defaultdict(set)
    used = set()
    for module, active, kind, n, position, deps in data:
        if active == "1":
            used.add(n)
            for d in deps.split("|"):
                parents[d].add(n)
        if position != "-":
            a, _, b, _, _, _ = map(int, re.split("[:@-]", position))
            grouped[source_path(module), a, b].add(n)
    refs, last = {}, {}
    for (p, a, b), names in sorted(grouped.items(), key=lambda e:(e[0][0], e[0][1], -e[0][2])):
        if p not in last or a > last[p][1]:
            last[p] = a,b
        elif b > last[p][1]:
            raise ValueError(f"overlapping declarations at {p} line {a}")
        for n in names:
            refs[n] = (p, *last[p])
    short = {plain(n): loc for n, loc in refs.items()}
    mapping = {}
    # Generated lemmas may be emitted in a downstream module. Walk name prefixes globally.
    for _, _, _, n, _, _ in data:
        v = n
        while v:
            hit = refs.get(v) or short.get(plain(v))
            if hit:
                mapping[n] = {hit}
                break
            v = v.rpartition(".")[0]
    # Helper for an external definition with no project range, e.g. Mathlib's eq_1.
    # Charge its use to the nearest referring project command.
    while used - mapping.keys():
        pending = {}
        for n in used - mapping.keys():
            locations = {g for p in parents[n] for g in mapping.get(p, ())}
            if locations:
                pending[n] = locations
        if not pending:
            raise ValueError(f"unassigned helpers: {len(used - mapping.keys())}")
        mapping.update(pending)
    direct = {g for n in used for g in mapping[n]}
    commands = defaultdict(list)
    for n, g in refs.items():
        commands[g].append(n)
    return mapping, used, direct, commands


def retain(data, mapped, direct, byfile, lines, support, trim):
    extra = set()
    for text in support:
        p, _, line = text.partition(":")
        if not line:
            extra.update(byfile[p])  # the tactic implementation
        else:
            (g,) = [g for g in byfile[p] if g[1] <= int(line) <= g[2]]
            extra.add(g)
    graph = defaultdict(set)
    for _, _, _, n, _, deps in data:
        for g in mapped.get(n, ()):
            for child in deps.split("|"):
                graph[g].update(mapped.get(child, ()))
    kept = direct | extra
    # Keep syntax in the surviving modules even when eliminated during elaboration.
    for p, groups in byfile.items():
        if not kept.intersection(groups):
            continue
        for g in groups:
            _, a, b = g
            if g in kept or any(l <= a and b <= r for l,r in trim[p]):
                continue
            body = "\n".join(lines[p][a-1:b])
            header = re.sub(r"/-.*?-/", "", body, flags=re.S).split(":=")[0]
            if re.search(r"\b(syntax|macro_rules|notation|elab_rules|initialize|macro)\b", header):
                kept.add(g)
    stack = list(kept)
    while stack:
        g = stack.pop()
        for child in graph[g] - kept:
            kept.add(child)
            stack.append(child)
    return kept


IMPORT = re.compile(r"^((?:(?:public|meta|private) +)*import +(?:all +)?)([\w.]+)\s*(?:--.*)?$")
SCOPE = re.compile(r"^\s*(omit|include|variable|open|set_option|attribute)\b.*\bin\s*$")
NOTICE = "-- Pruned for the nodal width proof. See PRUNING.md for provenance and the source ranges."


def expand(line, lines, files):
    m = IMPORT.match(line)
    if not m or source_path(m[2]) not in lines or source_path(m[2]) in files:
        return [line]
    out = []
    for t in lines[source_path(m[2])]:
        v = IMPORT.match(t)
        if v:
            prefix = v[1] if m[1].startswith("public ") else v[1].removeprefix("public ")
            out.extend(expand(prefix + v[2], lines, files))
    return list(dict.fromkeys(out))


def prune(p, originals, lines, files, byfile, keep, trim):
    body = lines[p]
    erase = {i for a,b in trim[p] for i in range(a-1, b)}
    for g in byfile[p]:
        if g in keep:
            continue
        _, a, b = g
        start = a - 1
        while start and SCOPE.match(body[start - 1]):
            start -= 1
        while b < len(body) and not body[b].strip():
            b += 1
        erase.update(range(start, b))
    out, seen = [], set()
    for i, t in enumerate(body):
        if i in erase:
            continue
        for v in expand(t, lines, files):
            if IMPORT.match(v):
                if v in seen:
                    continue
                seen.add(v)
            out.append(v)
    if body == out:
        return originals[p].read_bytes()
    if p.startswith("vendor/OAI/"):
        out.insert(0, NOTICE)
    result = ("\n".join(out) + "\n").encode()
    full = originals[p].read_bytes().splitlines(keepends=True)
    for g in byfile[p]:
        if g in keep:
            _, a, b = g
            if b"".join(full[a-1:b]) not in result:
                raise ValueError(f"changed retained command {g}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("full", type=Path, help="unpruned package root with a built Solution")
    parser.add_argument("output", type=Path, help="a new, nonexistent output directory")
    parser.add_argument("--reuse", type=Path, help="use a previous raw Lean measurement")
    args = parser.parse_args()
    root, dest = args.full.resolve(), args.output.resolve()
    script = Path(__file__).resolve().parent
    if dest.exists() or root in dest.parents:
        parser.error("Choose an unused directory outside the original checkout")
    originals = inputs(root, script)
    dest.mkdir(parents=True)
    table = dest / "measurement.tsv"
    if args.reuse:
        table.write_bytes(args.reuse.read_bytes())
    else:
        measure(root, table)
    data = [s.split("\t") for s in table.read_text().splitlines()]
    mapping, used, direct, commands = analyze(data)
    if len(used) != 14315 or len(direct) != 9155:
        raise ValueError("unexpected proof closure")
    lines = {p:f.read_text().splitlines() for p,f in originals.items() if p.endswith(".lean")}
    byfile, trim = defaultdict(list), defaultdict(list)
    for g in sorted(commands):
        byfile[g[0]].append(g)
    for s in (script/"scopes.txt").read_text().splitlines():
        p,a,b = s.split(":")
        trim[p].append((int(a),int(b)))
    support = (script/"support.txt").read_text().splitlines()
    keep = retain(data, mapping, direct, byfile, lines, support, trim)
    files = {g[0] for g in keep} | {"Challenge.lean"}
    with (dest/"owners.tsv").open("w") as h:
        for n in sorted(used):
            for p,a,b in sorted(mapping[n]):
                print(n,p,a,b,sep="\t",file=h)
    package = dest / "source"
    for p, f in originals.items():
        if p in lines and p not in files:
            continue
        path = package / p
        path.parent.mkdir(parents=True, exist_ok=True)
        if p == "vendor/OAI/SHA256SUMS":
            path = path.with_name("SHA256SUMS.full")
        path.write_bytes(prune(p, originals, lines, files, byfile, keep, trim) if p in lines else f.read_bytes())
    (package/"vendor/OAI/SHA256SUMS").write_text("".join(
        f"{sha(package/p)}  {p[7:]}\n" for p in sorted(files) if p.startswith("vendor/OAI/")))
    for item in (script/"compact.sha256").read_text().splitlines():
        digest, path = item.split("  ",1)
        if sha(package / path) != digest:
            raise ValueError(f"reproduction failed for {path}")
    if {str(f.relative_to(package)) for f in package.rglob("*.lean")} != files:
        raise ValueError("module set differs")
    print(f"Verified {len(used)} constants, {len(direct)} directly reached commands, "
          f"{len(keep-direct)} supporting commands, {len(files)} Lean source files.")


# Non-module audit, outside the package, to inspect private proof bodies and server ranges.
MEASURE = r'''import Lean
import Solution
open Lean Elab Command

namespace P256Measure

def project (m : Name) : Bool :=
  [`OAI, `Access, `P256, `AllRadii, `P232, `ChordData, `ChordGeometry, `ChordLocal, `ChordObstruction, `ArcGeometry, `Solution].contains m.getRoot

def kind : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .recInfo _ => "rec" | .quotInfo _ => "quot"

def dependencies (c : ConstantInfo) : NameSet := Id.run do
  let mut d := c.getUsedConstantsAsSet
  match c with
  | .inductInfo i => for n in i.all do d := d.insert n
  | .recInfo i => for r in i.rules do d := d ++ r.rhs.getUsedConstantsAsSet
  | _ => pure ()
  return d

def loc (r : DeclarationRanges) : String :=
  s!"{r.range.pos.line}:{r.range.pos.column}-{r.range.endPos.line}:{r.range.endPos.column}@{r.selectionRange.pos.line}:{r.selectionRange.pos.column}"

set_option maxHeartbeats 0 in
run_cmd liftCoreM do
  let env ← getEnv
  let mut own : NameSet := {}
  for mod in env.header.modules, md in env.header.moduleData do
    if project mod.module then
      for n in md.constNames do own := own.insert n
  let mut used : NameSet := {}
  let mut queue : List Name := [`P256.conjecture1, `P256.cg_implies_conjecture1]
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if used.contains n then continue
    used := used.insert n
    let some c := env.find? n | throwError "could not find {n}"
    for d in dependencies c do
      if own.contains d && !used.contains d then queue := d :: queue
  for mod in env.header.modules, md in env.header.moduleData do
    if project mod.module then
      for c in md.constants do
        let n := c.name
        let l := ((← findDeclarationRanges? n).map loc).getD "-"
        let deps := (dependencies c).toList.filter (own.contains ·)
        let d := String.intercalate "|" (deps.map (·.toString))
        let u := if used.contains n then "1" else "0"
        IO.println s!"{mod.module}\t{u}\t{kind c}\t{n}\t{l}\t{d}"

end P256Measure
'''

if __name__ == "__main__":
    main()
