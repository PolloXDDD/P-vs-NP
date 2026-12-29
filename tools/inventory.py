"""Read an archived gln tree as text. Never import or run any Lean code."""
from collections import Counter
from pathlib import Path
import json
import re
import sys

root = Path(sys.argv[1])
config = json.loads((root / "comparator.json").read_text())
names = [n for n in config["theorem_names"] if n.startswith("Results.")]
print("comparator:", len(config["theorem_names"]), "Results:", len(names))
imports = re.compile(rb"^(?:public |meta |private )*import[ \t]+(?:all[ \t]+)?([^\s]+)", re.M)
markers = re.compile(rb"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b")
complexity = re.compile(rb"\b(PvsNP|P_eq_NP|NPComplete|TuringMachine|DTIME|NTIME|PolyTime)\b", re.I)
graph, counts, hits = {}, {}, []
for p in root.rglob("*.lean"):
    key = ".".join(p.relative_to(root).with_suffix("").parts)
    data = p.read_bytes()
    graph[key] = [s.decode() for s in imports.findall(data)]
    counts[key] = Counter(t.decode() for t in markers.findall(data))
    if complexity.search(data):
        hits.append(key)

pending = [config["solution_module"]]
seen, external = set(), set()
while pending:
    key = pending.pop()
    if key not in graph:
        external.add(key)
    elif key not in seen:
        seen.add(key)
        pending.extend(graph[key])
print("Lean files:", len(graph), "reachable:", len(seen))
print("unresolved outside Mathlib/Lean/Std/Init:",
      sorted(x for x in external if x.split('.')[0] not in {'Mathlib','Lean','Std','Init'})[:10])
print("challenge reachable:", config["challenge_module"] in seen)
print("challenge markers:", counts[config["challenge_module"]])
total = Counter()
for name in seen:
    total.update(counts[name])
print("solution markers:", sorted(total.items()))
print("complexity matches:", len(hits), sorted(hits)[:10])
for name in names:
    pattern = re.compile(r"^theorem\s+" + re.escape(name.split('.')[1]) + r"\b", re.M)
    locations = []
    for key in [config["challenge_module"], *graph[config["solution_module"]]]:
        src = root.joinpath(*key.split('.')).with_suffix('.lean').read_text()
        for match in pattern.finditer(src):
            locations.append(f"{key}:{1 + src.count(chr(10), 0, match.start())}")
    print(name, *locations)
