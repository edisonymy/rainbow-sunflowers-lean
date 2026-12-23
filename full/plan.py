"""Split the OpenAI modules that are still uncompiled into independent shards.

    python3 plan.py SOURCE BUILD OUT SHARDS MINUTES

Every shard compiles on its own from what is already compiled: a module is
assigned together with all of its uncompiled imports. Prints the shard numbers.
"""
import json
import re
import sys
from pathlib import Path

TARGET = "OAI.Combinatorics.Sunflower.PlanarInput"
IMPORT = re.compile(r"^(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
BODY = re.compile(r"^(?:namespace|theorem|lemma|def|abbrev|structure|inductive|open|section|noncomputable"
                  r"|variable|universe|set_option|local|attribute|private def|run_cmd|@\[)", re.M)
DEFAULT = 5  # seconds, for a module without an entry in times.json


def missing_modules(source, build):
    """Uncompiled modules below TARGET with their uncompiled imports, dependencies first."""
    missing, seen, stack = {}, set(), [(TARGET, None)]
    while stack:
        module, imports = stack.pop()
        if imports is not None:
            missing[module] = imports
            continue
        if module in seen:
            continue
        seen.add(module)
        path = module.replace(".", "/")
        # Lake writes the trace last, so an interrupted module does not count.
        if (build / (path + ".olean")).is_file() and (build / (path + ".trace")).is_file():
            continue
        text = (source / (path + ".lean")).read_text(encoding="utf-8")
        head = re.sub(r"/-.*?-/", "", BODY.split(text, maxsplit=1)[0], flags=re.S)
        imports = [i for i in IMPORT.findall(head) if i.startswith("OAI.")]
        stack.append((module, imports))
        stack.extend((i, None) for i in imports if i not in seen)
    return {m: [i for i in imports if i in missing] for m, imports in missing.items()}


def cost(seconds):
    """Rough minutes a module occupies a shard; cheap modules run several at a time."""
    return seconds / 60 / (1 if seconds >= 60 else 2.5)


def partition(missing, times, shards, budget):
    price = {m: cost(times.get(m, DEFAULT)) for m in missing}
    below = {}
    for m, imports in missing.items():
        below[m] = {m}.union(*(below[i] for i in imports))
    above = dict.fromkeys(missing, 0)  # longest chain that waits for m
    for m in reversed(list(missing)):
        for i in missing[m]:
            above[i] = max(above[i], above[m] + price[m])
    work, load, placed = [set() for _ in range(shards)], [0.0] * shards, set()
    for m in sorted(missing, key=lambda m: -(above[m] + price[m])):
        if m in placed:
            continue
        added = [below[m] - w for w in work]
        minutes = [sum(price[x] for x in a) for a in added]
        best = min(range(shards), key=lambda s: load[s] + 2 * minutes[s])
        repeated = sum(price[x] for x in added[best] & placed)
        if load[best] and (load[best] + minutes[best] > budget or repeated > 0.25 * minutes[best] + 1):
            continue
        work[best] |= added[best]
        load[best] += minutes[best]
        placed |= added[best]
    return [sorted(w) for w in work], load


def light(modules, missing, times):
    """The cheap modules of a shard that wait for no expensive one."""
    chosen = set()
    for m in missing:
        if m in modules and times.get(m, DEFAULT) < 60 and all(i in chosen for i in missing[m]):
            chosen.add(m)
    return chosen


def main():
    source, build, out = map(Path, sys.argv[1:4])
    shards, budget = int(sys.argv[4]), float(sys.argv[5])
    times = json.loads(Path(__file__).with_name("times.json").read_text())
    missing = missing_modules(source, build)
    out.mkdir(parents=True, exist_ok=True)
    for old in out.glob("*.txt"):
        old.unlink()
    work, load = partition(missing, times, shards, budget) if missing else ([], [])
    slots = [slot for slot, modules in enumerate(work, 1) if modules]
    for slot in slots:
        cheap = light(set(work[slot - 1]), missing, times)
        lines = (f"{'light' if m in cheap else 'heavy'} {m}\n" for m in work[slot - 1])
        (out / f"{slot}.txt").write_text("".join(lines))
    (out / "left").write_text(str(len(missing)))
    print(len(missing), "modules left; minutes per shard", [round(x) for x in load], file=sys.stderr)
    print(json.dumps(slots))


if __name__ == "__main__":
    main()
