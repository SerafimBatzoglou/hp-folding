"""Inspect the latest durable Nanoda progress without starting a checker."""
import json
from time import time
from nanoda_export import WORK, require
from nanoda_run import Progress, GRAPH, EXTRA, TRIAL


def report():
    inventory = WORK / "inventory.json"
    if not inventory.exists():
        print("No inventory yet. Inspect the export or run log.")
        return
    info = json.loads(inventory.read_text())
    order = (WORK / "order.txt").read_text().splitlines()
    state = Progress(WORK, info, [])
    require(len(order) == len(state.done), "order length")
    groups = {name: sum(done for decl, done in zip(order, state.done) if pattern.fullmatch(decl))
              for name, pattern in [("trial", TRIAL), ("extra", EXTRA), ("graph", GRAPH)]}
    starts = {}
    path = WORK / "checker.log"
    if path.exists():
        for line in path.read_text().splitlines():
            if line.startswith("begin "):
                args = line.split()
                if len(args) == 4:
                    starts[args[1]] = int(args[2])
            elif line.startswith("stack_mib "):
                starts.clear()
    print(f"Checkpoint {state.generation}  {state.count}/{len(order)} saved")
    print("  ".join(f"{k} {v}/{info['batches'][k]}" for k, v in groups.items()))
    if (WORK / "accepted.json").exists():
        print("Completion receipt present. Use audit.py to verify it.")
    else:
        print("No completion receipt.")
        for worker, i in sorted(starts.items()):
            print(f"Last start on worker {worker}  {i}  {order[i]}")
        if path.exists():
            print(f"Checker log last updated {int(time()-path.stat().st_mtime)}s ago.")


if __name__ == "__main__":
    report()
