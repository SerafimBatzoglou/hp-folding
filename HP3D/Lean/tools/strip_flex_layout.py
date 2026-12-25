"""Check the production STEEP build graph and typecheck its span compositions.

Each part is a separate implication from the actual constituent spans, which
still have to be proved. There is no payment or unconditional certificate here.
Pass the directory containing StripFlex1Paid.lean after generating all ranges.
"""

from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

PREFIX = "StripFlex1"
NS = "HP3D.Profile.Runs.Strip.Detour.Library.Flex.W1"
START = re.compile(r"^namespace (\S+)$", re.M)
IMPORT = re.compile(r"^public import HP3D\.StripFlex(\w+)$", re.M)
SPAN = re.compile(r"^theorem (span\d+|part\d+|full) : (Packed.Span \.steep bank (\d+) (\d+)) :=\n  ([^\n]+)$", re.M)


def check(directory):
    graph = {}
    signatures = {}
    statements = []
    definitions = set()
    pilot = set()

    def read(part):
        src = (directory / f"{PREFIX}{part}.lean").read_text()
        assert START.findall(src) == [NS] and src.endswith(f"\nend {NS}\n"), part
        deps = IMPORT.findall(src)
        graph[part] = {d[1:] for d in deps if d.startswith("1")}
        return src

    restart = read("Restart")
    finish = int(re.search(r"theorem sufficient .* bank 1 (\d+)\)", restart)[1])
    store = read("Store")
    shelves = (finish+39)//40
    for i in range(shelves):
        src = read(f"Shelf{i}")
        defs = re.findall(r"^noncomputable def out(\d+) ", src, re.M)
        assert list(map(int,defs)) == list(range(40*i,min(finish,40*(i+1))))
        assert f"def shelf{i} " in src and f"shelf{i} n" in store
    src = read("Pilot")
    pilot.update(map(int,re.findall(r"^theorem link(\d+) ", src, re.M)))
    definitions.update(pilot)

    def remember(name,ty):
        assert name not in signatures
        signatures[name] = ty

    ranges = (finish+4)//6
    for i in range(ranges):
        src = read(f"Range{i}")
        defs = list(map(int,re.findall(r"^theorem link(\d+) ",src,re.M)))
        assert definitions.isdisjoint(defs) and len(defs) == len(set(defs))
        definitions.update(defs)
        (name,ty,a,b,body), = SPAN.findall(src)
        assert name == f"span{i}"
        remember(name,ty)
        assert list(map(int,re.findall(r"\blink(\d+)\b",body))) == list(range(int(a),int(b)))
        assert all(j in pilot or j in defs for j in range(int(a),int(b)))
        dep = f"Range{i-1}" if i%128 else "Pilot"
        assert graph[f"Range{i}"] == {dep}
        if not i%128:
            assert "Lookup" in IMPORT.findall(src)
    assert definitions == set(range(1,finish))

    paid = read("Paid")
    assert graph["Paid"] == {"Restart", *(f"Range{min(i+128,ranges)-1}"
                                           for i in range(0,ranges,128))}
    seen = set()
    todo = ["Paid"]
    while todo:
        part = todo.pop()
        if part not in seen:
            seen.add(part)
            todo.extend(graph[part])
    assert seen == graph.keys()
    used = []
    for name,ty,a,b,body in SPAN.findall(paid):
        deps = re.findall(r"\b(?:span|part)\d+\b",body)
        if name=="full":
            assert deps == [f"part{i}" for i in range((ranges+127)//128)]
        else:
            start = 128*int(name.removeprefix("part"))
            assert deps == [f"span{i}" for i in range(start,min(start+128,ranges))]
        used.extend(deps)
        args = "".join(f"\n    ({d} : {signatures[d]})" for d in deps)
        statements.append(f"theorem {name}{args} : {ty} :=\n  {body}\n")
        remember(name,ty)
    assert signatures.pop("full") == f"Packed.Span .steep bank 1 {finish}"
    assert sorted(used) == sorted(signatures)
    print(len(seen),"modules,",finish-1,"blocks,",len(statements)-1,"parts",flush=True)
    src = "import HP3D.StripFlexTarget\nnamespace " + NS + "\n"
    src += paid[paid.index("set_option"):paid.index("theorem part0")]
    src += "variable (bank : Packed.Bank)\n\n" + "\n".join(statements)
    src += "\nend " + NS + "\n"
    lean = Path(__file__).resolve().parents[1]
    with TemporaryDirectory(dir=lean) as d:
        script = Path(d)/"Assembly.lean"
        script.write_text(src)
        subprocess.run(["lake","env","lean","-j1",script],cwd=lean,check=True)
    print("Lean accepted the conditional interval compositions")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Run with assertions enabled and the directory of the STEEP modules")
    check(Path(sys.argv[1]))
