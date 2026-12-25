"""Count the strip links and their payloads in the Git index, ignoring untracked work.

This is a reporting tool. Run the separate Lean audit to check the proofs.
"""

from pathlib import Path
import re
import subprocess

from strip_flex_readback import lists

BASE = Path(__file__).resolve().parents[1]
PART = re.compile(r"HP3D/Strip(Burst|Flex\d+)(Pilot|Restart|Paid|Shelf\d+|Range\d+)\.lean")
LINK = re.compile(r"^theorem link(\d+) : .* bank (\d+) :=$", re.M)
SPAN = re.compile(r"^theorem span\d+ : .* bank (\d+) (\d+) :=$", re.M)


def index():
    rows = subprocess.check_output(["git","ls-files","--stage","--","HP3D/Strip*"],
                                   cwd=BASE,text=True)
    files = {}
    for row in rows.splitlines():
        meta, name = row.split("\t",1)
        if m := PART.fullmatch(name):
            _, key, stage = meta.split()
            assert stage == "0"
            files.setdefault(m[1],{})[m[2]] = key
    return files


def contents(p, key):
    p.stdin.write((key+"\n").encode())
    p.stdin.flush()
    oid, kind, size = p.stdout.readline().split()
    assert oid.decode() == key and kind == b"blob"
    data = p.stdout.read(int(size))
    assert p.stdout.read(1) == b"\n"
    return data.decode()


def intervals(ids):
    grouped = []
    for i in sorted(ids):
        if grouped and grouped[-1][1]+1 == i:
            grouped[-1][1] = i
        else:
            grouped.append([i,i])
    return ",".join(str(a) if a==b else f"{a}-{b}" for a,b in grouped)


def count(p, family, files):
    text = contents(p,files["Restart"])
    end = int(re.search(r"theorem sufficient .* bank 1 (\d+)\)", text)[1])
    covered = set()
    spans = set()
    length = bids = exports = 0
    burst = family == "Burst"
    for part,key in files.items():
        if part != "Pilot" and not part.startswith("Range"):
            continue
        text = contents(p,key)
        links = {int(a) for a,b in LINK.findall(text) if a==b}
        assert links.isdisjoint(covered)
        if part != "Pilot":
            (a,b), = SPAN.findall(text)
            here = set(range(int(a),int(b)))
            assert spans.isdisjoint(here) and links <= here
            spans.update(here)
        vals = dict(lists(text))
        assert set(vals) == {"cmd"+str(i) for i in links}
        for v in vals.values():
            length += len(v)
            bids += sum((x>>64)%512 if burst else (x>>68)%2048 for x in v)
        covered.update(links)
    assert spans <= covered <= set(range(1,end))
    if "Paid" in files:
        assert len(spans) == end-1
    seen = set()
    # Read only shelves intersecting the indexed links. Check completeness
    # below so a change of shelf width cannot silently omit exports.
    width = 48 if burst else 40
    needed = {f"Shelf{i//width}" for i in covered}
    for part,key in files.items():
        if part in needed:
            for label,items in lists(contents(p,key)):
                i = int(label.removeprefix("out"))
                if i in covered:
                    assert i not in seen
                    seen.add(i)
                    exports += len(items)
    assert seen == covered
    print(family, f"{len(covered)}/{end-1}", intervals(covered), length, bids, exports,
          "paid" if "Paid" in files else "open", flush=True)


def main():
    print("Family links blocks instructions deposits exports payment",flush=True)
    with subprocess.Popen(["git","cat-file","--batch"],cwd=BASE,
                          stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
        for name, files in sorted(index().items()):
            if "Pilot" in files and "Restart" in files:
                count(p,name,files)
        p.stdin.close()
        assert p.wait() == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
