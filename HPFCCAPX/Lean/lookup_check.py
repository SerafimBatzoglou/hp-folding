"""Compare Lean's actual candidate decoder against independently assigned tip sites.

Coordinates are injective artificial test data. They do not form a walk.
No spacer, full word or role witness table is supplied to the decoder.
"""
from pathlib import Path
from subprocess import check_output

from compiler_check import expected


def ports():
    # Map signed arm codes to the absolute indices of their P tips.
    # The positive arm has width base+i, the other base+(i-1 mod q).
    q = 432
    base = 5000 + 10*q
    gap = 10**5 * (1 + q*4*2*(base+q) + 100) - 1
    start = 0
    result = {}
    for k, name in enumerate(("ab", "bc", "ac")):
        width = 312 if k == 2 else 600
        for j, tag in enumerate(expected(name, k)):
            i = abs(tag) - 1
            size = 2*(base+i) + 1 + 2*(base+(i-1) % q)
            packet = 4*k + j//width
            result.setdefault((packet, -tag), []).append(start)
            result.setdefault((packet, tag), []).append(start+size-1)
            start += size
        start += gap
    return result


def probe(p, mode):
    changes = {}
    answers = []
    for j in range(4):
        current = []
        for bit in range(2):
            a, c = (j+bit+2) % 2, ((j+bit+2) % 4)//2
            for h, test in enumerate([a, 2, 3, 4+c]):
                tag = 2*(108*bit + 18*test + 2)+1
                o, = p[8+j, tag]
                _, x, y = p[8+j, -tag-2]
                assert o < x and x+1 == y
                # A and C choose offering packets of the right kind. For each B
                # value, assign its four requests bijectively to the four offers.
                if h == 0:
                    donor = (j+2) % 4
                elif h == 3:
                    donor = 4+(j+1) % 4
                else:
                    eligible = [u for u in range(8) if p[u, tag][0]+1 == p[u, tag][1]]
                    assert len(eligible) == 4
                    donor = eligible[j]
                assert p[donor, tag][0]+1 == p[donor, tag][1]
                where = p[donor, tag][0]
                found = str(donor)
                if mode == "absent":
                    current.append("-")
                    continue
                if mode == "wrong arm" or (mode == "mixed" and (j+h+bit) % 3 == 0):
                    where = p[donor, -tag][0]
                    found = "-"
                if mode == "shifted":
                    donor = (donor + 3) % 8
                    where = p[donor, tag][-1]
                    found = str(donor)
                # The unmodified sites (2n,2n²,0) form a parabola. The target
                # is off it and distinct for every through index o.
                target = (o+y-x, o*o+y*y-x*x)
                assert target[1] != target[0]**2
                assert where not in changes and target not in changes.values()
                changes[where] = target
                current.append(found)
        pair = "-" if "-" in (current[0], current[3]) else current[0]+"/"+current[3]
        answers.extend([pair] + current)
    return " ".join(f"{n},{x},{y}" for n, (x,y) in changes.items()), answers


def main():
    p = ports()
    runs = [probe(p, mode) for mode in ("absent", "donor", "wrong arm", "mixed", "shifted")]
    data = "".join(line+"\n" for line, _ in runs)
    want = [v for _, answers in runs for v in answers]
    actual = check_output(["lake", "env", "lean", "-DautoImplicit=false",
                           "-DwarningAsError=true", "--run", "LookupCheck.lean"],
                          text=True, input=data, cwd=Path(__file__).resolve().parent).splitlines()
    assert len(actual) == len(want), (len(actual), len(want))
    for i, (got, target) in enumerate(zip(actual, want)):
        assert got == target, (i//36, i%36, got, target)
    print(f"{32*len(runs)} probes and {4*len(runs)} candidate pairs match,"
          f" including {want.count('-')} missing results")


if __name__ == "__main__":
    main()
