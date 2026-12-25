"""Compare the bounded-sum interpreter with direct squared-distance scoring."""
from pathlib import Path
from random import Random
from subprocess import run

from step_code_check import score


def examples():
    for w in ['', '0', '1', '11', '101', '111']:
        for k in range(16 ** max(0, len(w)-1)):
            yield w, ''.join(str((k >> i) & 1) for i in range(4 * (len(w)-1)))
        yield w, '0'
    g = Random(718)
    for j in range(64):
        n = g.randrange(4, 9)
        w = ''.join(g.choices('01', k=n))
        yield w, ''.join(format(g.randrange(12), '04b')[::-1] for _ in range(n-1))
        yield w, '0' * (4 * (n-1) + (-1)**j)


def main():
    tests = sorted(set(examples()))
    data = ''.join(w+'\n'+a+'\n' for w, a in tests)
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                  "-DwarningAsError=true", "--run", "ScanProbe.lean"],
                 input=data, cwd=Path(__file__).resolve().parent,
                 text=True, stdout=-1, check=True)
    wrong = invalid = scored = positive = 0
    for (w, a), line in zip(tests, result.stdout.splitlines(), strict=True):
        v, cost = map(int, line.split())
        if len(a) != max(0, len(w)-1)*4:
            want = 0
            wrong += 1
        else:
            want = 1 + score(w.replace('1', 'H').replace('0', 'P'), int(a[::-1] or '0', 2))
            invalid += want == 0
            scored += want > 0
            positive += want > 1
        assert v == want, (w, a, v, want)
        if len(w) <= 2:
            assert cost > v, (w, a, v, cost)
    print(f"{len(tests)} strings. {wrong} wrong lengths, {invalid} invalid paths, "
          f"{scored} legal, {positive} with positive score.")


if __name__ == "__main__":
    main()
