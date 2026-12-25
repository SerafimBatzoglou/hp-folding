"""Cross-check Lean traceback against independent prefix DP and physical offers."""
from collections import Counter, defaultdict
from itertools import product
import os
import random
import subprocess

from check_intervals import ALPHABET, HERE, row_bands, verify


def run(name, data=""):
    result = subprocess.run(["lake", "env", "lean", "-j2", "--run", name + ".lean"],
                            cwd=HERE, env={**os.environ, "LEAN_NUM_THREADS": "2"},
                            capture_output=True, input=data, check=True, text=True)
    return result.stdout.splitlines()


def fixed_rules():
    rules = defaultdict(dict)
    witness = {}
    for line in run("CheckIntervals"):
        l, h, tag, fee, regular, *ms = map(int, line.split())
        if not regular:
            continue
        choices = [[a for a in ALPHABET if m >> (a if a != 10 else 0) & 1] for m in ms]
        for word in product(*choices):
            rules[l, h, word][tag] = fee
            witness[tag] = word
    assert len(witness) == 67
    return rules, witness.values()


def offers(l, h, w, rules):
    table = row_bands.TABLES[2*l+h]
    out = {0: 0, **rules.get((l, h, w), {})}
    n = len(w)
    if w[-1] in (0, 1):
        # Work backwards from the terminal short symbol. No earlier short
        # may intervene after the forced prefix.
        prev = max((i for i in range(n-1) if w[i] < 2), default=-1)
        if n >= 2 and w[0] in (4, 5, 15) and prev < 1:
            out[1] = table[35]
        if n >= 3 and w[0] == 2 and prev < 2:
            out[2] = table[15]
        if n >= 4 and w[1] in (3, 13) and prev < 2:
            out[3] = table[70]
        if n == 2 and w[0] in (3, 13):
            out[4] = table[70]
    if n == 3 and w[:2] == (10, 2):
        out[5] = table[15]
    if n == 3 and w[0] == 10 and w[1] in (7, 17) and w[2] == 1:
        out[6] = table[70]
    if n == 4 and w[:3] == (2, 0, 2):
        out[7] = table[15]
    if n == 4 and w[0] in (3, 13) and w[1] == 10 and w[2] in (3, 13):
        out[8] = table[50]
    return out


def rows(seeds):
    rng = random.Random(199500)
    for n in range(3):
        yield from product(ALPHABET, repeat=n)
    for seed in seeds:
        yield (*rng.choices(ALPHABET, k=1), *seed, *rng.choices(ALPHABET, k=1))
    for _ in range(52):
        yield tuple(rng.choices(ALPHABET, k=rng.randint(3, 11)))
    yield from [(2, 0, 0), (4, 10, 5, 0), (2, 0, 6, 0), (2, 0, 2, 1), (0, 13, 10, 1),
                (10, 17, 1), (3, 10, 13, 4), (15, 10, 0, 1), (2, 0, 1, 0),
                (4, *(10,)*16, 1), (10, 3, 2, 1, 15, 2, 4, 0, 4, 1, 0)]


def main():
    rules, seeds = fixed_rules()
    cases = list(product(range(2), range(2), sorted(set(rows(seeds)))))
    data = "".join(" ".join(map(str, (l, h, *w))) + "\n" for l, h, w in cases)
    lines = run("CheckRowOpt", data)
    stats = Counter()
    paid = Counter()
    for (l, h, word), line in zip(cases, lines, strict=True):
        dp = [0]
        for j in range(1, len(word)+1):
            dp.append(max(dp[i] + max(offers(l, h, word[i:j], rules).values())
                          for i in range(j)))
        i = score = 0
        it = iter(map(int, line.split()))
        for size, tag, price in zip(it, it, it, strict=True):
            assert size > 0 and i+size <= len(word)
            block = word[i:i+size]
            choices = offers(l, h, block, rules)
            assert choices[tag] == price == max(choices.values()), (l, h, block, tag, price)
            if tag:
                verify(block, row_bands.TABLES[2*l+h], price, tag, paid)
            score += price
            stats[tag] += 1
            i += size
        assert (i, score) == (len(word), dp[-1]), (l, h, word, line, dp)
    assert set(range(1, 9)) <= paid.keys()
    print("rows", len(cases), "moves", stats.total(), "paid", paid.total(),
          "distinct paid tags", len(paid), "specials", sorted(t for t in paid if t <= 8))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
