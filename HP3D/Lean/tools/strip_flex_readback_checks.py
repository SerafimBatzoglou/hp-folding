"""Change one bit in each of five places in the offer 19 source, in memory."""

from pathlib import Path
import re
import sys
from unittest.mock import patch

from strip_flex_readback import check


def reject(prefix, proof, tags, part, pattern, bit):
    file = prefix.with_name(prefix.name+part+".lean")
    original = Path.read_text
    s = original(file)
    m = re.search(pattern, s)
    assert m
    new = int(m[1],16) ^ (1 << bit)
    changed = s[:m.start(1)] + f"{new:x}" + s[m.end(1):]

    def read(path, *args, **kwargs):
        return changed if path == file else original(path, *args, **kwargs)

    with patch.object(Path, "read_text", read):
        try:
            check(prefix, proof, tags)
        except (IndexError, AssertionError):
            print("rejected",part,bit,flush=True)
            return
        raise RuntimeError((part,bit))


def test(prefix, proof, tags):
    check(prefix, proof, tags)
    packet = r"takeWords 32 0x([a-f0-9]+)"
    # First command has width 38. The second one has a deposit.
    v = int(re.search(packet,prefix.with_name("StripFlex19Range1.lean").read_text())[1],16)
    assert v%524288 == 38 and (v >> 57)%524288 == 104
    assert (v >> (57+19+68))%2048 == 1
    for part, pattern, bit in [
        ("Range1",packet,19),                   # internal child index
        ("Range1",packet,57+19+79+9),           # deposit
        ("Range1",r"\(u:=0x([0-9a-f]+)\)",0),   # imported address
        ("Shelf0",r"def out0 : List ℕ := \[\s+0x([a-f0-9]+)",66+14),
        ("Store",r"def roots : List ℕ := \[\s+0x([a-f0-9]+)",0),
    ]:
        reject(prefix, proof, tags, part, pattern, bit)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit("Run with assertions enabled and arguments PREFIX19 PROOF TAGS")
    test(*map(Path, sys.argv[1:]))
