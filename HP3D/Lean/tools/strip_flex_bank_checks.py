"""Test the large-graph build order on empty blocks, without a payment claim.

Run from HP3D after lake build HP3D.StripFlexLookup HP3D.StripFlexPacket.
The synthetic imports and range boundaries are checked separately. Lean
checks the generated span assembly and must reject a duplicated range.
"""

from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

import strip_flex_bank as bank
from strip_flex_readback import lists


def packets():
    # Include zero, a single oversized item, a full chunk and a tail.
    items = [0,1,2**4076-1,2**333266-1,0]*5 + list(range(64)) + [0]
    for encoder in [bank.packet,bank.short_packet]:
        assert list(lists(encoder("cmd1",items))) == [("cmd1",items)]


def schedule(folder):
    size = 769
    with patch.object(bank,"BASE",folder):
        # When the last selector has only one choice its argument is unused.
        bank.emit(1,[[]]*41,[(0,0,[])]*40,[],False)
        assert "def shelf1 (_i : ℕ)" in (folder/"StripFlex1Shelf1.lean").read_text()
        bank.emit(1,[[]]*(1+size),[(0,0,[])]*size,[],True)

    def read(part):
        return (folder/f"StripFlex1{part}.lean").read_text()

    namespace = "HP3D.Profile.Runs.Strip.Detour.Library.Flex.W1"
    for path in folder.glob("StripFlex1*.lean"):
        text = path.read_text()
        assert text.count(f"\nnamespace {namespace}\n") == 1, path
        assert text.endswith(f"\nend {namespace}\n"), path

    def deps(part):
        return re.findall(r"^public import HP3D.StripFlex(\w+)$",read(part),re.M)

    assert deps("Store") == ["1Shelf18","1Shelf19"]
    for j in range(20):
        assert deps(f"Shelf{j}") == (["Packet"] if j<2 else [f"1Shelf{j-2}"])
    for j in range(129):
        want = ["1Pilot","Lookup"] if j in (0,128) else [f"1Range{j-1}"]
        assert deps(f"Range{j}") == want
    assert deps("Paid") == ["1Range127","1Range128","1Restart"]

    def body(part):
        return read(part).split("set_option Elab.async false\n")[1].split("\nend ")[0]

    # In one temporary module, use the actual generated numerical definitions
    # and proof terms. No restart hypotheses and no final payment declaration.
    src = """import HP3D.StripFlexLookup
import HP3D.StripFlexPacket

namespace HP3D.Profile.Runs.Strip.Detour.Library.Flex.ScheduleTest
set_option maxHeartbeats 90000000
set_option maxRecDepth 100000
set_option Elab.async false
"""
    src += "".join(body(f"Shelf{j}") for j in range(20))
    src += body("Store") + body("Pilot")
    src += "".join(body(f"Range{j}") for j in [128,*range(128)])
    src += body("Paid").split("theorem paid")[0]
    src += "\nend HP3D.Profile.Runs.Strip.Detour.Library.Flex.ScheduleTest\n"
    assert "bank 1 770" in src and "bank 769 770" in src

    def test(text):
        path = folder/"ScheduleTest.lean"
        path.write_text(text)
        return subprocess.run(["lake","env","lean","-j1","-DwarningAsError=true",path],
                              cwd=Path(__file__).resolve().parents[1],capture_output=True,text=True)

    ok = test(src)
    if ok.returncode:
        raise RuntimeError((ok.stdout[:1500], ok.stderr[:500]))
    print("accepted all 769 empty blocks in 129 ranges",flush=True)
    bad = src.replace("Packed.Span.append part0 part1","Packed.Span.append part0 part0")
    assert src != bad
    fail = test(bad)
    assert fail.returncode and "mismatch" in fail.stdout.lower() and "part0" in fail.stdout
    print("rejected a duplicate first part at the 768-block boundary",flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    packets()
    with TemporaryDirectory(dir=Path(__file__).resolve().parents[1]) as folder:
        schedule(Path(folder))
