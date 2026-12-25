"""Check emitted numerical fields against a candidate and its independent tags.

This reverses the Lean text format. It neither imports the generator nor proves
physical validity. The Lean block theorems check the actual terms.
"""

from array import array
from pathlib import Path
import re
from struct import Struct
import sys

DECL = re.compile(r"^(noncomputable )?def (roots|cmd\d+|out\d+) : List ℕ :=(?: \[\n?|$)", re.M)
WORD = re.compile(r"  Packed.Packet.takeWords (\d+) 0x([0-9a-f]+) <\|\n")
LINK = re.compile(r"^  Packed\.(?:(?:Direct|Lookup|Fast|Pages)\.)?link \(s:=cmd(\d+)\) \(n:=(\d+)\) "
                  r"\(u:=0x([0-9a-f]+)\) \(by decide \+kernel\)$", re.M)
RECORD = Struct("<QiiH")
BID = Struct("<Qh")
TAG = Struct("<iH")
FIELD = Struct("<Hi")
FOOT = Struct("<Qii256i")


def lists(text):
    for m in DECL.finditer(text):
        pos = m.end()
        vals = []
        if m[1]:
            # A field's low 19 bits give its length. Read in output
            # order, even when some fields have no significant bits.
            if text[pos:pos+1] == "\n":
                pos += 1
            while (part := WORD.match(text, pos)):
                count, val = int(part[1]), int(part[2], 16)
                assert 1 <= count <= 32
                for _ in range(count):
                    k = val & 524287
                    val >>= 19
                    vals.append(val & ((1 << k)-1))
                    val >>= k
                assert val == 0
                pos = part.end()
            assert text[pos:pos+4] == "  []"
        else:
            end = text.index("]", pos)
            vals = [int(s, 16) for s in re.findall(r"0x([0-9a-f]+)", text[pos:end])]
        yield m[2], vals


def parts(prefix, kind):
    idx = 0
    while (p := prefix.with_name(prefix.name+kind+str(idx)+".lean")).exists():
        yield p.read_text()
        idx += 1
    assert idx


def commands(prefix):
    def file(src):
        d = dict(lists(src))
        for a, b, c in LINK.findall(src):
            yield int(a), (d.pop("cmd"+a), int(b), int(c,16))
        assert not d

    pilot = dict(file(prefix.with_name(prefix.name+"Pilot.lean").read_text()))
    assert pilot
    i = 1
    for src in parts(prefix, "Range"):
        for j, item in file(src):
            while i in pilot:
                yield pilot.pop(i)
                i += 1
            assert i == j
            yield item
            i += 1
    while i in pilot:
        yield pilot.pop(i)
        i += 1
    assert not pilot


def check(prefix, proof, tags):
    end = proof.stat().st_size - FOOT.size - 179200
    summaries = (v for src in parts(prefix, "Shelf") for v in lists(src))
    offsets, exports = [], array("i")
    counts = [0,0,0,0]

    def locate(q):
        b, j = divmod(q,4096)
        assert offsets[b]+j < offsets[b+1]
        return exports[offsets[b]+j]

    def group(block, frontier, history):
        label, values = next(summaries)
        assert label == f"out{block}"
        for pos, c in enumerate(values):
            c, back = divmod(c,65536)
            c, h = divmod(c,1<<36)
            c, m = divmod(c,16384)
            i,n = TAG.unpack(tag.read(TAG.size))
            if block:
                assert i == frontier-1-back and h == history[~back]
            else:
                assert len(values)==256 and i == -1-pos and h == (pos//8)%16 and back == 0
            assert n == m
            fields = tag.read(FIELD.size*n)
            assert len(fields) == n*FIELD.size
            for k,r in FIELD.iter_unpack(fields):
                c,t = divmod(c,1<<34)
                amount, key = divmod(t,16384)
                assert key == k < 9800 and r == amount - 786432 + 1200*(k//350)
            assert not c
            counts[3] += n
            exports.append(i)
        offsets.append(len(exports))

    with proof.open("rb") as src, tags.open("rb") as tag:
        offsets.append(0)
        group(0,0,[])
        row = 0
        for b, (cmd, n, u) in enumerate(commands(prefix), 1):
            assert 1 <= len(cmd) <= 512 and row == 512*(b-1)
            prev = []
            for _ in range(n):
                u, ref = divmod(u,1<<32)
                assert ref < b*4096
                prev.append(locate(ref))
            assert u == 0
            stack = prev[::-1]
            history = []
            for c in cmd:
                h,a,d,m = RECORD.unpack(src.read(RECORD.size))
                c,i = divmod(c,65536)
                c,j = divmod(c,65536)
                c,frame = divmod(c,1<<36)
                c,count = divmod(c,2048)
                assert stack[~i] == a and stack[~j] == d and frame == h and count == m
                for _ in range(m):
                    label,r = BID.unpack(src.read(BID.size))
                    c,t = divmod(c,1<<25)
                    fee,k = divmod(t,512)
                    bits = 0 if k<394 else {394:9,395:24,396:41}[k]
                    c,extra = divmod(c,1<<bits)
                    assert label == 512*extra+k and fee == r+32768
                assert c == 0
                history.append(h)
                stack.append(row)
                row += 1
                counts[2] += m
            group(b,row,history)
            counts[0] = b
        assert src.tell() == end and not tag.read(1) and next(summaries,None) is None
        mark,plan,count,*roots = FOOT.unpack(src.read(FOOT.size))
        store = prefix.with_name(prefix.name+"Store.lean").read_text()
        refs = dict(lists(store))["roots"]
        assert mark == (1<<64)-1 and count==256 and prefix.name == f"StripFlex{plan}"
        assert [locate(r) for r in refs] == roots
        counts[1] = row
    print(plan,counts[0],"blocks",counts[1],"nodes",counts[2],"deposits",
          len(exports),"summaries",counts[3],"fields",flush=True)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit("Run with assertions enabled and arguments PREFIX PROOF TAGS")
    check(*map(Path,sys.argv[1:]))
