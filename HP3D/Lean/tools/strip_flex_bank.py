"""Convert replayed numerical proofs into independent kernel block checks."""

from array import array
import marshal
from pathlib import Path
from tempfile import TemporaryFile
from struct import Struct
import sys

from strip_burst_bank import decision, literal
from strip_burst_data import BASE

NAMES = {1: 'steep', 2: 'plain', 5: 'five', 6: 'six', 7: 'seven',
         19: 'nineteen', 20: 'twenty'}
SIZE = 512
HEADER = Struct("<QiiH")
FIRE = Struct("<Qh")
TAG = Struct("<iH")
DUE = Struct("<Hi")
FOOTER = Struct("<Qii256i")
WIDTH = 6
SHELF = 40
PART = 128
# Earlier checkpoints use Direct. Keep their modules exactly reproducible.
LOOKUP_START = {1: 0, 2: 128, 5: 192, 6: 320, 20: 128}


class Spool:
    """Indexed batches. Only decode bytes written here to our private temporary file."""

    def __init__(self):
        self.file = TemporaryFile()
        self.ends = [0]

    def __len__(self):
        return len(self.ends)-1

    def append(self, batch):
        self.file.seek(self.ends[-1])
        self.file.write(marshal.dumps(batch))
        self.ends.append(self.file.tell())

    def __getitem__(self, i):
        if not 0 <= i < len(self):
            raise IndexError(i)
        self.file.seek(self.ends[i])
        return marshal.loads(self.file.read(self.ends[i+1]-self.ends[i]))


def prepare(proof, tags):
    end = proof.stat().st_size - FOOTER.size - 256*175*4
    records, groups = Spool(), Spool()
    # A non-start summary has a positive block number. Zero marks a
    # record with no export. The 256 start references are implicit.
    refs = array("I")
    assert refs.itemsize == 4
    total = exports = fields = 0

    def address(k):
        if k < 0:
            assert k >= -256
            return -1-k
        assert refs[k]
        return refs[k]

    with proof.open("rb") as data, tags.open("rb") as inp:
        data.seek(end)
        mark, plan, count, *roots = FOOTER.unpack(data.read(FOOTER.size))
        assert mark == (1 << 64)-1 and count == 256
        data.seek(0)
        def receive():
            data = inp.read(TAG.size)
            if not data:
                return None
            i, n = TAG.unpack(data)
            assert n <= 9800
            v = 0
            fields = inp.read(n*DUE.size)
            assert len(fields) == n*DUE.size
            for j, (key, fee) in enumerate(DUE.iter_unpack(fields)):
                val = fee + 786432 - 1200*(key//350)
                assert key < 9800 and 524288 <= val < 1048576
                v += (key+(val << 14)) << (34*j)
            return i, n, v

        def send(t, frame, pos):
            i, n, v = t
            nonlocal exports, fields
            assert len(group)<4096 and len(groups)<1048576
            if i >= 0:
                assert not refs[i]
                refs[i] = (len(groups) << 12) + len(group)
            exports += 1
            fields += n
            group.append(pos + (frame << 16) + (n << 52) + (v << 66))

        group = []
        for i in range(256):
            t = receive()
            assert t[0] == -1-i
            send(t, (i//8)%16, 0)
        groups.append(group)
        tag = receive()
        at = start = 0
        while at < end:
            batch = []
            keys = set()
            for i in range(start, start+SIZE):
                if at == end:
                    break
                h, a, b, n = HEADER.unpack(data.read(HEADER.size))
                at += HEADER.size
                assert h < (1 << 36) and n<2048 and -256<=a<i and -256<=b<i
                keys.update(k for k in (a, b) if k<start)
                stream = 0
                payload = data.read(n*FIRE.size)
                for j in range(n-1, -1, -1):
                    label, fee = FIRE.unpack_from(payload, j*FIRE.size)
                    q = label % 512
                    width = 25 if q<394 else {394: 34, 395: 49, 396: 66}[q]
                    cmd = q + ((32768+fee) << 9) + ((label >> 9) << 25)
                    assert cmd < (1 << width)
                    stream = (stream << width) + cmd
                at += n*FIRE.size
                total += n
                batch.append((h,a,b,n,stream))
            lookup = {k: j for j, k in enumerate(sorted(keys, reverse=True))}
            links = sum(address(k) << (32*j) for k, j in lookup.items())
            commands = []
            group = []
            refs.extend(array("I", [0])*len(batch))
            for i, (h,a,b,n,v) in enumerate(batch, start):
                if tag is not None and tag[0]==i:
                    send(tag, h, start+len(batch)-1-i)
                    tag = receive()

                def index(k):
                    return i-1-k if k>=start else i-start+lookup[k]

                commands.append(index(a)+(index(b)<<16)+(h<<32)+(n<<68)+(v<<79))
            groups.append(group)
            records.append((len(keys), links, commands))
            start += len(batch)
        assert at == end and tag is None
    print(plan, len(records), "blocks", start, "nodes", total, "deposits",
          exports, "summaries", fields, "fields", flush=True)
    return plan, groups, records, [address(k) for k in roots]



def packet(name, items, bit_budget=None):
    # A 19-bit length covers a summary with all 9,800 fields as well
    # as an instruction with the maximum of 2,047 long deposits.
    rows = []
    start = 0
    while start < len(items):
        u = bits = 0
        end = start
        for v in items[start:start+32]:
            k = v.bit_length()
            assert v >= 0 and k < 524288
            if end > start and bit_budget is not None and bits+19+k > bit_budget:
                break
            u |= ((v << 19) + k) << bits
            bits += k+19
            end += 1
        rows.append(f"  Packed.Packet.takeWords {end-start} 0x{u:x} <|")
        start = end
    return f"noncomputable def {name} : List ℕ :=\n" + "\n".join(rows) + "\n  []\n\n"


def short_packet(name, items):
    return packet(name, items, 4096)


def directory(count):
    """Keep each body small when a block number is substituted into a selector."""
    entries = [f"shelf{i} n" for i in range(count)]
    src = ""
    divisor = SHELF
    level = 0
    while len(entries) > 24:
        calls = []
        for k in range(0, len(entries), 16):
            name = f"section{level}_{k//16}"
            tree = decision(k, min(k+16, len(entries)), entries.__getitem__)
            src += f"noncomputable def {name} (n : ℕ) : List ℕ :=\n"
            if k+1 < len(entries):
                src += f"  let i := n/{divisor}\n"
            src += f"  {tree}\n\n"
            calls.append(name+" n")
        entries = calls
        divisor *= 16
        level += 1
    tree = decision(0, len(entries), entries.__getitem__)
    return src + f"noncomputable def bank (n : ℕ) : List ℕ :=\n  let i := n/{divisor}\n  {tree}\n\n"


def emit(plan, groups, blocks, roots, ranges, check=False):
    label = NAMES[plan]
    # Keep the offer 7 pilot and first eight ranges byte for byte reproducible.
    verify = "Packed.link" if plan == 7 else "Packed.Pages.link"
    # Retain the tables and pilots already in use. The first packed
    # range is 1 for 19, 0 for 6 and the other new families.
    compact = plan not in (6, 7, 19)
    table = packet if compact else literal
    command = table
    if plan in (1, 2, 20):
        table = short_packet
    prefix = f"Flex{plan}"
    name = f"HP3D.Profile.Runs.Strip.Detour.Library.Flex.W{plan}"

    def header(*imports):
        files = "".join(f"public import HP3D.StripFlex{x}\n" for x in imports)
        return f"""module

{files}
/-! Generated by Lean/tools/strip_flex_bank.py. -/
@[expose] public section
namespace {name}

set_option maxHeartbeats 90000000
set_option maxRecDepth 100000
set_option Elab.async false

"""

    def write(part, src):
        path = BASE / f"Strip{prefix}{part}.lean"
        text = src.rstrip() + f"\n\nend {name}\n"
        if check:
            if path.read_bytes() != text.encode("utf-8"):
                raise ValueError(f"Regenerated source differs from {path}")
        else:
            path.write_text(text)

    def text(i):
        n, v, cmds = blocks[i-1]
        return command(f"cmd{i}", cmds) + f"""theorem link{i} : Packed.Link .{label} bank {i} :=
  {verify} (s:=cmd{i}) (n:={n}) (u:=0x{v:x}) (by decide +kernel)

"""

    # Use two shelf chains for the larger STEEP table.
    shelf_chains = 2 if plan == 1 else 1
    tails = ["Packet" if compact else "Bank"] * shelf_chains
    for k, start in enumerate(range(0, len(groups), SHELF)):
        stop = min(start+SHELF, len(groups))
        src = header(tails[k % shelf_chains])
        for i in range(start, stop):
            src += table(f"out{i}", groups[i])
        select = decision(start, stop, lambda i: f"out{i}")
        if compact:
            src += "noncomputable "
        arg = "i" if stop > start+1 else "_i"
        src += f"def shelf{k} ({arg} : ℕ) : List ℕ :=\n  {select}\n"
        write(f"Shelf{k}", src)
        tails[k % shelf_chains] = f"{plan}Shelf{k}"
    count = (len(groups)+SHELF-1)//SHELF
    src = header(*dict.fromkeys(tails))
    if compact:
        src += directory(count)
    else:
        select = decision(0, count, lambda i: f"shelf{i} n")
        src += f"def bank (n : ℕ) : List ℕ :=\n  let i := n/{SHELF}\n  {select}\n\n"
    src += table("roots", roots)
    write("Store", src)
    end = len(groups)
    src = header(f"{plan}Store", "Target") + f"""theorem entries : Packed.initialOK bank = true := by
  decide +kernel

theorem windows : Packed.complete bank := by
  unfold Packed.complete
  decide +kernel

theorem restarts : Packed.matchesAll bank {end} (bank 0) roots = true := by
  decide +kernel

theorem sufficient (s : Packed.Span .{label} bank 1 {end}) : Packed.Proved .{label} :=
  ⟨bank,{end},roots,entries,windows,restarts,s⟩
"""
    write("Restart", src)
    dense = max(range(1, end), key=lambda b: sum((v >> 68) % 2048 for v in blocks[b-1][2]))
    pilot = sorted({1, dense})
    print("pilot", pilot, flush=True)
    imports = [f"{plan}Store"]
    if plan != 7:
        imports.append("Pages")
    write("Pilot", header(*imports) + "".join(text(i) for i in pilot))
    if not ranges:
        return

    def combine(terms):
        if len(terms) == 1:
            return terms[0]
        k = len(terms)//2
        return f"(Packed.Span.append {combine(terms[:k])} {combine(terms[k:])})"

    # Start a new import chain at every STEEP part. This keeps the
    # environment small and makes the parts independently resumable.
    tails = []
    spans = []
    for k, start in enumerate(range(1, end, WIDTH)):
        stop = min(start+WIDTH, end)
        new_part = k == 0 or (plan == 1 and k % PART == 0)
        if new_part:
            tails.append(f"{plan}Pilot")
        last = tails[-1]
        if plan == 7 and k == 8:
            src = header(last, "Pages")
            verify = "Packed.Pages.link"
        elif plan == 19 and k == 1:
            src = header(last, "Packet")
            command = packet
        elif plan == 19 and k == 2:
            src = header(last, "Direct")
            verify = "Packed.Direct.link"
        elif plan == 6 and k == 0:
            src = header(last, "Direct", "Packet")
            verify = "Packed.Direct.link"
            command = packet
        elif plan == 19 and k == 0:
            src = header(last, "Fast")
            verify = "Packed.Fast.link"
        elif (plan == 1 and new_part) or LOOKUP_START.get(plan) == k:
            src = header(last, "Lookup")
            verify = "Packed.Lookup.link"
        elif plan not in (7, 19) and new_part:
            src = header(last, "Direct")
            verify = "Packed.Direct.link"
        else:
            src = header(last, "Links") if k == 0 else header(last)
        src += "".join(text(i) for i in range(start, stop) if i not in pilot)
        result = combine([f"(Packed.Span.single link{i})" for i in range(start, stop)])
        src += f"theorem span{k} : Packed.Span .{label} bank {start} {stop} :=\n  {result}\n"
        write(f"Range{k}", src)
        tails[-1] = f"{plan}Range{k}"
        spans.append(f"span{k}")
    src = header(*dict.fromkeys(tails), f"{plan}Restart")
    if plan == 1:
        # Each part is one consecutive interval. Join them in block order.
        chunks = []
        for k in range(0, len(spans), PART):
            piece = f"part{k//PART}"
            a, b = 1 + WIDTH*k, min(end, 1 + WIDTH*(k+PART))
            src += f"theorem {piece} : Packed.Span .{label} bank {a} {b} :=\n"
            src += f"  {combine(spans[k:k+PART])}\n\n"
            chunks.append(piece)
        spans = chunks
    write("Paid", src + f"""theorem full : Packed.Span .{label} bank 1 {end} :=
  {combine(spans)}

theorem paid : Packed.Proved .{label} := sufficient full
""")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    emit(*prepare(Path(sys.argv[1]), Path(sys.argv[2])), "--ranges" in sys.argv[3:],
         check="--check" in sys.argv[3:])
