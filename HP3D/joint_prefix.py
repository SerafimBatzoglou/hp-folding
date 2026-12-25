"""Inputs and checks for the two joint bonus prefix proofs."""
from pathlib import Path
from hashlib import sha256
from subprocess import run
from tempfile import TemporaryDirectory
import sys

import crossing
from group_checks import IDS
import lookahead
import retained

ROOT = Path(__file__).resolve().parent
EXTENDED = IDS+(690, 697, 698, 117, 115, 577, 682, 567, 568, 547, 121, 118, 113,
                570, 523, 575, 558, 552, 548, 272, 524, 271, 406, 292, 593, 405,
                557, 519, 431, 418, 290, 130, 289, 410)
assert len(set(EXTENDED)) == len(EXTENDED) == 175


def line(values):
    return ' '.join(map(str, values))


def forward(ids=IDS, *, steep=False, offset_file=None):
    yield (ROOT/'endpoint_credits.txt').read_text()
    moves = [(p, n, m, j, rows[-1], v-m.bit_count())
             for (n, m), entries in crossing.menu().items() for p, j, rows, v in entries]
    yield str(len(moves))
    for move in sorted(moves):
        yield line(move)
    for j in ids:
        k, masks = retained.catalogue()[j]
        yield line((k, lookahead.catalogue()[j][1], len(masks), *sorted(masks)))
    for p, growth in ((0, False), (1, False), (1, True)):
        for j in ids:
            b = lookahead.credit(p, j, growth)
            yield line(-1 if b[i] == 255 else b[i] for i in ids)
    for name in ('switch_labels.txt', 'tariff_dense.txt'):
        yield (ROOT/name).read_text()
    if ids == EXTENDED:
        name = offset_file or ('steep_prices.txt' if steep else 'extended_prices.txt')
        yield (ROOT/name).read_text()


def flip(bits, width):
    return int(format(bits, f'0{width}b')[::-1], 2)


def replay(ids=IDS, *, steep=False, offset_file=None):
    import endpoint_bonus
    import lookahead_checks
    import retained_checks
    table, _, matrices = retained_checks.geometry()
    growth = [list(map(int, row.split())) for row in
              lookahead_checks.geometry(growth=True).splitlines()[-723:]]
    data = table.splitlines()
    payments = endpoint_bonus.payments()
    yield str(len(payments))
    for (j, m, i), bonuses in sorted(payments.items()):
        k = int(data[1+j].split()[0])
        yield line((j, flip(m, k-1), k-1-i, *bonuses))
    yield str(len(crossing.paths()))
    for p, (j, k, l), h, routes in crossing.paths():
        mask = int(''.join('0' if route is None else '1' for route in routes), 2)
        payment = growth[k][j]+matrices[0][l][k] if not p else matrices[0][k][j]+growth[l][k]
        a, b, c = (int(data[1+i].split()[0]) for i in (j, k, l))
        assert len(h) == a+b+c == len(routes)+1
        assert 0 <= payment <= 5*(b+c)
        yield line((p, len(h), mask, j, l, payment))
    for j in ids:
        k, n, *masks = map(int, data[j+1].split())
        yield line((k, lookahead.catalogue()[j][1], n, *(flip(m, k-1) for m in masks)))
    for matrix in (*matrices, growth):
        for i in ids:
            yield line(matrix[j][i] for j in ids)
    a, b = [(ROOT/name).read_text().split() for name in ('switch_labels.txt', 'tariff_dense.txt')]
    prices = [(int(x)+int(y)+24)//50 for x, y in zip(a, b, strict=True)]
    assert len(prices) == 3616
    if ids == EXTENDED:
        name = offset_file or ('steep_prices.txt' if steep else 'extended_prices.txt')
        offsets = list(map(int, (ROOT/name).read_text().split()))
        assert len(offsets) == 256 and min(offsets) >= 0 and max(offsets) <= (46 if steep else 34)
        for i in range(113):
            k = int(data[i+1].split()[0])
            index = 4*(lookahead.catalogue()[i][1]-3)+k//3-1
            for p in range(2):
                for w in range(16):
                    prices[p*1808+16*i+w] += offsets[p*128+8*w+index]
    for p in (0, 1):
        for w in range(16):
            yield line(prices[p*1808+16*i+w] for i in range(113))


def check(mode, *, resume=False, extended=False, steep=False):
    assert mode in ('forward', 'replay')
    assert not (extended and steep)
    ids = EXTENDED if extended or steep else IDS
    source = '\n'.join(forward(ids, steep=steep) if mode == 'forward' else replay(ids, steep=steep))+'\n'
    flags = ['-DEXTRA_ROWS'] if extended or steep else []
    if steep:
        flags.append('-DSTEEP')
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/mode
        run(['clang++', '-O3', '-std=c++17', '-Wall', '-Wextra',
             *flags, ROOT/f'joint_{mode}.cpp', '-o', exe], check=True)
        def part(*args):
            result = run([exe, *args], text=True, input=source, stdout=-1, check=True)
            return tuple(map(int, result.stdout.split()))
        if resume:
            key = sha256(source.encode()+(ROOT/f'joint_{mode}.cpp').read_bytes()).hexdigest()
            folder = ROOT/'.scratch'/('joint_'+mode+'_'+key)
            folder.mkdir(parents=True, exist_ok=True)
            records = []
            for index in (range(32) if mode == 'forward' else reversed(range(32))):
                file = folder/str(index)
                if not file.exists():
                    item = part(str(index))
                    print(mode, index, item, flush=True)
                    tmpfile = file.with_suffix('.tmp')
                    tmpfile.write_text(line(item)+'\n')
                    tmpfile.replace(file)
                row = tuple(map(int, file.read_text().split()))
                assert len(row) == 6 and 2*row[1]-row[0] == 8
                if steep:
                    expected = (ROOT/'steep_parts.txt').read_text().splitlines()
                    assert len(expected) == 32 and line(row) == expected[index]
                records.append(row)
            counts = tuple((sum if j in (0, 1, 5) else max)(col)
                           for j, col in enumerate(zip(*records, strict=True)))
        else:
            counts = part()
        print(mode, counts, flush=True)
        assert 2*counts[1]-counts[0] == 256
        if steep:
            assert counts == (7874122634, 3937061445, 205, 1488, 166, 1155482480)
        elif extended:
            assert counts == (1784130476, 892065366, 150, 1468, 156, 250477264)
        else:
            assert counts == (883736670, 441868463, 115, 1428, 127, 134705722)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)<2 or set(sys.argv[2:])-{'--resume', '--extended', '--steep'}:
        raise ValueError('Specify forward or replay, optionally --resume and --extended or --steep')
    check(sys.argv[1], resume='--resume' in sys.argv, extended='--extended' in sys.argv,
          steep='--steep' in sys.argv)
