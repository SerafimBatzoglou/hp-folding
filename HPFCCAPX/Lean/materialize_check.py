"""Compare every saved bit in a small constraint system with independently indexed masks."""
from pathlib import Path
from subprocess import run


def bit(x, i):
    return (x >> (i % 4)) & 1


def check(data):
    rows = data.splitlines()
    assert rows[0] == "N 4 5 1341"
    assert len(rows) == 1 + 5*256 + 3*16
    for line in rows[1:]:
        tag, *args = line.split()
        if tag == "T":
            i, left, right, k, got = map(int, args)
            assert left == (i+1) % 4 and right == (3*i) % 4
            x, y = divmod(k, 16)
            assert got == bit(x, i) ^ bit(y, i+2)
        else:
            assert tag == "D"
            j, pos, k, got = map(int, args)
            assert pos == (2*j+1) % 4 and got == 1-bit(k, j+1)
    print("Checked 1,280 edge values and 48 designated readings.")


if __name__ == "__main__":
    result = run(["lake", "env", "lean", "-M3500", "-DautoImplicit=false",
                  "-DwarningAsError=true", "--run", "MaterializeCheck.lean"],
                 text=True, cwd=Path(__file__).resolve().parent, stdout=-1, check=True)
    check(result.stdout)
