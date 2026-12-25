"""Absolute target refinement at terminal orders. Lean checks the tree."""
import re, subprocess


def refined(bits, t, helper, extra):
    word = subprocess.check_output(
        [str(helper), "--residual"], input=f"{t} 0 {bits}\n", text=True
    ).strip()
    assert "#" in word and ".impossible" not in word

    def shot(m):
        tag = m[1]
        extra.stdin.write(f"{t} {tag}\n")
        extra.stdin.flush()
        answer = extra.stdout.readline().strip()
        assert answer and answer != "-", tag
        return answer

    return re.sub(
        r"#([013]+)", shot, word.replace(".branch", ".odd").replace(".leaf", ".simple")
    )


def rich_body(label, m, t, k, x, bits, helper, extra):
    tree = refined(bits, t, helper, extra)
    bit = str(m - x.bit_count() == k).lower()
    return (
        f"theorem {label} : Range {m} {t} {x<<k} {(x+1)<<k} := by\n"
        f"  apply Range.refined (k := {k}) (x := {x}) (bit := {bit})\n"
        f"    (tree := {tree}) (by decide)\n"
        f"  decide +kernel\n"
    )
