"""Independent integer search for the boundary in MiddleSharp.

Run after lake build. The evaluation is read only for comparison.
The Lean proofs use kernel reduction and never depend on this script.
"""
from ast import literal_eval
from subprocess import check_output


def feasible(c, goal):
    m = (c-1)//2
    T = 2*(goal-1)+1
    # Reverse the order of enumeration relative to the b-first proof.
    for n, l in {(m,c//2), (c//2,m)}:
        for a in range((n+1)//2, n+1):
            for b in range((l+1)//2, min(a,l)+1):
                j = n*l+2*a*b-T*(a+b)
                d = 2*a*(l+2*b-T)-4*b*b
                if d > 4*l:
                    continue
                # The left inequality is equivalent to
                # 7*(u-32)^2 <= 7168 - 96*(j+2m).
                u = min(2*m, max(32, (d+3)//4))
                if d <= 4*u and 7*(u-32)**2 <= 7168-96*(j+2*m):
                    return True
    return False


if __name__ == '__main__':
    assert __debug__
    targets = {}
    for c in range(61,901):
        targets.setdefault((69*c+199)//200, c)
    tasks = [(c,g) for g,c in targets.items()] + [(62,22), (68,24)]
    assert len(tasks) == 292 and len(set(tasks)) == 292
    hard = [i for i,(c,g) in enumerate(tasks) if feasible(c,g)]
    actual = check_output(['lake','env','lean','--stdin'], text=True, input="""
import SquareFold.MiddleSharp
open SquareFold
#eval IO.println (((List.finRange 292).filter fun i => !Middle.easy i).map Fin.val)
""")
    assert hard == literal_eval(actual)
    print('All requests agree.', len(tasks)-len(hard), 'excluded,', len(hard), 'feasible.')
