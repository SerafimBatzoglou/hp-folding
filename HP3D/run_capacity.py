"""Resources used by the canonical SCAN_CONE decomposition."""
from itertools import product
from scan_budget import deviations
from scan_cone import change, examples
from paired_cubic import Form
import fourth_run_profile
from slot_cubic import potentials

if not __debug__:
    raise RuntimeError('Enable assertions')


def forms():
    z = [Form({j: 1}) for j in range(780)]
    f = [z[k]+z[k+286] for k in (29, 52, 71, 187, 199, 203)]
    v, *rest = deviations()
    delta = rest[8:]
    delta.append(-1*sum(delta))
    for t in range(6):
        size = f[t]-f[t+1] if t < 5 else f[t]
        for i, j in product((-1, 1), repeat=2):
            yield size-i*delta[t]-(1+int(t == 5))*j*delta[t+1]
    for i in (-1, 1):
        yield 2*z[1]-sum(f)-i*delta[-1]
    for k in (0, 286):
        yield z[2]-z[1]-v-z[k+31]-z[k+29]+z[k+61]


def demand(ray):
    d = [*ray[9:], -sum(ray[9:])]
    q = list(map(abs, d))
    return (*(a+b for a, b in zip(q[:5], q[1:6], strict=True)), q[5]+2*q[6], q[6])


def verify():
    edges = fourth_run_profile.graph()
    for j, f in enumerate(forms()):
        assert potentials([(a, b, sum(z[k]*w for k, w in f.items())) for a, b, z in edges]), j
    assert j == 27
    rays = [r for r, _ in examples()]
    assert len(rays) == 67
    for i, j in product(range(1, 8), repeat=2):
        if i == j:
            continue
        r = change(i, j)
        lengths = (j-1, i, i-1, j)
        assert demand(r) == (*(lengths.count(t) for t in range(1, 6)),
                             sum(k >= 6 for k in lengths), lengths.count(7))
    assert all(not any(demand(r)) for r in rays if not any(r[9:]))
    print(28*len(edges), 'arc tests and 67 demands')


if __name__ == '__main__':
    verify()
