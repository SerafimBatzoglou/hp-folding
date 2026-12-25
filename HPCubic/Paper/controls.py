"""Corrupt proofs in memory. All original sources stay read-only."""
import re
from unittest.mock import patch

import rows
import routes
import trials


def must_fail(test, *args):
    try:
        test(*args)
    except AssertionError:
        return
    raise RuntimeError(f"unexpected acceptance by {test.__name__}")


def numerical():
    text = (trials.ROOT/"Trials/Batch01.lean").read_text()
    body = re.search(r'trial_proof 1 2 "([^"]+)"',text)[1]
    trials.check(1,2,body)
    # The bound E[1] >= 20 holds at s=2, but is unavailable at s=1.
    must_fail(trials.check,1,1,body)
    # Make the first premise an assumption instead of a proved initial fact.
    assert body.startswith('0')
    must_fail(trials.check,1,2,'A'+body[1:])


def graph():
    gr,ed,price = rows.menu()
    original = rows.read_certificate

    def alter(*args):
        deck,edges = original(*args)
        k = edges[0] & 1023
        f,d,bags = deck[k]
        assert (k,d) == (2,72)
        deck[k] = (f,d-1,bags)
        return deck,edges

    with patch.object(rows,'read_certificate',alter):
        must_fail(rows.replay,2,0,gr,price)
    # Increase a tight fee in the large low table.
    assert price[159][2] == 6
    price[159] = (*price[159][:2],7,price[159][3])
    must_fail(rows.endpoints,ed,price)


def path():
    data = (routes.ROOT/"Extra/H2.lean").read_text()
    body = data.split('def r2_0 : Route :=')[1].split('theorem')[0]
    gaps = routes.extra(2,0)
    routes.check_path(body,gaps,5)
    changed = body.replace('.back','.vert')
    assert body != changed
    must_fail(routes.check_path,changed,gaps,5)
    must_fail(routes.check_path,body,gaps,6)
    must_fail(routes.check_path,body,routes.extra(2,1),5)


def main():
    numerical()
    graph()
    path()
    print("Rejected two invalid trial proofs, reduced graph debt, inflated fee and three invalid path claims")


if __name__ == '__main__':
    main()
