"""S139. Inspect walks and directly check the small-optimum reduction."""
from audit_lift import audit
from concentration import MIXED_GAP_TARGETS


if __name__=="__main__":
    assert MIXED_GAP_TARGETS=={87:31,88:31,89:31}
    assert [v for v in range(116) if 200*((10*v+28)//29)<69*v]==[29,58,87]
    assert 200*20>=69*29 and 200*31>=69*89
    assert (9*90-1)//26>=31
    audit(MIXED_GAP_TARGETS,(69,200),139,tuple(MIXED_GAP_TARGETS),tuple(MIXED_GAP_TARGETS))
