"""S140. Inspect all 49 new solver requests and the rounding reductions."""
from audit_lift import audit
from concentration import EXCEPT_TARGETS


if __name__=="__main__":
    assert len(EXCEPT_TARGETS)==49
    assert 200*20<69*58<=200*21
    assert (9*61-1)//26==21
    audit(EXCEPT_TARGETS,(69,200),140,tuple(EXCEPT_TARGETS),(116,117,118,145))
