"""S136. Independently score walks on each of the nineteen new requests."""
from audit_lift import audit
from concentration import REACH_TARGETS


if __name__=="__main__":
    audit(REACH_TARGETS,(51,148),136,tuple(REACH_TARGETS),(119,120,121,238))
