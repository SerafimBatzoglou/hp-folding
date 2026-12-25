"""S137. Independently score walks on each of the thirty-three new requests."""
from audit_lift import audit
from concentration import BUDGET_TARGETS


if __name__=="__main__":
    audit(BUDGET_TARGETS,(10,29),137,tuple(BUDGET_TARGETS),(148,149,150,177))
