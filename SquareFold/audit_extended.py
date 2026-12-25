"""S133. Compare extended incidence minima and independently score actual folds."""
from audit_retain import tables
from audit_lift import audit
from concentration import EXTENDED_TARGETS


if __name__=="__main__":
    tables(35)
    audit(EXTENDED_TARGETS,(21,61),133,tuple(EXTENDED_TARGETS),(93,94,95,125))
