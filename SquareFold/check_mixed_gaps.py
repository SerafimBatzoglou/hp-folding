"""S139. Check inventories for 31 contacts at all three capacities."""
from check_lift import compare
from check_retain_counts import tables


if __name__=="__main__":
    compare({87:31,88:31,89:31},limit=32,coarse=tables(32),retighten=True)
