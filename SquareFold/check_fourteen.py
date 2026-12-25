"""S142. The selected counts 28 and 30, without a cycle argument."""
from check_lift import compare
from check_retain_counts import tables


if __name__=="__main__":
    compare({58:21},limit=20,coarse=tables(20),retighten=True,selected={58:30})
