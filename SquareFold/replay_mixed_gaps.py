"""S139. Replay all three capacities with the two-singleton gap argument."""
from replay_lift import compare
from replay_retain_counts import load_edges


if __name__=="__main__":
    compare([(44,44,31),(43,44,31),(43,43,31)],limit=32,
            coarse=load_edges(32),retighten=True)
