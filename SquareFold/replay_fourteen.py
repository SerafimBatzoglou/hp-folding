"""S142. Edge-first comparison with the 14-unit table."""
from replay_lift import compare
from replay_retain_counts import load_edges


if __name__=="__main__":
    compare([(28,30,21)],limit=20,coarse=load_edges(20),retighten=True)
