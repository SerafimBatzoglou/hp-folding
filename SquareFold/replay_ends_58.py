"""S141. Exclude a score of 20 at m=28,29 without any cycle test."""
from replay_lift import compare
from replay_retain_counts import load_edges


if __name__=="__main__":
    compare([(29,30,21),(29,29,21),(28,31,21)],limit=20,coarse=load_edges(20),retighten=True)
