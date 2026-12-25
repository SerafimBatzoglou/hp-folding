"""Two exact Python checks of the additional line in LOW_MATCH.md."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import availability
import availability_replay

if __name__ == "__main__":
    prices = [(443707, 414674, 207191, 0, 0)]
    filename = "low_match_weights.txt"
    availability.check(prices, filename)
    availability_replay.replay(prices, filename)
