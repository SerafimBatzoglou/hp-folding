# Unbounded lengths with two runs of each color

**Theorem.** The polynomial algorithm [solve.best](solve.py) achieves
three eighths of the optimum for every square HP word having at most
two circular runs of each index parity among its H's. No spacing
or end restriction is needed. More generally, with \(m\) the smaller
H count, put
\[
                  g=\left\lceil(6m+6)/8\right\rceil .
\]
A single run of size at least \(g-1\) suffices, regardless of the
other runs.

Use [UNIVERSAL.md](UNIVERSAL.md) for \(m\le16\), and assume \(m\ge17\).
The degree bound on the original free-ended word is \(2m+2\).
Use two or three P's across the seam to make an even circle. Every
rung list below is available to [the interval search](CHAIN.md).

## A large run

Select \(g-1\) H's of the large run in forward order. The opposite
arc contains at least \(m\) H's of the other color. Omit any of those
immediately adjacent to the two selected extremes across the ends of
the arc, at most two in total. At least \(g-1\) remain since
\(g\le3m/4+3/2\) and \(m\ge17\). Take that many in reverse order.
The two caps have odd length at least three. All internal advances
are positive even numbers, so we can use Z on the first step and
ordinary even links thereafter. This earns \(g-1\) rungs plus one.

The same argument applies when a contiguous arc contains \(g-1\)
or more of one color and its complement at least \(g+1\) of the
other color. The two selected lists may skip arbitrary letters.

## Two runs of each color

One run per color is covered above. Otherwise suppose every run
has size at most \(g-2\). Reduce the majority total to \(m\)
without emptying either run, solely for choosing the rungs. Write
\(x,m-x\) and \(y,m-y\) for the two pairs of run sizes, with the
larger first. All four sizes are at least \(m-g+2\ge5\).
Each x run is adjacent to both y runs, so take a reflection pairing
the two larger runs in one block and the two smaller in the other.
The sum of the two shorter lengths is \(S=m-|x-y|\).

If \(x\ne y\), both blocks have a surplus on one side. Take the
shorter length in each, keeping the sites closest to the internal
switch. The unused site at each cap ensures its odd length is at
least three. If \(x=y\), discard the outermost rung at each cap
instead. Again both caps are safe, and at least two rungs remain
in each block.

If either odd advance at the internal switch is at least three,
use the one-row B switch from clear for a bonus of at least one.
The preceding even links preserve the clear rays, and subsequent
even links need no promise. If both advances are one, use the
straight switch restoring clear rays and take Z in the second
block. Thus for \(x=y\) the score is at least \(m-1\ge g\).
For \(x\ne y\) it is at least
\[
      S+1\ge m-(g-2)+\lceil m/2\rceil+1\ge g
\]
because \(2g\le3m/2+3\). This proves the result using the actual
end constraints.

[check_two_pairs.py](check_two_pairs.py) reconstructs the argument
separately on 2,392 physical words and checks the interval optimizer
on 41 of them.
