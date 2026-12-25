# Three eighths whenever the parity runs have size at most nine

**Theorem.** Suppose a finite square HP word has no HH. Color its
H's by index parity and read them circularly. If every maximal run
of one color has size at most nine, [solve.py](solve.py) produces
in polynomial time a fold of score at least \(3\,\mathrm{OPT}/8\).
There is no further restriction on HPH gaps, P stretches or ends.

Use [CHAIN.md](CHAIN.md) for the construction and for minority count
\(m\le18\). For \(m\ge19\) let \(r\) be the number of runs of each
color and let \(e\) be zero if both color counts are equal, one
otherwise. In the latter case reduce the majority count in the
matching list to \(m+1\) without emptying any run. This is possible
since \(r\le m\). Nothing is removed from the actual chain.
The endpoint degree bound for the **original** input is \(2m+1+e\).
It suffices to achieve
\[
                      g=\left\lceil(6m+3+3e)/8\right\rceil.
\]

## Payment on reflected runs

Write the lengths as \(x_0,y_0,\ldots,x_{r-1},y_{r-1}\), with
\(x_i\) on the minority side. For \(s=0,\ldots,r-1\) cut before run
\(s\) in this list of \(2r\) runs. Pair run \(s+k\) with
\(s-1-k\) modulo \(2r\), for \(0\le k<r\). Read from the cut in
both directions and use the smaller of the two lengths as the
number of rungs in block \(k\). The colors match oppositely and
change at every block boundary. Let \(S_s\) be the sum of these
smaller lengths.

**Lemma.** We can earn
\[
                  S_s+2\lfloor r/2\rfloor + I_s
\]
where \(I_s=1\) if \(r\) is odd and some even-indexed block
has at least two rungs, and zero otherwise.

Pair successive blocks, leaving a singleton at the end for odd
\(r\), or at the indicated even index if \(I_s=1\). In each pair
of blocks use the one-row switch B between them. Use ordinary P
between successive units in this partition. All switches advance
at least three along both arms because there is no HH. Each B
therefore earns two. Ordinary even links within a block preserve
clear rays if given, and operate even when the rays are blocked.
The start cap or P supplies both clear rays at the start of each
unit. In particular the first block in a pair preserves those
rays up to B. The unpaired block can take one Z bonus on its first
internal transition if it has at least two rungs. This proves the
lemma with the actual ray constraints.

## Averaging

Each ordered opposite pair of runs occurs once, since \(x_i,y_j\)
are paired just when \(s=i+j+1\bmod r\). Put
\(Z=\sum_{i,j}\min(x_i,y_j)=\sum_s S_s\).
For \(1\le x,y\le9\),
\[
             \min(x,y)\ge 1+(x-1)(y-1)/8.
\]
Thus the mean payment is at least
\[
 2r-1+\frac{(m-r)^2}{8r}
  = \frac{3m}4+\frac r8-1+\frac{(m-4r)^2}{8r}.
\]
For \(r\ge14\) this is at least \(3m/4+3/4\), which suffices
including both ends.

## Finite boundary calculation

[check_nine.py](check_nine.py) handles \(r\le13\),
\(19\le m\le9r\), \(e\in\{0,1\}\) and \(m+e\le9r\).
The mean suffices whenever
\[
       Z+\sum_s I_s + 2r\lfloor r/2\rfloor > r(g-1).
\]
Indeed at least one integer score is then at least \(g\). First
try \(Z\ge r^2+\lceil(m-r)(m+e-r)/8\rceil\) and ignore the
indicators. Only odd \(r\) remain.

For an odd \(r\), a pair \(x_i,y_j\) occurs at block index
\(k=i-j-1\bmod r\) if the x run is on the left and at
\(r-1-k\) if it is on the right. This follows by subtracting the
two run indices \(2i,2j+1\) in the pairing formula. Both choices
have the same parity. Thus, if sets \(A,B\) of x and y indices
have lengths at least two at every listed index, the number of
favorable reflections is at least
\[
 \left|\{ i+j\bmod r:\ i\in A,\ j\in B,\
             ((i-j-1)\bmod r)\ \text{even} \}\right|.
\]
The omitted shift by one has no effect on cardinality. Minimize
this expression over subsets of the guaranteed sizes
\(\lceil(m-r)/8\rceil,\lceil(m+e-r)/8\rceil\). If necessary,
enumerate both nonincreasing partitions with entries from 1
through 9. Use their exact \(Z\) and exact numbers of entries
of size at least two for this same test.

For the remaining partitions enumerate all distinct permutations
of each, restricting the first one to a largest rotation, since
simultaneous rotation of both lists preserves the cuts. Try every
cut directly using the lemma. All 13,330 ordered cases succeed.

| \(r\) | \(m\) | \(e\) | ordered checks |
|---:|---:|---:|---:|
|5|20|0|80|
|5|21|0|8,000|
|7|29|0|4,725|
|7|30|1|525|

The enumeration is over the parity order alone. Every permitted
physical gap length is covered by the geometric lemma.
