# An elementary deterministic construction for the Sync hypothesis

**Mathematical construction and polynomial-time label program verified in Lean.** Code.label_sync and Code.label_accuracy prove the synchronization and deletion guarantees at every length. Code.spaces verifies bounds on the search spaces. Program.labelTime proves the machine-time claim for arbitrary unary length and index inputs. This provides a replacement for the synchronization-string input in Sections 2, 5 and 10. It proves exactly the local equal-subsequence bound used here. The large absolute constants affect the approximation constants and the degree of the polynomial. This derivation makes no claim of a new result on synchronization strings.

Fix $q=2^{256}$. A word is good if two adjacent nonempty intervals with combined length $t$ have no common subsequence of length $\lceil t/16\rceil$. The desired word will be over an alphabet of size $q^3$. The three coordinates have different functions.

## Short good words exist

Let $G_m$ count good words of length $m$ over the alphabet of size $q$. Then $G_0=1$ and $G_m\ge(q/2)G_{m-1}$ for every $m\ge1$.

An increasing partial matching on an interval of $t$ indices is uniquely determined by its two position masks. Each first index is paired with the second index of the same rank in its mask. Code.Chain.rebuild proves this fact, allowing a common enumeration for both types of searches. There are at most $2^{2t}$ diagrams. Code.pass_iff proves equivalence of the finite test to the definition Sync.

Each bad split admits a matching of $k$ pairs with $16k\ge t$, all first positions before all second positions. Once the entries outside the second positions are chosen, those second entries are forced. Thus, for a fixed diagram, at most $q^{t-k}\le 2^{240t}$ length-$t$ words are possible. Counting both masks gives at most $B^t$ choices where $B=2^{242}$. This bound counts all split locations at once. Code.compress_all proves the corresponding estimate with any prescribed set of allowable prefixes.

Extend each good word of length $m$ by one letter. If the result fails, a bad interval must end at the new letter. The prefix before that interval is good. Define
$$
 H_m=\sum_{a=0}^{m-1} G_a B^{m-a}.
$$
The preceding count gives $qG_m\le G_{m+1}+H_{m+1}$. We claim $H_m\le G_m$ for every $m$. Initially $H_0=0$. If the claim holds at $m$, then
$$
 H_{m+1}=(H_m+G_m)B\le2BG_m\le (q/2)G_m
 \quad\Longrightarrow\quad G_{m+1}\ge(q/2)G_m\ge H_{m+1}.
$$
This is Code.grow. In particular there is always a good word. Code.short_spec proves that searching the lexicographically ordered list for the first passing word succeeds. The search is exponential in the length of this word. The construction below needs it only for a logarithmic length.

## Long intervals by distinct blocks

For $n>0$, take the binary length $h=\lfloor\log_2 n\rfloor+1$, so $n<2^h\le2n$. Build $n$ length-$h$ words such that any two different chosen words have longest common subsequence strictly below $h/64$. For a fixed chosen word there are at most $2^{2h}q^{h-\lceil h/64\rceil}\le q^h2^{-2h}$ conflicting words. Choose one position mask in each word, copy the forced letters and fill the rest. At every step fewer than $n\le2^h$ words have been chosen, so the conflicting sets cannot cover all $q^h$ candidates. Greedily take the lexicographically first available word. In particular no word is repeated.

Concatenate the chosen words and restrict to the first $n$ positions to obtain coordinate one. Consider an increasing equal-symbol matching across adjacent intervals of total length $t\ge32h$. Put all matches with the same pair of block indices into one group. The index pairs are nondecreasing in both coordinates, changing at least one coordinate at each new group. Thus the sum of the two block indices uniquely determines each group. For adjacent intervals $[a,b),[b,c)$ this sum ranges from $\lfloor a/h\rfloor+\lfloor b/h\rfloor$ to at most $\lfloor b/h\rfloor+\lfloor c/h\rfloor$. The number of groups is at most $t/h+2$ for $t=c-a$. At most one block meets both intervals. Code.cell_count proves the sharper count, and the weaker bound $t/h+3$ also suffices.

Only the single block straddling the split could pair to itself. Charge it at most $h$ matches, and charge each remaining group at most $h/64$ by the choice of the words. The total is bounded by
$$
 h+(t/h+3)h/64=(t+67h)/64<t/16
$$
because $67h<3t$. This includes incomplete end blocks.

## Short intervals by two shifted tilings

Take the lexicographically first good word $v$ of length $64h$. For $0\le i<n$, use
$$
 v[i\bmod(64h)]\quad\text{and}\quad v[(i+32h)\bmod(64h)]
$$
as coordinates two and three. The boundaries between copies on these two tracks alternate at distance $32h$. An interval of length at most $32h$ cannot contain two boundaries strictly inside. It therefore lies in a single copy on one track, so the good-word property gives the strict $t/16$ bound. A common subsequence of the triples is common in each coordinate. The long- and short-interval arguments together prove Sync.

## Time and use

Represent the word by the first $n$ outputs of a function, giving the empty word at $n=0$. Interpret the three coordinates as three base-$q$ digits, add one and then any desired nonnegative offset. Code.number_inj and Code.label_range prove injectivity and the positive palette bound. Code.label_sync verifies the exact adjacent-interval hypothesis, and Code.label_accuracy applies the [deletion theorem](ORDER.md) to these positive labels.

For $n>0$, $2^h\le 2n$. The search spaces $q^h$ and $q^{64h}$ are at most $(2n)^{256}$ and $(2n)^{16384}$. Testing a word needs only enumeration of intervals and masks of length at most $64h$ and comparisons on the corresponding subsequences. Code.spaces bounds the diagram count of each such test by $(2n)^{128}$. At most $n$ greedy rounds each compare candidates to at most $n$ previous blocks. These too take polynomial time in $n$. The procedure is deterministic and writes the answer explicitly. Its degree makes it impractical, which is immaterial to the PTAS-reduction. The palettes in Section 9 allow any fixed constant alphabet. The much more efficient cited construction in the manuscript remains unchanged.

## Verification of the label machine

[LexTile](TriAPX/LexTile.lean) numbers the words by ordinary base-$q$
numerals with the first letter most significant. Prepending $a$ to a word
of length $t$ adds $a q^t$ to its index. Thus the list used by Code.first
has strictly increasing indices. Among passing words its answer is
characterized by having no larger an index than any other passing word.
[FirstTime](TriAPX/FirstTime.lean) tests this characterization with two
bounded searches. Existence of a passing word is required and proved in
each application. This identifies the answer even if many candidates pass.

[WidthTime](TriAPX/WidthTime.lean) computes $h$ by taking the ceiling
binary logarithm of $n+1$ for positive $n$, and of two for zero. The
machine can compute $2^h$ and therefore all needed search sizes by fixed
powers. For instance, $q^{64h}=((2^h)^{64})^{256}$. The digit at position
$i$ of a length-$t$ candidate is the quotient by $q^{t-i-1}$ reduced
modulo $q$ when $i<t$, and zero otherwise. The same rule with radix two
reads the masks.

[MaskPairs](TriAPX/MaskPairs.lean) proves that all pairs of full masks
enumerate exactly the increasing diagrams on the full interval, allowing
repetitions. Match positions of equal rank. Excess bits after one side is
exhausted have no partner. [MaskTime](TriAPX/MaskTime.lean) counts earlier
selected positions to get rank, and sums membership bits over the square
of the index set to get matching size. [DiagramTime](TriAPX/DiagramTime.lean)
tests agreement of both words on every pair. [PassTime](TriAPX/PassTime.lean)
checks each split by requiring every matched pair to lie on its specified
sides. The equivalence with Sync proves that restricting the *pairs*
of a full diagram recognizes the same violations as enumerating on the
subinterval. The other test uses all pairs without a split.

[TileTable](TriAPX/TileTable.lean) represents a greedy prefix by the unary
indices of its chosen words with record boundaries. Each step appends one
index and preserves every earlier one. For $t\le n$ records of words of
length $h$, the table tape uses at most $2n+1+n(2q^h+1)$ bits. This
bounds all intermediate states in [BookTime](TriAPX/BookTime.lean).
The bounded fold therefore has a polynomial time witness. The label
program combines its digit with the two shifted short-word digits and
the requested offset. It covers zero length and queries beyond the end,
where the mathematical book defaults to the all-zero tile.
