# L269. What the approximation statement requires

[Paper.statement_iff](HP3D/Paper.lean) proves that
[ThreeQuarters](HP3D/Target.lean) is equivalent to the following
statement. This equivalence has no graph hypotheses. The full proof
now yields [HP3D.three_quarters_machine](HP3D/ThreeQuarters.lean).

There is a finite state set with a designated initial state, one
deterministic single-tape machine on it and one polynomial with
natural coefficients. For every finite word of H and P, the machine
starts with the word on the tape and halts within the polynomial
evaluated at its length. Its final tape encodes a chain of distinct
even-sum integer triples, starting at zero when nonempty. Consecutive
sites have squared distance two. A contact is a pair of H positions
at squared distance two with at least one index strictly between
them. For every competing chain under these geometric rules, with
arbitrary first site, three times its number of contacts is at most
four times the output's number.

## Neighbors and pairs

Write \(s(a,b,c)=a^2+b^2+c^2\). If this is at most two, then
each coordinate lies in \(\{-1,0,1\}\), since a coordinate of
absolute value at least two contributes at least four. In that
box a nonzero even-sum triple must have exactly two nonzero
coordinates. Conversely each such choice with either sign has
even sum and squared length two. This gives exactly the twelve
directions, and no shorter nonzero difference of lattice points.
Lean checks both finite implications in the kernel. The lattice
condition for the difference follows by subtracting the sums.

For a chain with positions \(x_i\), form the set of all pairs
\((i,j)\) for which both letters are H, \(i+1<j\) and
\(s(x_j-x_i)=2\). The order chooses one representative of
each contact and excludes the backbone. By the direction result,
this is precisely the filter of the Cartesian square of the H
indices by the gap and adjacency tests. Sum its indicator first
over the second index and then over the first. This is the score
in [FccHP.Model](FccHP/Model.lean). No condition is imposed on
the first or last letters, the optimal score, or any polar gaps.

## Encoding and translation

An input H is true and P is false. Each move uses four bits.
The first two test whether coordinates one and two respectively
vanish. These bits identify the zero coordinate. The last two
test negativity of the two other coordinates in order. Thus we
recover each of the twelve possible differences. There are
\(4\max(n-1,0)\) output bits on a word of length \(n\).
Both Boolean values are nonblank tape symbols. The blank is a
third symbol, so any trailing false bits remain visible.

Subtract the first site from every site. In Lean each index itself
witnesses that the first index exists, so this definition also
handles the empty word. Differences of sites do not change.
Subtraction preserves parity of the coordinate sum and injectivity.
The centered chain thus has the same bits and score. Conversely
two centered walks with the same bits have equal successive
differences, hence equal positions by induction. The empty word has
no positions and the singleton has just the origin. Both of these
chains have empty output and score zero.

## Exact running time under restriction of the control states

The original interface gives a finite set \(S\) of labels containing
the initial label and closed under every transition for every symbol.
Use \(S\) itself as the new state type, with the same initial label.
[Control.one](HP3D/FiniteControl.lean) proves that forgetting the
membership proof after one step gives precisely the old result,
including halting. The fallback in the definition of the new
transition is unreachable by closure of \(S\).

The same statement for a run of \(t\) steps follows by induction.
For the induction step lift the first \(t-1\) steps, then use the
one-step equality to lift the last step. Projection leaves the
entire tape unchanged. A halted old configuration therefore lifts
to a halted new one on exactly the same tape after exactly the same
number of steps. In the converse direction the whole finite state
set supports its own machine.

In [Paper.Statement](HP3D/Paper.lean) the machine and polynomial
are quantified before the word. A machine step moves one place
or writes one symbol. At halt the head is at the start of the
specified output with blanks elsewhere. The length of the input
encoding equals the number of residues. These facts transfer the
polynomial bound unchanged. Given the machine in that statement,
choose the witnessed chain at each word to obtain a function to
folds. The same machine supplies every output of this function.
Conversely, given the timed function in ThreeQuarters, restrict
the control states and center its output as above. In either
direction the pair count turns the promised inequality into the
other formulation for every competing chain.

## Reproduction

From this directory run `lake build HP3D.Paper`. For the complete
audit of a checkpoint use the [proof map](README.md). The audit
prints the position, contact, tape and time definitions and the
axioms of the equivalence. In addition to collecting axioms for
each local declaration, it now traverses the kernel dependency
graph starting from the machine theorem, checks that all eight
plans and their individual links are reached, then extends the
traversal to all local declarations.
