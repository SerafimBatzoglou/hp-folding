# Exact cubic folding for bounded minority count

**Theorem** ([exact_fixed](CubicHP/Turns.lean)). For each fixed natural
number K there is one polynomial-time machine outputting a valid fold
of every linear HP word. Its score is optimal whenever at most K of the
H's occupy one of the two index parities. The other parity and the
total length are unrestricted. This includes K zero and empty words.
The machine and the polynomial may depend on K.

This is the exact branch of the 199/500 proof. It uses the geometry of
[SMALL](../SMALL.md). We replace the capped gap search and the explicit
flow construction by an existence argument and a bounded-run search,
adapting the HP3D shell proof. This simplifies formal verification.
The degree of the run search bound depends on K. We make no claim
here about fixed-parameter tractability, practicality or equality of
the selected walk with the Python implementation.

## 1. What the search must cover

By [Minority](CubicHP/Minority.lean) every scored contact has one end
in each parity. If k is the smaller H count there are at most
\(4k+2\) contacts. In any fixed fold mark all minority H's and their
contact partners. These at most \(5k+2\) marks retain the full score.
[Marks](CubicHP/Marks.lean) also proves that restoring the remaining
letters cannot decrease the marked score. We use a marked set from an
optimum only in the proof. The search sees the entire original word.

We will preserve all geometric adjacencies of a specified set of H's,
placing each at its original **time** in a new walk with a bounded
number of straight runs. The new walk may have different coordinates.
Every marked nonconsecutive pair stays nonconsecutive, so its contact
is preserved. It suffices that the run bound depend only on the number
of marks. Details of this last implication and the empty case are in
[Turns](CubicHP/Turns.lean).

## 2. Correct parity in the cubic lattice

Use the sum of coordinates modulo two to color a site. A walk of n
steps from x to y must satisfy
\[
       \mathrm{color}(x)+n \equiv \mathrm{color}(y)\pmod 2 .
\]
[Cartesian](CubicHP/Cartesian.lean) and [Track](CubicHP/Track.lean)
prove this for each trace. Removing any initial and final pieces from
a compatible length leaves a compatible middle length. Two changes
make the shell argument work with the six axial directions.

* [Relocate](CubicHP/Relocate.lean) reserves each tile a slot of
  twice its side length. Write \(L=2r+1\) for the side and z for the
  old center. With slot number j put the new center at
  \((u,u,u)\), \(u=2jL+(\sum_i z_i\bmod2)\). The new center has
  the same color as z because there are three coordinates. Every
  displacement within the tile and every relocated site's color
  survive. Even allowing the one-unit adjustment, the projected
  intervals of distinct boxes are disjoint on every axis.
* [Ladder](CubicHP/Ladder.lean) uses only ordinary unit rungs between
  two parallel disjoint rays. For length \(2a+1\) travel a steps out,
  cross once and return a steps. At the shell, the ends of this part
  are adjacent, hence the remaining prescribed length must be odd.
  [Shell](CubicHP/Shell.lean) proves the parity implication after
  choosing the two finite approaches. [Network](CubicHP/Network.lean)
  proves that the same condition survives adding finite access paths.
  No diagonal step is needed or allowed.

## 3. Simultaneous paths of prescribed lengths

A track of length n visits n+1 sites including its initial site.
A wire is a simple track in its reserved region, with a straight-run
bound. [Track](CubicHP/Track.lean) and [Reach](CubicHP/Reach.lean)
prove that wires can concatenate if their regions meet only at the
shared endpoint. In a finite region of V sites any connecting walk
can be replaced by a simple one of length and run count at most V.
Choose a shortest walk and remove a loop if it repeats a site.

On a cube face use a signed normal and two cyclic tangent axes.
Strict dominance of the normal identifies the face. A path with
fixed first tangent can reach a rim edge along the second tangent,
then the positive corner along the rim. Different radii have disjoint
rims, and a strictly dominant point is on no rim. See
[Face](CubicHP/Face.lean), [Levels](CubicHP/Levels.lean),
[Rim](CubicHP/Rim.lean) and [Outlet](CubicHP/Outlet.lean).

For each pair of outlets, assign its own shell. Reserve the two
outlet regions distinguished by face and first tangent, together with
the assigned rim. Climb to the shell from one outlet. Cross a single
tangent edge using the adjustable ladder, then continue to the rim
and return to the other outlet. The two pieces outside the ladder
each need at most V steps when the shell cube has at most V sites.
Thus every compatible length greater than \(2V\) works, with at most
\(2V+3\) runs. The ladder may extend arbitrarily far, since it remains
strictly dominant in the same outlet region. [Shell](CubicHP/Shell.lean)
checks the joins and pairwise separation.

To obtain distinct first tangents, [Labels](CubicHP/Labels.lean)
orders outlets on a face lexicographically by their two tangent
coordinates. [Ramp](CubicHP/Ramp.lean) shifts them to new lanes,
with the largest key turning first. Each ramp lies inside an enlarged
cube. [Exterior](CubicHP/Exterior.lean) applies the finite access
lemma to add all these ramps and assigns distinct radii for pairs
with disjoint endpoints. [Boxes](CubicHP/Boxes.lean) and
[BoxNetwork](CubicHP/BoxNetwork.lean) extend the network to exits on
the individual relocated boxes. Two normal lines from different
boxes have at least one common fixed axis whose projected intervals
are disjoint. Inside one box, each boundary point has a chosen face
and each extension is identified by its dominant face and tangents.
These bounds depend only on the box sizes and containing cube.

## 4. Applying the network to the original walk

Include both endpoints among the anchors. For at most m anchors take
\(r=3m+1\) and tile space by cubes of side \(2r+1\). Choose a common
offset in the three coordinates. There are at most six excluded
residues per anchor, so some offset places every anchor strictly
inside its tile. Each neighbor of an anchor is in that tile.
[Tiling](CubicHP/Tiling.lean) and [Relocate](CubicHP/Relocate.lean)
move the occupied tiles into the separated slots of Section 2.

Let V be a tile's volume and B the network threshold for this box
array. For each gap of at least \(2V+B+1\) steps, follow the original
chain from both ends to the first tile boundary. Each visit takes at
most V steps by injectivity. A unit step cannot skip the boundary.
Keep both translated pieces and use the network for the middle. Its
length is compatible by color preservation. A one-step gap survives
unchanged. [Escape](CubicHP/Escape.lean), [Regions](CubicHP/Regions.lean)
and [Replace](CubicHP/Replace.lean) prove the length and intersection
conditions. [Sequence](CubicHP/Sequence.lean) joins the intervals at
the specified anchor times.

A non-unit gap below threshold can instead be filled entirely with
anchors. This raises the cardinality bound by at most the current
threshold, while strictly decreasing the number of anchors lacking
an anchored successor. [Anchors](CubicHP/Anchors.lean) takes the
maximum over stopping now and recursively continuing with that larger
bound and one fewer break. This gives a finite bound on the total
run count depending only on the initial anchor count. It does not
require monotonicity of the network threshold. Add one run for a
virtual initial step to obtain [bounded_turns](CubicHP/Turns.lean).

## 5. A polynomial-time bit machine

[Path](CubicHP/Path.lean) stores one displacement per residue, with
the first from a virtual origin. Only actual residue positions must
be distinct. The physical output omits the virtual step. For length
n and fixed positive run budget b, [Enumerate](CubicHP/Enumerate.lean)
decodes \((6(n+1))^b\) integers into runs of lengths from 0 to n in
the six directions. Zero lengths pad shorter descriptions. All
admissible paths with at most b runs occur. [Select](CubicHP/Select.lean)
checks the length and every pair of positions. Invalid codes earn
zero. Valid codes earn one plus the contact count. A straight path
always qualifies, and selecting the last maximum handles zero scores.

The [stack compiler](CubicHP/StackFast.lean) converts a program
with a polynomial step bound to the pinned single-tape model.
[Cost](CubicHP/Cost.lean), [Tabulate](CubicHP/Tabulate.lean) and
[Digits](CubicHP/Digits.lean) give polynomial-time bounded iteration,
arithmetic and selection. [Motion](CubicHP/Motion.lean) emits the
decoded path with any fixed step code. [Coordinates](CubicHP/Coordinates.lean)
computes the three prefix sums as differences of sign counts.
[Feasible](CubicHP/Feasible.lean) and [ScoreTime](CubicHP/ScoreTime.lean)
test collisions and count exactly the nonconsecutive HH contacts.
[Combined](CubicHP/Combined.lean) proves the time bound for this
search, both parity counts, the ratio test and selection of the
better of two timed candidates. All programs use the full word length
for the time bound.

The closing theorem [exact_fixed](CubicHP/Turns.lean) has no
geometric, computational or certificate hypotheses. The all-word
199/500 theorem still requires the large-case programs.
