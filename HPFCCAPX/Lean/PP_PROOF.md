# The first PP offset theorem

This begins [SYNC, Section 1](../SYNC.md). [Fold.pp_length](FccHP/PP.lean) combines the common clock and gate data for all centers outside the same two exceptional sets as in [the global comparison](LENGTH_PROOF.md). [Fold.Ready.join](FccHP/PP.lean) applies to a PP bond of the word whose two P tips belong to pieces at surviving centers. Neither the placement of those centers nor their association to slabs is specified by the input.

## Recovering a peak at each actual P tip

A gate at a word index $i$ consists of a panel, an interior peak row, an axial index with one spare position on each side and an equality between the site of $i$ and the outer white site of that pair. The panel origin is outside the explicit exclusion zone. At a peak the only black neighbor of the white site is its paired base. The same holds one axial position to either side. The gate is a witness of geometry in the returned fold.

If a piece has its H end bonded to a surviving center, the common clock applies in the center's own patch. Piece uniqueness identifies this piece with the recovered traversal. Its P tip is on the peak of the corresponding neighboring marker. The distance in backbone steps from the center to the P tip is the piece length, at most $M$. Projecting the displacement onto the axis and the two forward directions bounds the row and axial coordinate, giving the spare positions when $2M+4\le N$. [Gate](FccHP/Gate.lean) and [Present](FccHP/Present.lean) check these claims, including the possibility that both arms traverse the same face.

## Only two possible relative normals

Write $x$ for the first P site, $d$ for the panel's outward normal and $x-d$ for the sole black neighbor. The base is a bend. Front alignment in the clean patch gives one normal line for all nearby boundaries, including those reached only at a white point. The pairing at $x$ forces this line to be the line of $d$. The other P tip $y$ is one step away and likewise has one black neighbor, so its outward normal is either $d$ or $-d$. [Joins](FccHP/Joins.lean) derives this from the first gate's exclusion condition. It needs no prior identification of two aligned stacks.

## The seven possibilities

Put $r=y-x$ and let $v$ be the axial direction of the first gate. The FCC direction table splits $r$ into $\pm d,\pm v$ and the directions for which $r+d$ or $r-d$ is a lattice step.

* With equal normals, $r=\pm d$ would make a white endpoint black. If $r+d$ is a step then $x-d$ is a black neighbor of $y$ distinct from $y-d$. The case $r-d$ follows by reversing the roles. Only the two axial steps remain.
* With opposite normals, $r=-d$ is impossible, and $r=\pm v$ would place the second tip at a site whose sole black neighbor already forces normal $d$. If $r+d$ is a step then $x-d$ is a black neighbor of $y$ and must equal $y+d$, forcing the impossible step $-2d$. This leaves $r=d$ or one of the four common neighbors of $0$ and $d$.

[Ports](FccHP/Ports.lean) proves this classification. The four common neighbors are $p,p-v,q,q-v$ in the first frame. For opposite normals the black-base displacement is $D=r+2d$. Taking the row, normal and axial projections in [Offsets](FccHP/Offsets.lean) gives
\[
 \left(\frac{D\cdot p-D\cdot q}{2}, D\cdot d,D\cdot v\right)
          \in \{(0,6,0)\}\cup\{(\pm1,5,\pm1)\}.
\]
The result is a necessary condition. It does not establish that a particular offset extends to a whole valid fold, or that consecutive contacts have the same offset.

## Independent local check

Run `python3 -B pp_colors.py` from the Lean directory. The checker generates FCC directions by squared length. For each of 48 oriented frames, each of 12 steps and either candidate normal, it imposes just the four white sites and their unique black neighbors, and tests for contradictory color assignments. Of 1,152 cases, 336 survive, precisely the seven per frame. Dropping the axial neighbors' conditions admits 96 more cases, the two erroneous opposite-facing axial options in each frame. The earlier `python3 -B ../sync.py` also checks the five offsets by enumerating physical shifts with a separation hypothesis. Neither program is a dependency of Lean.

The [order proof](ORDER_PROOF.md) establishes persistence, separation and the correspondence for consecutive crossings. Label constraints, turns and their matching are subsequent steps.
