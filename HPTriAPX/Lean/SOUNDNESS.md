# From the layout of the word to one assignment

## What the theorem assumes

[Plan.sound](TriAPX/Soundness.lean) applies to every fold of a binary word supplied with a layout. All hypotheses about that layout are independent of the fold. Constructing such a word from each input is a separate obligation.

* [Plan](TriAPX/Plan.lean) specifies the common roof, walls, floor, numerical sizes and location inequalities for a word with isolated H letters, odd blocks and a sufficient polar tail. A wall timing condition is quantified over the bounding segments of the guard banks. It does not require choosing recovered indices in advance.
* [Stripe](TriAPX/Stripe.lean) lists the local test units in increasing word order, the two turn markers, the spacing parameters and an upper bound on the nominal travel time. At a prescribed test the schedule inequality must hold for all choices of H indices in the two turn copies. The entry is the lower terminal if the left-to-right reading follows increasing word order and the upper terminal otherwise.
* [Station](TriAPX/Station.lean) specifies a test and the three earlier columns used there. The middle one is the gate. The flanking ones provide passages, each at least $40M$ from the gate. Each column specifies a disk, a supply anchor on the right and the approach length bound. Earlier in the reading means that the whole disk lies strictly above the larger turn index in word order.
* [ClausePlan](TriAPX/ClausePlan.lean) specifies the three literal stations, two groups of 23 advancing stations and a short row for each advancing station. Each literal uses the disk and coordinate listed for its variable. Each advancing station uses the same central column as its short check. The distances between the successive stations and their nominal schedules are word data.
* Each level has a list of its local units in actual backbone order satisfying the label conditions, at most $242n$ entries for $n$ clauses, and incidence lists with bounds $d$ per disk and $2d$ per wall anchor. The lists must cover the turn markers and test units on all rows used by a clause, and the three supplied columns at every station of those rows. No conditions on the spatial realization of a clause occur in these lists.

## Proof

Let $D=4\#H-2S-\#\mathrm{starts}$ be the doubled deficit. Use the decoder of [Decode](TriAPX/Decode.lean) on the entire word, rounding the readouts of the variable disks once. A failure to recover the frame returns all false. Fix a level. If $D\ge 2n$, the claimed inequality follows by counting all $n$ clauses as failed.

Otherwise the total clause count is at least $n$, so the common frame and floor are protected. The links selected in the third frame lie in the segments in the wall timing inequalities. Substituting their indices gives the actual wall placement hypotheses. [Floor.protect](TriAPX/Floor.lean) bounds the heights on every disk in the insert zone. The frame returned by this proof agrees with the one used in the assignment, since both are outputs of the same recovery function.

Fix a clause outside the union of all lists incident to a damaged unit or bad anchor. Every required marker survives and every required disk decodes. On each required row, the two chosen edges give a chord with endpoints in the specified turn copies. Inserting the row's test list in that chord yields all the shortcuts. The [clock estimates](ROWS.md) realize the nominal schedules on the actual shortening. The orientation case split for the entry index is the same in both clocks.

For each station apply the column lemma to the supply anchor, the decoded disk and its height bound. Apply the passage lemma to both auxiliaries. The shortened path and its test disk give a trial. Its recorded gate center and column equal the unique pair obtained by decoding the central column. The trial thus realizes the literal in the common variable data, or agrees exactly with the short-row trial for an advancing column. The latter equality follows by injectivity of the option constructor on the two successful reads. It requires no geometric uniqueness of a best-fitting hexagon.

[Run.bridge](TriAPX/CommonGate.lean) now gives both groups of advances. The adjacent-station inequalities imply the required order even if the path revisits a column. The [clause implication](DELAY.md) shows that the fixed clause is true in the common assignment. Only the affected clauses can fail. Applying [the damage estimate](LEVELS.md) with period $p$ bounds the number $u$ of failures by
$$
             pu \le (41Dp + 968n)d.
$$
This is (A) with coefficients 82 and 968 when $D=2(U-S)$. [Plan.simultaneous](TriAPX/Soundness.lean) applies the result to all levels with one assignment. There is no choice of a different decoder for different levels.

The proof uses existence of the trials only to bound the number of false clauses. The algorithm returning the assignment does not search for trials, short rows or optimal schedules. The polynomial running time of the decoder remains to be formalized.

## Deriving incidence from physical roles

[Roster.sound](TriAPX/Allocation.lean) removes the incidence and density hypotheses. Supply instead the assignment of physical disk slots to roles, the row numbering and the names of the relevant wall anchors. Each row must reference its own turn pair and private tests. Each station must use its three designated columns, including the two auxiliaries. These checks are stated as equalities of indices and local units.

For a formula $F$ with $n$ clauses let $V$ be the set of variable indices actually occurring on this level. Taking the union of the triples gives $|V|\le 3n$ even when the global variable set is larger. Each used variable and each of $46n$ advancing positions needs three columns. Besides these $3(|V|+46n)$ large units there are $49n+46n$ test units. A bijection from the backbone list to these [roles](TriAPX/Roles.lean) proves its length is at most $242n$.

For a variable column or one of its auxiliaries use the set of clauses containing that variable. For a private column, its auxiliaries and every small test use the singleton containing the owning clause. A supply marker has the list of its column. Each such list has at most $d$ elements under the occurrence bound.

If a turn has number $t$, form its list from rows numbered $t$ and rows whose number plus one is $t$. Each part has at most one row by injectivity, so their clause indices give at most two elements. This includes turn zero and works for levels occupying only a subset of the rows. [RowOrder](TriAPX/RowOrder.lean) gives an explicit numbering with an arbitrary base offset and verifies that a turn joining consecutive groups has both owners. No turn is charged to the clauses at all columns its rows pass.

[Allocation](TriAPX/Allocation.lean) proves coverage by these lists for the main row, the two groups of short rows and all their columns. The resulting incidence is a function of the physical numbering and the formula. Existence of the required numbered slots, with corresponding binary word indices, still needs to follow from the construction.
