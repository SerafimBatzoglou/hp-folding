# From signed visits to a binary word

This is the first compiler step for [SEVEN §1](../SEVEN.md) and [FINITE](../FINITE.md). It accepts lists of signed visits and writes a single list of H and P. It proves seed and size bounds for any legal lists of the specified sizes. Construction of the lists from the edge data and recovery of the [schedule fields](FccHP/BitSchedule.lean) are separate steps.

## The common word

[Alphabet.visit](FccHP/Visit.lean) uses the signed label $a$ of the **outgoing** arm. Its text is
\[
       (PH)^{\ell}\ H\ (HP)^r,\qquad
       \ell=L.\mathrm{half}(a.\mathrm{flip}),\quad r=L.\mathrm{half}(a).
\]
For a plus visit of type $i$ these are the widths $w_{i-1},w_i$ on the cyclic alphabet. Flipping the tag reverses the literal text. [Alphabet.strand](FccHP/WriteStrand.lean) concatenates visits in word order. [Alphabet.assemble](FccHP/Assemble.lean) joins consecutive strands with $d$ copies of P, with none added at the extreme ends. [Seven.write](FccHP/WordBounds.lean) takes $d=10^5(g+NM+100)-1$ for $g$ edges per class and $N=qP$ chronological labels over the packets.

Every position below is an index of the one assembled binary word. [Prints](FccHP/Prints.lean) verifies the letters of a substring at a specified offset. A guarded substring has P immediately outside at either end where that neighbor exists. All nonempty strand and spacer strings start and end in P, so these guards pass to each component of a concatenation, including in the presence of empty components. [Enclosed.find_visit](FccHP/WriteStrand.lean) locates any letter in a strand by splitting its list of visits into a prefix, the selected visit and a suffix. The offset of this visit is the strand offset plus the *encoded length* of the prefix.

## Reading the visits

Take one guarded visit starting at offset $o$. Write $i=o+2\ell$ for the middle letter. The two maximal alternating intervals have endpoints
\[
          (o,i-1),\qquad (i+2r,i+1)
\]
in P-to-H order. The two outside ends are P, each preceded or followed outward by P or the end of the chain. The inside ends are H with an H immediately toward the middle. [Stripe](FccHP/AlternatingBlock.lean) proves the alternating chain from either direction by parity. Its two tips each have exactly one alternating neighbor. [ReadArms](FccHP/ReadArms.lean) constructs the actual maximal pieces used in the geometry.

The H at $i$ has no alternating neighbor and has exactly the two indicated H tips as backbone neighbors. [VisitAt.legs](FccHP/VisitLegs.lean) reads both signed labels with the required lengths, and [VisitAt.classify](FccHP/VisitJoins.lean) excludes every additional choice of piece or tag. For two nonoverlapping visits in this order, [VisitAt.edge_iff](FccHP/VisitJoins.lean) proves that a word join between their middles is possible exactly when the first visit ends immediately before the second begins, and uses precisely the outgoing and incoming arms. In particular one or more spacer letters prevent the join.

## The stronger seed estimate

The geometric argument tests letters using explicit filters. Here every letter passes the tests defining pieceSeeds.

* The displayed middle has an alternating prefix of length at least 512 immediately to its right, and its two H neighbors have the long alternating prefixes required by Regular. It is unmarked.
* Every other visit letter lies on one of the two complete alternating pieces and is marked. A tip must be an endpoint of that piece. Both endpoints have sufficiently long prefixes into the piece, and each H tip is attached to this middle.
* Every spacer P is unmarked because both neighbors, where present, are P. No H condition is triggered there.

These are [VisitAt.inspect](FccHP/VisitChecks.lean) and [spacer_cost](FccHP/WordCost.lean). In particular the displayed H is the only center in the entire visit.

A strand list is legal when at every neighboring pair the two incident signed tags are a permitted normal join or a permitted reversal. For an interior visit, both actual arms have such a partner by [VisitAt.programmed](FccHP/VisitJoins.lean). Any remaining failure of Programmed must be a center incident to a first or last P tip of the strand. Each such tip can belong to at most one piece, whose H end attaches to at most one center. [StrandCost](FccHP/StrandCost.lean) therefore charges at most two program seeds per strand, also for singleton or empty strands. The bound adds across concatenation by a union of the exceptional index sets. The endpoint cases are handled even though the geometric proof originally allowed removing whole end visits.

## Quantitative conclusion

A visit has exactly $2\ell+1+2r$ letters and $\ell+1+r$ H letters. These are bounded by $2M+1$ and $M+1$ respectively. The total length is the sum of the encoded strand lengths plus the number of gaps times $d$. Long spacers do not add H letters.

[Seven.statistics](FccHP/WordBounds.lean) takes $10g$ legal strands with at most $m=\lfloor 3N/2\rfloor$ visits apiece. It proves
\[
 |W|\le 10g\big(m(2M+1)+d\big),\qquad
 h(W)\le 10g\,m(M+1),\qquad
 |\mathrm{pieceSeeds}|=0,\qquad |\mathrm{programSeeds}|\le20g.
\]
The legality and strand counts here are explicit inputs to the lemma. There is no assumption on a fold.

Run `python3 -B word_checks.py` to reconstruct the alternating components, their endpoints and the potential PP joins from the letters independently. This includes 37,050 small assemblies with varied gaps and 432 actual-width signed visits of the one-bit alphabet.
