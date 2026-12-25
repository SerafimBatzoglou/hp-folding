# Polynomial-time construction of the repeated graph

[RepeatCost.planned](FccHP/RepeatCostSource.lean) covers the hard branch $1<R<b$. On the raw source input there are total polynomial-time machines for the two sizes and all six endpoint columns of the repeated tripartite graph. On a valid input, applying the specified packet code and word operation to this graph gives **exactly** the binary instance of Source.Algorithm.instanceMap. This identifies the input to the word writer independently of the time needed to generate the field code.

## Test rows and clauses

Start from [the actual amplified threshold systems](THRESHOLD_TIME_PROOF.md). For each edge take four bits from each endpoint in the codec's own order. A bit address is four times its endpoint number plus the within-symbol offset. The predicate is the indexed entry of the encoded two-symbol truth table. [ClauseCost.checks](FccHP/ClauseCostFlatten.lean) keeps repeated variables and both endpoints of loops.

The Boolean table has width eight. For each of its 256 patterns write ten clauses. Start the prefix-match flag at true. At each bit a clause says that, if the old flag is true and the bit matches the pattern, the next flag must be true. A terminal clause forbids a completed match when the row rejects the pattern. [ClauseCost.literal](FccHP/ClauseCostLiteral.lean) computes all three variable addresses and signs, including the repeated positions at the start and finish. [ClauseCost.build](FccHP/ClauseCostBuild.lean) unpacks the actual row index and gives access to both columns for every slot.

## Splitting variables

Number the three positions of clause i by $3i,3i+1,3i+2$. Filter this order for a fixed variable z. [ClauseCost.rank](FccHP/ClauseCostRanks.lean) proves that the number of earlier matching positions is precisely the index into Clause.rows. The list order matters for the permutation, even when several slots have identical signs and variable names. The inverse is the sum of the global position times the indicator for the required variable and rank. [ClauseCost.select_eq](FccHP/ClauseCostSelect.lean) proves that exactly one slot contributes on a valid rank.

Apply the proved [expander rotation](ROTATION_PROOF.md) at the actual length of this list. Recover the destination literal by the inverse scan. [ClauseCost.Plan.wire](FccHP/ClauseCostRoute.lean) identifies the result with the graph library used by Split.routers. The original clauses now use different occurrence variables. Each consistency port adds the two implications with the required orientation and repeated last literal. [ClauseCost.expanded](FccHP/ClauseCostSplit.lean) accounts for all these rows. The fixed degree is independent of input length.

## Matching and graph arrays

For the matching cycle, advance an occurrence's rank by one modulo the length of its variable list. [ClauseCost.after_eq](FccHP/ClauseCostCycle.lean) proves agreement with the list permutation, including singleton cycles. [TripleCost.compile](FccHP/TripleCostScheme.lean) numbers six choices, three special triples and twelve fillers per clause in the three consecutive blocks of Clause.index. There are six elements per clause in each part.

For a scheme with n elements per part and m triples there are $315m+6n$ arcs in each color pair and $324(m+n)$ possible vertex names. Each internal anchor has fixed coordinates. A private endpoint retains the triple ID, while a shared endpoint uses the corresponding element in the appropriate part. The remaining rim arcs are indexed by part, element and one bit. [TorusCost.compile](FccHP/TorusCostGraph.lean) uses the original vertex numbering and reverses both endpoint positions of CA when writing AC.

## Copies and global numbering

For fixed precision there are a fixed number of levels. At level i write $g_i$ for the number of edges of one color pair and $n_i$ for the number of names. Use the exact budget and copy count of [GradeCopies](FccHP/GradeCopies.lean), adding one even at exact divisibility. All weight denominators are fixed constants. Given copy counts $c_i$ and local widths $w_i$, [RepeatCost.atRank](FccHP/RepeatCostNumber.lean) locates the entry with level i, copy j and local index k at
$$\sum_{a<i}c_a w_a+jw_i+k.$$
The proof reads the corresponding element of the nested flattened lists and uses the inverse laws of listNumber. It works for both edge and vertex widths, including empty blocks.

For an endpoint request scan all levels, copies and local edges. Compute the local endpoint in its own graph and convert it with the vertex widths. Multiply by the indicator that the edge rank equals the request. [RepeatCost.scan](FccHP/RepeatCostScan.lean) proves that exactly one entry survives, by the bijectivity of edgeNumber. All ranges are bounded by previously computed unary values and all sums have a polynomial-time machine. The proof needs no test of a candidate packing.

## Validation

Run `python3 -B repeat_cost_check.py` for 432 comparisons of occurrence rank, successor and inverse, 10 graph size pairs, 318 vertex IDs and 273 complete six-endpoint records. Tiny test parameters exercise empty blocks and exact divisibility. The completeness and gap theorems use the large prescribed parameters. Further independent checks are in `test_check.py`, `split_check.py`, `clause_check.py`, `torus_check.py` and `glue_check.py`.
