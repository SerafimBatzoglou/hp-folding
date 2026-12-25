# Local codes and the packing bound

[Tripartite.coded_packing](FccHP/CodedPacking.lean) proves the geometric and counting part of [the recursive coding argument](../../HPAPX/LOCAL_CODES.md) for arbitrary depth. It instantiates the [packing decoder](PACKING_DECODER.md) on the single word generated using those codes. The expansion of the specified generators, the bounds on root-name multiplicity and the assignment of distinct root names remain explicit premises. The [finite-field proof](EXPANSION_PROOF.md) supplies the expansion and naming premises in Tripartite.graph_packing.

## One expansion

Let $X$ be the retained parents. Every parent has a symbol and a label, where the label is its original vertex and address so far. Equal symbols within distance $4S$ imply equal labels. Each label occurs at most $D$ times. The geometric reference has an extra distinguishing bit so that no two parents have both the same site and the same bit.

Use $q$ ports per parent. For any set of $a\le K$ distinct parent symbols, suppose its $aq$ symbol-port pairs have at least $(1-1/n)aq$ distinct outputs. This is [Expands](FccHP/ExpandLoss.lean), written after clearing denominators. A fiber of size $l\ge 2$ contains $l\le 2(l-1)$ repeated inputs. Summing gives at most $2aq/n$ repeated pairs. A repeated pair refers to an input with at least one different input giving the same output.

[Clashes](FccHP/WindowLoss.lean) marks every child with a different symbol-port pair giving the same child symbol at a parent within distance $S$. Both parents must belong to the original set $X$. All decisions use this same set. Two occurrences of the same pair do not collide with one another.

## Counting by translated boxes

Use integer boxes of radius $2S$ about integer centers, with the maximum norm throughout. A box contains at most $2(4S+1)^3\le K$ parents. Its diameter is at most $4S$, so any one parent symbol occurs at most $D$ times. The preceding count on distinct symbols therefore bounds the number of repeated children in this box by $2Dq/n$ times the number of parents in the box.

For every center count only the marked children with parent in the smaller box of radius $S$. The parent witnessing their collision also lies in the larger box by the triangle inequality. Thus they are among those repeated children. Sum over the finite union of radius-$S$ boxes about all parents of marked children. Each mark occurs exactly $(2S+1)^3$ times. Each parent is counted at most $(4S+1)^3$ times in the larger boxes. Their ratio is at most eight. [WindowCharge](FccHP/WindowCharge.lean) and [ClashCount](FccHP/ClashCount.lean) give
$$
n\,\#\mathrm{marked}\ \le\ 16D q |X|.
$$
This replaces the manuscript's 27 neighboring cubes with a smaller multiplicity and avoids integer division on negative coordinates. The boxes are used only in the proof. The actual test examines pairs of occurrences.

If the next scale is $R$, each child is within $L$ of its parent, and $4R+2L\le S$, then two children within $4R$ have parents within $S$. For unmarked children with equal symbols, the symbol-port pairs must coincide. The parents therefore have equal labels, and appending the same port gives equal child labels. Projection to the parent is injective on children of any fixed label, so its multiplicity remains at most $D$.

## Recursion and geometry

Use a power of two $r\ge 4096$ and write $r_0=r$ and $r_{i+1}=r_i^2$. In the code the step from level $i+1$ down to $i$ uses $r_i$, which is the manuscript's parameter at index $i+1$. The symbol widths are $r_i^8$ before the step and $r_i^4$ after. Use $q_i=2^{2r_i}$ ports, $n_i=2^{r_i}$ and $K_i=2^{20r_i}$. The packet counts are $P_0=1$ and $P_{i+1}=q_iP_i$. Set $S_0=2F$ and $S_{i+1}=2^{5r_i}$.

[CodePowers](FccHP/CodePowers.lean), [CodeRadius](FccHP/CodeRadius.lean) and [CodeLevels](FccHP/CodeLevels.lean) verify the symbol fit, expansion loss conversion and box capacity. They also check $4F\le 2^r$, $P_{i+1}\le 2^{3r_i}$ and $4S_i+2FP_{i+1}\le S_{i+1}$. Here $F$ is the actual FCC radius. By the proved strand lengths and step bounds, every child reference lies within $FP_{i+1}$ of its parent. First-middle injectivity and the endpoint bit verify the reference multiplicity assumption.

At port $j$ the leaf with local position $z$ occurs at $jP_i+z$. [Address](FccHP/Address.lean) uses this bijection to compute each symbol on demand. [Subblocks](FccHP/Subblocks.lean) restricts the locations to children. [LeafJoin](FccHP/LeafJoin.lean) transports the comparisons back to full absolute positions. Equality of labels at leaves recovers both the root name and every port.

## Loss through all levels

At height $h$ let $A$ be the total leaf count for the given parents and $B$ the retained count. Use the integer invariant
$$
(A-B)2^r 2^h\ \le\ A\cdot32D(2^h-1).
$$
At height zero there is no loss. At height $i+1$ the new deletions cost at most $16D/2^{r_i}$ of all leaves since subtrees have equal size. As $r_i\ge r+i$, this is at most $16D/2^{r+i}$. The remaining subtrees satisfy the height-$i$ bound. Adding the two costs proves the invariant, as checked in [TreeBudget](FccHP/TreeBudget.lean) and [CodeTree](FccHP/CodeTree.lean).

The $6g$ root streams thus lose at most $192DgP/2^r$ endpoint occurrences, for $P=P_h$. [EndpointFlags](FccHP/EndpointFlags.lean) turns the complement of the surviving leaves into flags and proves simultaneous consistency for all comparisons within $2F$. With geometric loss $n$ and returned packing size $m$, the final inequality is
$$
(g-m)P\,2^r\le 3\big(n\,2^r +192DgP\big).
$$

## Checks and instantiation

Run `python3 -B code_check.py` to compare Lean's emission and collision filter with independent address enumeration and output buckets. The checker covers 64 addresses, 102 spatial configurations with negative coordinates and boundary ties, and 1,836 retention decisions. It also verifies the window containments and counts in those configurations. It deliberately uses toy sizes. The all-scale claims above come from the Lean proofs.

[Coding.pv_image](FccHP/PVExpansion.lean) proves that the finite-field generator on $a\le 2^{20r_i}$ inputs has at least $a(q_i-20r_i(r_i^8-1))$ distinct outputs including the port. Expands.of_loss and Large.code_loss supply the numerical conversion. See the [field tables](FIELD_TABLE_PROOF.md) and [polynomial-time encoding](POLYNOMIAL_TIME_PROOF.md).
