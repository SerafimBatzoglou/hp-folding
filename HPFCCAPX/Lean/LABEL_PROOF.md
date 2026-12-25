# From PP steps to clock labels

This is a partial formalization of [SYNC](../SYNC.md) Sections 1–3. Theorems about a word arm or a contact below refer to the actual fold. The last part about the two pairs of markers is a combinatorial implication. The [physical synchronization proof](SYNC_PROOF.md) supplies its hypotheses in a clean neighborhood.

## Recovering a source

Let a dock describe a piece at the top of a chart with normal $d$, using an inverted chart for an arm originally on the bottom. At a marker the black base of a PP tip minus $d$ is exactly the middle of the three black sites. Its two rays recover the widths of the strips preceding and following that marker. In [predecessor](FccHP/Predecessor.lean), compare that middle in two charts with the same normal. The axial directions agree up to sign. The ray test of the [common clock](COMMON_CLOCK.md) therefore identifies the forward step up to one axial step, and identifies the preceding width.

For a piece with source $C$, the black base is $C+zp+jv$ in the dock frame. We have $0<z\le M$ and $|j|\le 2M$. Changing the forward direction from $p$ to $p-v$ and allowing either axial sign costs at most $3M$ in the axial index. Subtracting the displacement in the observing chart recovers $C$ at the preceding marker with that axial error. This is [source_row](FccHP/SourceRow.lean).

In [GateSources](FccHP/GateSources.lean) two tips one axial step apart on the same face have the same preceding marker and therefore equal lengths. Their HHH sources are on the same marker with axial separation at most $5M+1$. For two successive crossings use [consecutive](FccHP/Consecutive.lean). The second opposite tip lands at the marker of the first opposite center. In the chart of that first center the second center lies at row $-z'$ where $z'$ is its own half-length. The rows $-z',0$ are successive and the axial separation is at most $5M+2n$, with $n$ the contact comparison radius. This uses $4M+2n+10\le N$ and the hypotheses of the [order proof](ORDER_PROOF.md).

## The program test

A [Tag](FccHP/Tag.lean) records a type $i$ in the finite cycle and a sign $s$. Its label is $i$ for plus and $i-1$ for minus. Write $F$ for reversing the sign and $T$ for advancing the type by $s$ while retaining the sign. The target of a normal join is $FT^2x$. For $q\ge16$ the two labels on a tag distinguish its sign and type. A normal join changes the label.

The [alphabet](FccHP/Alphabet.lean) assigns distinct half-lengths to labels. The construction for any positive bit count $w$ has $q=216w$, base $k=5000+10q$, half-length $k+i$, and $M=2(k+q)$. Its allowed turns are the minus arms at residue zero and plus arms at residue four modulo six. The guard and all size bounds are checked including wraparound. [Leg](FccHP/Program.lean) tests two actual maximal alternating pieces on opposite word sides of one index with these selected lengths. It implies the word predicate Unequal. Programmed also requires a legal partner on each arm. By the same-face theorem a normal program join between two such docks must cross. A physical same-row join must be a program reversal. This implication alone permits the possibility of a reversal crossing.

## Two rows suffice for the sign test

Read both layers in the same physical direction. Denote successive top tags in the lower layer by $x,y$ and in the upper layer by $a,b$. The corresponding upper bottom arms are $Fa,Fb$. The only adjacent-tag condition is that the first top label equals the next bottom label. This says $y=Tx$ or $y=Fx$, and likewise above.

[Correspond](FccHP/NoFlip.lean) requires $a=T^2x$ or both $x,Fa$ designated. It makes the analogous requirement on $y,b$. This is weaker than requiring particular PP sites on both rows to be paired.

Suppose $y=Fx$. If both lower arms have normal destinations, their upper types differ by four. They cannot be consecutive with opposite signs, since opposite signs require equal types. If a lower arm is designated, the other is compulsory. The [guard](FccHP/Guard.lean) makes that compulsory arm's destination a wholly free even type. Its neighbor is either the very same free type or an odd type, also free. In either case the other upper bottom is compulsory. This forces the other correspondence to be normal and yields the same contradiction. Thus $y=Tx$. The argument dispenses with a test of the next higher layer in the manuscript. If both layers are oriented, at least one of the two lower arms is compulsory and the phase propagates through the other row even if all of its sites turn.

Run `python3 -B clock_pairs.py` for a separate exhaustive test at $q=16$. It tries all $3^8$ ways of choosing at most one signed arm of each even type. The 453 masks satisfying the spacing rule give 28,992 lower pairs and exactly 14,496 compatible quadruples, all with the predicted sign and phase. Removing spacing admits a false flip already with just the minus arm at zero and the plus arm at two designated. This counterexample concerns the local comparison test. It does not assert the existence of an FCC fold realizing those four tags.
