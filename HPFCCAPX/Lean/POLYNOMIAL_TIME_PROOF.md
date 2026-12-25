# Polynomial time for the single FCC word

[PolyCost.encoder](FccHP/PolyCostForward.lean) proves that given any source algorithm A and any fixed rational $R>1$ there exists a total polynomial-time single-tape transducer f with $f(u)=A.\mathrm{instanceMap}(R,u)$ for every valid u. The input is just the source string. The polynomial can depend on A and R. The theorem requires no additional field, circuit or word generation procedure.

The [path proof](PATH_TIME_PROOF.md) reduces this claim to computing one child symbol at a variable level $i<h$. [FieldTable.internal](FIELD_TABLE_PROOF.md) supplies the precise field numbering and arithmetic for that level. Write q for its order and m for the parent width. Both have polynomial-time unary representations. The proof below never lists the possible parent strings.

## Coefficients and the right-to-left scan

[PolyCost.data](FccHP/PolyCostData.lean) stores a length t and then t coefficients in increasing degree order. Every field identifier is written in unary with a zero delimiter. The tape has length at most $B(t,q)=t+1+tq$. Trailing zeros are stored. A request beyond the last coefficient returns the identifier of field zero. [The writer](FccHP/PolyCostBuild.lean) computes each entry from its index and concatenates the results. Addition uses the larger length and reads with zero extension, scalar multiplication keeps the length, and prepending a coefficient and taking a prefix use the same format.

[PolyCost.fold](FccHP/PolyCostFold.lean) starts with the result on the empty list. At step j it holds the result on the last j coefficients. The next coefficient has index $t-1-j$. This implements the defining recursions in [Tape](FccHP/TapeBasic.lean) with one bounded iteration per list. For each use of this lemma we supply a cap on the entire serialized state for every suffix.

* To multiply x by the list starting with y, add $yx$ to a zero followed by the product with the remaining list. The empty right list gives an empty product. At all steps the bound on length is the sum of the two input lengths. This even covers the stored zero coefficients when the left list is empty.
* For modular reduction prepend the new coefficient, subtract the degree-m entry times the monic modulus, and take the first m entries. Each completed state stores at most m coefficients, including when the high entry was zero.
* Evaluation at z uses Horner's rule with state $c+zv$ from the next coefficient c and the preceding value v. A single field identifier costs at most q bits.

[PolyCost.product, reduce and value](FccHP/PolyCostHorner.lean) are machine theorems for these actual lists and values. Polynomial identities alone would not bound storage.

## Modulus, powers and output

Start with $(X,1)$ and replace $(x,y)$ by $(x^2+y^2,xy)$. After j rounds each list has length at most $2\cdot 2^j$ by induction. The requested horizon is eight times the tower depth, and two to this power equals m. The [packed pair](FccHP/PolyCostPair.lean), including the extra length field and delimiter, has length at most $3B(2m,q)+2$ throughout. [PolyCost.modulus](FccHP/PolyCostModulus.lean) combines the two lists with the field marker to give the same modulus as Tape.modulus.

The initial list lifts each parent bit to field zero or one. Square and reduce for each requested round, retaining at most m coefficients by [Tape.size](FccHP/TapePowers.lean). For output position j let $b=2\,\mathrm{rate}(r,i)$ and $k=20\,\mathrm{rate}(r,i)$. The quotient of j by b selects the port if zero, and otherwise selects the evaluation at the port after one fewer squaring rounds than the quotient. Read the remainder bit of the numbered element in little-endian order. At $j\ge(k+1)b$ output zero. Even an evaluation performed before masking padding takes at most j rounds.

[PolyCost.ruleBit](FccHP/PolyCostRule.lean) identifies this calculation with the exact field tuple and padding of Tape.rule. Writing all output bits proves PathCost.Stage. Following a path supplies arbitrary bit access, which the graph and word writers use to produce the specified H/P word. The loose-ratio branch writes HPPH. The [reverse time proof](RECOVERY_TIME_PROOF.md) covers recovery from folds.

## Checks

Run `python3 -B poly_cost_check.py` from this directory. [Lean](PolyCostCheck.lean) prints actual tapes and packets at field orders 2, 4, 16 and 256. [Python](poly_cost_check.py) checks 392 coefficient tapes including empty lists and 192 padded packets by direct convolution, independent modulus generation, long division and evaluation by powers. These are small arithmetic checks. The transducer theorem is universal and does not rely on simulation at the manuscript's large constants.
