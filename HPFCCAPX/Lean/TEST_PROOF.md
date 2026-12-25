# Fixed-width tests to a single FCC word

This completes the conversion of a supplied family of local tests in [SOURCE Section 1](../../HPAPX/SOURCE.md) through the [unrestricted formula theorem](EXPANDER_PROOF.md). [The verifier proof](VERIFIER_PROOF.md) constructs the underlying robust assignment tester.

## Finite alphabets

Each variable $x$ may have its own type $X_x$. A [codec](FccHP/TestSymbols.lean) uses $d$ bits to encode each symbol, decodes every bit pattern to a valid symbol and decodes each encoding to the original symbol. [TestAlphabet](FccHP/TestAlphabet.lean) gives explicit codecs for any positive alphabet sizes at most $2^d$, with unused codes sent to zero, and for Booleans when $d>0$. A constraint reads $w$ positions, possibly with repetitions. The predicate may depend on the index of the constraint and all the queried symbols.

Replace the $v$ variables by $vd$ bits. Read the $d$ bits of each query in order and decode locally before applying the original predicate. This makes $m$ tests on $b=wd$ bits each. For every bit assignment, the set of failed tests is identical to that on the globally decoded symbols. Conversely every assignment on the original alphabets is recovered from its encoding. Thus satisfiability is preserved in both directions. All variable and query indices use the explicit product numbering.

## Private chains with exact loss

Fix a Boolean test $i$ and a pattern $p$ of $b$ bits. Give this pair fresh flags $z_0,\ldots,z_b$. Write $y_j$ for the bit queried in position $j$. [TestChain](FccHP/TestChain.lean) emits the following clauses.

* The initial clause requires $z_0$ to be true.
* For each $0\le j<b$ require $\neg z_j\lor(y_j\ne p_j)\lor z_{j+1}$.
* For a rejected pattern require $\neg z_b$. For an accepted pattern use the tautology $z_b\lor\neg z_b\lor\neg z_b$.

Unit clauses are tripled. This uniform construction handles zero-width tests and costs exactly $2^b(b+2)$ clauses and $2^b(b+1)$ extra variables per test.

If $p$ equals the actual input, all initial and transition clauses being true forces the last flag true by induction. When the predicate rejects, at least one clause in this chain fails. Chains for different tests are disjoint. Reading only the original variables therefore gives
\[
       \#\text{failed tests}\le \#\text{failed clauses}
\]
for **all** settings of the auxiliary variables. [Test.recovery](FccHP/TestRecovery.lean) proves this by mapping each failed clause to its test index.

Set $z_j$ to indicate that the first $j$ input bits match the first $j$ pattern bits. All initial and transition clauses now hold. The only possible failure is the final clause for the actual pattern of a rejected test. [Test.exact_loss](FccHP/TestExact.lean) proves equality of the two counts, even on unsatisfiable instances. These flags minimize failures among all extensions of the given input. In particular every satisfying assignment extends perfectly.

## Composed guarantee and boundary

For accuracy parameter $K$, [Test.system_family](FccHP/TestFamily.lean) uses the formula parameter $2^b(b+2)K$. [Test.Symbols.symbol_family](FccHP/TestSymbolFamily.lean) gives one binary FCC word for a nonempty family of nonempty systems. It uses the same graded guarantee, producing one symbol assignment for each index from an arbitrary fold. For any fold within ratio $1+2/2^r$, every index $i$ such that all systems through $i$ are satisfiable has
\[
 K\,\#\text{violated tests at }i < m_i .
\]
This holds without a bound on the number of queries to a variable. The word length is at most $C(J,b,r)(1+\sum_i m_i)^4$. The binary word uses an existentially supplied graph code, and its decoder receives the corresponding constructed data.

A general assignment with few violated tests need not be a valid source witness. [Witness protection](PROTECTION_PROOF.md) supplies an executable correcting code and verified recovery conditional on a tester with a distance guarantee for its designated inputs. See [the tester](TESTER_PLAN.md), [machine proofs](TIME_PLAN.md) and [threshold argument](THRESHOLD_PROOF.md) for the composition.

## Independent checks

Run `python3 -B test_check.py` after building. Python reconstructs the emitted clauses from the truth tables of twelve systems of widths zero through five. It checks all 904 clauses, compares the extensions and restrictions on 192 source assignments, and exhausts 92,928 assignments of individual private chains to verify their minimum losses. A separate check covers every one of the 64 binary encodings for a system with alphabet sizes one, two and three, including out-of-range blocks, repeated queries and canonical re-encoding.
