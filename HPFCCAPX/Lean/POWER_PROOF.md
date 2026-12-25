# Powering by two endpoint reports

[Power.amplify](FccHP/PowerAmplify.lean) discharges the first moment, domination and support hypotheses of [Mix.from_first](FccHP/MixEstimate.lean) for an explicit binary constraint system. It applies to every rule on the [reversible graph](MIXING_PROOF.md), with arbitrary permutations for the two nonglobal families. Normalizing a given input system to these families is a separate step.

Let $s$ be the number of labels, $T>0$ the powering parameter, $d$ the degree, and $n>0$ the number of vertices. [Power.powered](FccHP/PowerQuery.lean) uses the same vertices. Each label is now a report giving one old label for every port word of length less than $T$. For each starting vertex, word of length $2T$, and $h\in\{1,\ldots,2T-1\}$ issue one constraint between the start and the vertex after $h$ steps. There are exactly
\[
 n d^{2T}(2T-1)
\]
indexed constraints. The unused final ports are padding. At each of the first $h$ steps with $a$ previous steps and $b$ following steps inside the prefix, check the old directed rule if $a,b<T$. The left report is queried on that initial word of length $a$. The right report is queried on the reversed last $b$ steps of the prefix. The constraint passes if all these checks pass.

## Walk reversal and decoding

[Power.trip](FccHP/PowerTrip.lean) carries a start and port word to the endpoint and the sequence of return ports in reverse order. To prove it is an involution, remove the first port, traverse the tail from the resulting vertex and append the first return port. Conversely, appending an input port puts its return port first in the output. Induction cancels the inner trip, and reversibility cancels the outer step. The empty word is fixed. [Power.segment](FccHP/PowerTrace.lean) identifies the endpoint of an arbitrary contiguous subword. Consequently truthful reports, which give the old label of the terminal vertex of each word, pass every new constraint when the old assignment is satisfying.

For a vertex $x$ and length $a<T$, take the report at the end of an outward walk from $x$, evaluated on the reverse word. Let $p_a(x)$ be the fraction of words giving the decoded label. [The decoder](FccHP/PowerPopularity.lean) chooses a label maximizing the sum of such fractions, resolving ties by a supplied listing of the finite alphabet. Summing the scores of all labels gives $T$, so the winning score $p(x)=\sum_a p_a(x)$ is at least $T/s$. The length receives uniform weight, even when there are more words of a greater length. Decoding truthful reports recovers every label exactly.

## First moment

Mark the directed edges violated by the decoded labels. Write $B(e)$ for this indicator, $P$ for the port permutation and $\delta$ for the mean of $B$. On a sample let $Y$ count eligible positions where $B(e)=1$ and both reported labels agree with the decoded labels of their respective vertices.

Fix $a,b<T$. The relevant length is uniquely $a+1+b$. [Power.splice](FccHP/PowerCut.lean) gives a bijective parametrization of all full walks by the middle directed edge $e=(x,i)$, a word of length $a$ starting outward at $x$, an independent word of length $b$ starting outward at $P(e)_1$, and the remaining padding. Reverse the first outward walk to obtain the actual starting vertex and prefix. Append the middle port, second word and padding. The inverse splits the walk at the given positions and reverses the prefix. This is a product parametrization even for loops, repeated vertices and repeated edges.

Under the bijection the fixed-length contribution averaged over all full walks is exactly the average of $B(e)p_a(x)p_b(P(e)_1)$ over directed edges. Sum over both lengths and then divide by the number of possible values of $h$. [Power.identity](FccHP/PowerFactor.lean) and [Power.first_bound](FccHP/PowerLower.lean) yield
\[
 (2T-1)\mathbb E Y = \mathbb E_e B(e)p(x)p(P(e)_1)
   \ \ge\ T^2\delta/s^2,\qquad T\delta\le 2s^2\,\mathbb E Y .
\]
No plurality estimate at fixed length is needed.

[Power.dominated](FccHP/PowerDomination.lean) injects counted positions into the $2T$ steps using the index $a$. At fixed $h$ there is at most one $b$ for each $a$. Thus $0\le Y\le Z_{2T}$, the full marked traversal count. [Power.support](FccHP/PowerSupport.lean) proves $Y=0$ on a passing sample. A counted position would check a violated relation on exactly its decoded labels.

## Result

Apply the proved [second moment and rejection estimate](MIXING_PROOF.md) with $K=64\cdot449^8$. Write $\varepsilon$ for the failure fraction of the powered assignment. For every collection of reports,
\[
  \boxed{\min(1,T\delta)\le (2s^2)^2(6+4K)\,\varepsilon .}
\]
Both fractions use the exact cardinalities of finite failure sets. The constant is independent of the graph size and of $T$. For fixed $s,d,T$ the exponent and alphabet of reports are also fixed. The [amplification proof](AMPLIFICATION_PROOF.md) charges the enumeration in the machine model.

## Independent checks

Run `python3 -B power_check.py` after building. An independent walk trace, with forward votes counted at the destination, agrees with the actual Lean decoder and predicate on 720 queries. It compares all four labels, the second endpoint, rejection, $Y$ and $Z$. The fixture has parallel edges, loops and changing port numbers. A separate `python3 -B opinion_check.py` enumerates 374,112 padded samples over 72 instances with lengths up to six. It checks the exact integer form of the identity, including the multiplicity of the unused suffix.
