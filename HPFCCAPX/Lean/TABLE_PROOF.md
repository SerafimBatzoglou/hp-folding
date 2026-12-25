# A four-query Boolean test of a binary relation

The [deterministic schedule](FccHP/TableSchedule.lean) and [integer loss theorem](FccHP/TableCount.lean) implement the local test in the [tester plan](TESTER_PLAN.md). The endpoints have finite alphabets $A,B$. A label $i$ is represented by the evaluation table $x\mapsto x_i$ on all bit masks. Use a private table on **all** pairs $A\times B$ for each edge and a mask $R$ indicating the allowed pairs. This keeps the schedule size independent of the relation, even for an empty relation.

## Correcting a table

Write $+$ for XOR and products for AND. Take a table $f$ on the masks of one alphabet. The three checks, with independent uniform masks $x,y,z$, are
\[
 f(x+y)=f(x)+f(y),\qquad f(x+1)=f(x)+1,\qquad
 f(z+xy)=f(z)+f(x)f(y).
\]
Assume each failure rate is below $1/64$. Let $\delta$ be the first rate.

* For each fixed $x$, let $g(x)$ be the majority of $D_x(y)=f(x+y)-f(y)$, breaking ties toward zero. For every $y$ the average error of this majority is at most the average error of using the constant $D_x(y)$. Average over $y$. Two independent samples of the derivative thus disagree at least as often as its minority fraction. Sample them at $y$ and $y+z$. They agree if addition passes at $(x+y,z)$ and $(y,z)$. Each pair is uniform. Therefore [for every $x$](FccHP/TableDerivative.lean) the minority fraction is at most $2\delta$. Also $g(x)\ne f(x)$ forces additive error at least $1/2$ conditional on $x$, so $f$ and $g$ differ on at most $2\delta$ of the masks.
* For fixed $x,y$ we have $D_{x+y}(z)=D_x(y+z)+D_y(z)$. The three majority predictions jointly hold for some $z$, since their total failure is at most $6\delta<1$. Thus [$g$ is additive](FccHP/TableAdditive.lean) everywhere. The complement test forces $g(1)=1$, since $x$ and $x+1$ are both uniform and $1/64+4\delta<1$.
* The [masked product test](FccHP/TableProduct.lean) for $g$ fails with probability below $1/64+8\delta<1/4$. Replacing the four entries costs at most $2\delta$ each. In this argument $z+xy$ is uniform even though $xy$ need not be. By additivity the test detects exactly $H(x,y)=g(xy)-g(x)g(y)\ne0$. This defect is biadditive. If $H(a,b)\ne0$, then for every $x,y$ at least one corner of $\{x,x+a\}\times\{y,y+b\}$ has nonzero defect, since the alternating sum is $H(a,b)$. Each corner is uniform. This [forces failure at least $1/4$](FccHP/TableRectangle.lean), a contradiction.
* The unit is the sum of the singleton masks. Some singleton has nonzero image, hence image one. Multiplying by it [identifies $g$ as evaluation](FccHP/TableSingleton.lean) at its coordinate. Two distinct evaluations differ on precisely half the masks by flipping one coordinate. Thus [exactly one label](FccHP/TableEvaluation.lean) has evaluation within $1/32$ of $f$. The [executable decoder](FccHP/TableDecode.lean) searches for that label and returns a supplied default when absent. The same decoder is used on every incidence.

## Consistency and membership

Use the three checks on each of the two endpoint tables $f,g$ and the private table $p$. For each projection $\pi$ onto an endpoint, test
\[
 p(z+x\circ\pi)=p(z)+f(x)
\]
with that endpoint's table in place of $f$. Finally test $p(z+R)=p(z)+1$. These are twelve check types. For either projection, replacing the three entries by their evaluations costs less than $3/32$ in failure probability. If the projected pair and endpoint disagree, the evaluation tables fail on half the masks. [This is impossible](FccHP/TableProjection.lean) if the projection test fails with probability below $1/64$. The membership check costs less than $2/32$ on replacement and fails identically on an invalid pair. The same argument therefore forces the decoded pair to be valid.

[Each query](FccHP/TableQuery.lean) has four addresses and a Boolean predicate, repeating addresses for padding. Enumerate one triple of masks per table and a choice among twelve check types. Every unused mask contributes equal multiplicity. For $a=|A|$, $b=|B|$ there are
\[
 D=12\cdot 2^{3(a+b+ab)}
\]
choices. [Exact averaging](FccHP/TableRows.lean) identifies the fraction of failed queries with the mean of the twelve rates. If fewer than $D/768$ fail, each rate is below $1/64$. Therefore a violated decoded relation forces **at least $D/768$ failed queries**, including for arbitrary malformed tables. A satisfying pair with its three evaluation tables passes every query. The proof works when addresses repeat or the two endpoints coincide. The enumeration is constant per edge only for fixed alphabet bounds. This lemma alone gives no gap amplification.

## Checks

After building, run `python3 -B table_check.py`. For two labels per endpoint the script screens all 16 possible endpoint tables and all 65,536 private tables using necessary local inequalities. It checks both projections and membership for every surviving combination and all 16 relations. It also compares 768 cases with the actual Lean implementation, checking four addresses, acceptance and both decoded labels on exact, perturbed and arbitrary tables. A separate `python3 -B tester_plan_check.py` exhausts the tables for three labels and tests the proposed first-moment identity for walks.
