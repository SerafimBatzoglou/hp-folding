# Reuse of marker labels and synchronization

## Periodic banks

Consider one page of a matching on a linearly ordered list whose labels repeat with period $p>0$. Suppose matched endpoints have ranks differing by a multiple of $p$. We claim that a half-open interval of length $t$ containing all endpoints satisfies $p|M|\le t$. Empty matchings satisfy this directly. For a nonempty matching choose the edge $(a,b)$ with least left endpoint. Every other edge is entirely inside $(a,b)$ or entirely to the right of $b$, by disjointness and noninterleaving.

Write $b-a=kp$. By induction the $i$ interior edges satisfy $ip\le kp-1$. Hence $i+1\le k$, paying for the outer edge too. The right part has length at most $t-(b-a+1)$, so induction there finishes the bound. This is Nested.count. It allows omissions anywhere in the list.

In Bank.nested the list is a specified set of actual marker starts with increasing ranks from zero to one less than its size. Arbitrary intervening letters are permitted. The periodicity condition is checked only on equal block lengths. On a bank of $k$ starts, Fold.marker_pages and the disjointness from Fold.extract allow the preceding bound on each page. Bank.covered shows that the number internally paired is at most $4k/p$, since each pair uses two starts.

For $p=8$, at most $k/2$ can be internally paired. If $44(U-S)<k$, fewer than $k/2$ were omitted. There must be an actual scoring pair to the outside. If no other markers outside the bank have its labels except in a designated mate, this pair reaches the mate. The statement Bank.guard uses $22$ times the doubled deficit to express this strict inequality.

## Deletion estimate

For a string of length $n$, Sync means that every increasing equal-symbol matching across adjacent intervals of combined length $l$ uses strictly fewer than $l/16$ pairs. This is the local property of the synchronization string used by the manuscript. The following argument takes that property as a hypothesis.

Let $M$ be an increasing equal-symbol partial matching between two copies of the string. Let $T$ be the set of positions $i$ for which $(i,i)$ is absent. Every forward pair $(x,y)$ with $x<y$ satisfies $[x,y]\subseteq T$. A fixed point there would either share an endpoint or contradict strict order.

Make two accounts, each initially containing all of $T$. Take the first remaining forward pair $(a,b)$ in increasing order. Group all remaining forward pairs whose first index is less than $b$. Let $(x,d)$ be the last pair of the group. These pairs match $[a,b)$ into $[b,d+1)$ by monotonicity. Charge $[a,b)$ to the first account and $[b,d+1)$ to the second. Both intervals are fully available. The first is in $[a,b]$ and the second in $[x,d]$, and the remaining forward pairs have first index at least $b$ and second index at least $d+1$. Thus no position is charged twice on either account.

By Sync the total charge pays at least 16 units per forward pair. Thus $8|M_{\rm forward}|\le |T|$. Reversing the copies proves the same for backward pairs. Removing all fixed pairs from the count gives
$$
 |T|=(n-|M|)+|M_{\rm forward}|+|M_{\rm backward}|,
 \qquad 3|T|\le4(n-|M|).
$$
The proof in Alignment.deletion uses exact integers and loses nothing at the ends of the list. The estimate gives no construction of the strings. The proposed [elementary construction](SYNC.md) is a separate proof obligation.
