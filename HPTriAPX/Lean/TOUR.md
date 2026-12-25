# A simple path through the entire third sector

The [six mounted rows and outer connectors](WALLS.md) and [assignment-dependent middle path](MIDDLE.md) give thirteen legs. [FrameTour](TriAPX/FrameTour.lean) records each containing region with both directed endpoints and its two absolute times. Write $a,b,p$ for the three widths $c_A,c_B,c_P$, and use $m=R/2$. The separation proof only needs $10\le K$, $K+20<m$, $2m\le R$, $0<e<K-1$, and $0<a,b,p<K-10$.

## Junctions

[TourBands](TriAPX/TourBands.lean) forms the following groups using the extreme-column bounds on the six rows.

* The incoming lead, P outer row, bridge and A outer row stay in $-e\le x\le m+a$ and $R+K\le y\le R+2K$. Their abscissa intervals are consecutive and the links are horizontal at the adjoining heights. Only $x=-e$ reaches the highest level.
* X meets the preceding group only at $(m+a,R+K)$. It descends at $x=0$ into the B inner row. The extreme-column constraint on that row leaves just the junction. Call everything through the B inner row the front part.
* A inner, the left wall connector and P inner stay in $0\le x\le m+a$, $R\le y\le R-1+K$. On both extreme columns the height must be $R-1+K$. The upward lead of G at $x=m+a$ therefore meets this group only at its tip. Call G and these three legs the inside part.
* B outer and the outgoing lead join at $(0,-R-K)$ and stay in $-b\le x\le e$, $-R-2K\le y\le -R-K$. The far walk $Y_2$ meets this group only at $(-b,-R-K)$. Together they form the exit.

[TourClear](TriAPX/TourClear.lean) checks the two remaining joins. G's interior has gauge at most $R-1$, strictly clear of X. Its downward-side lead $x=-b$ meets B inner only at the baseline, and its upper lead $x=m+a$ stays below X since X is at height $R+K$ there. The rest of the inside part also stays below the upper group, strictly left of the descent of X, and clear of its other sides. The sole front-to-inside junction is $(-b,-(R-1)-K)$.

For the final join, the prefix through P inner has $x>-R$ and $y>-R-K$. At negative $x$, it lies either at height at least $R+K$ or strictly below $y=x+R$. For $x<-b$ it stays above $-R$. Hence only the first vertical of $Y_2$ can intersect the prefix. At $x=0$ in the interval $[R,R+K)$ the prefix has only height $R-1+K$, exactly the joining site. The whole path satisfies
\[
 -R-2K\le y\le R+2K,\qquad y-x\le R+2K+e,\qquad y=R+2K\ \Longrightarrow\ x=-e .
\]

## Clock and labels

[TimedLeg](TriAPX/TimedLeg.lean) uses absolute times. If the joined legs run from $u$ to $v$ and $v$ to $w$, a visit of the second at local time $t-v$ becomes a visit at $(v-u)+(t-v)=t-u$. [TourJoin](TriAPX/TourJoin.lean) applies this identity through every join, with no repeated step at the common site.

[FitTour](TriAPX/FitTour.lean) and [TourScene](TriAPX/TourScene.lean) fill the legs from the generated dimensions and schedule. [TourTraces](TriAPX/TourTraces.lean) supplies G from the assignment. The joined route reads all six row intervals and both copies of every anchor, with the same translation and direction for its two copies. Each retained disk is read on its entire specified interval in its final orientation. The scene and drawing use exactly the same path.
