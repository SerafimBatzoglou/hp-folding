# Enclosure from the two contact pages

This is the checked argument for the enclosure and perimeter parts of Sections 2 and 3 of [the review](../REVIEW_APX.md). The main results are Program.Aligned.enclose and Program.Aligned.perimeter. They apply both to the five-row columns and to the 21-row columns for every valid row program in the low-loss regime.

Take two columns $p,q$ on rows $l,\ldots,h$. Write $p_r,q_r$ for the **word positions** of their H sites on row $r$, and $d_r=|p_r-q_r|$. From $p_l$ walk along the backbone to $q_l$, up the contacts of $q$ to $q_h$, along the backbone to $p_h$, then back along the contacts of $p$. This closed walk has length
\[
 P=d_l+d_h+2(h-l).
\]
There is one lattice box with spans $a,b$ containing the walk, with $2(a+b)\le P$. Every open backbone interval between $p_r$ and $q_r$ for $l<r<h$ lies strictly inside this box. Moreover the four faces at each such site have equal nonzero winding. No simplicity assumption on the closed walk enters the calculation.

## The box and its strict interior

Start with the singleton box at the initial point $o$. After each step grow it by the minimum needed to include the new point. The increase in twice the sum of spans is bounded by one plus the change in Manhattan distance to $o$. Indeed, growth is by one unit in a single coordinate and in that case the step goes away from $o$. For any other step the right side is nonnegative. Sum and use the return to $o$. Travel.closed proves this with arbitrary concatenations and reversals of walks.

Represent each unit face by its lower left corner. Suppose an integer face function vanishes far enough up and right, and every edge across which it changes has both endpoints on our walk. From any nonzero face, rays going up and right each meet such an edge. They bound its horizontal and vertical coordinates by the box, including the upper and right edges of the unit face. If all four faces at a site are nonzero, their four inclusions put the site in the strict interior. This is Flux.inner_box.

## Why there is a nonzero value

Use the signed crossing counts of [PAGES](PAGES.md). Let $W(i,j)$ be the winding of the backbone from $i$ to $j$ closed by contact $j$ to $i$. Reversing a contact negates this field. Form
\[
 F=\sum_{r=l}^{h-1}\big(W(p_r,p_{r+1})-W(q_r,q_{r+1})\big).
\]
At any test edge off both contact columns, changes across the edge due to the contacts vanish. The prefix flows telescope to the differences along the two boundary subwalks. Thus every edge where $F$ changes has both endpoints on the boundary walk. Each summand vanishes far enough up and right, so their finite sum does too.

For step $t$ define $D_r=[p_r\le t]-[q_r\le t]$. Read $F$ on the left face of the oriented backbone step, or its negative on the right face. On side $b$ the result is
\[
       \sum_{l\le r<h:\ {\rm page}(p_r,p_{r+1})=b} (D_r-D_{r+1}).
\]
This follows from the single-contact formula in Fold.readings. Contacts between the same rows share a page. Consecutive pairs of rows use opposite pages, by Program.turns.

Now choose $t$ strictly between $p_m$ and $q_m$ for $l<m<h$. Closed word intervals on different rows cannot overlap, since each is contained in one arm. Thus $D_m=\pm 1$ and all other terms $D_r$ vanish. Of the two bands incident at $m$, exactly one contributes on the left page, so the left value is nonzero. By injectivity this site belongs to neither column nor boundary subwalk. All four faces there have that same value. The argument covers either word orientation, including the final step into one of the two columns.

## Capacity

If $d_m\ge V^2-V$ for integer $V\ge3$, the $d_m-1$ open sites are distinct. The box has at least one interior site and $(a-1)(b-1)\ge V^2-V-1$. If $P\le4V$, then $(a-1)+(b-1)\le2(V-1)$ and the product is at most $(V-1)^2$, a contradiction. For three successive rows this gives $4V<4+d_l+d_h$. This conclusion still needs bounds on the two boundary lengths to identify the mark numbers.
