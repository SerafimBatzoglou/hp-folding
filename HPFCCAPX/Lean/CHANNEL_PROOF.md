# From physical strips to ordered sections of a packet

This is the Lean argument for [SEVEN §3](../SEVEN.md). Fix any binary word, an unrestricted fold and a programmed middle of an HHH. A *post* selects one of its two incident alternating pieces, its signed tag and a chart with that piece on the top face. An axial step has length two in the scalar coordinate $t$. We use integer site numbers along a row.

## Local bijection using just the two ends

Take two posts on one row with the same outward normal. In the available chart margins they see the same marker, length and tag. Read the actual black sites of each minimum traversal, one per normal pair, ending with the middle. The two ends of each normal pair have the same $t$. In advancing from pair to pair or to the middle, the change in $t$ has absolute value at most two by FCC adjacency and is odd by the row equation. Thus it is $1$ or $-1$.

Start at the middles and work backwards. A positive difference in $t$ is at least two. It can fall by at most two in one step. Equality of $t$ in the new row would identify the black sites, then the word indices by self-avoidance, the two pieces by uniqueness, and finally their middles by uniqueness of the attached center. This is impossible. [Post.sample_order](FccHP/ArmOrder.lean) proves strict order through the whole strip.

Use the reference post as origin at both ends. Relate middle offset $i$ to tip offset $j$ if an actual post makes this transfer, with the margin needed to compare its source in the original chart. This relation is single valued and strictly increasing. [StripEnds](FccHP/StripEnds.lean) covers both windows $[-n,n]$ separately.

* Every required middle has an arm on this face by the program and its clock.
* Each required P tip has an actual arm by local access. The source-row theorem puts its middle on the desired marker. The displacement from the observed column is at most $3M$ and the reference column displacement is at most $2M$.

The preimage of a required tip is initially allowed to be outside the window. Suppose $i$ maps to $i$. The image of $i+1$ is at least $i+1$, and the preimage of $i+1$ is at least $i+1$. Strict increase and single-valuedness force equality. Apply the reverse inequalities to the predecessor. Induction from zero proves [Post.translation](FccHP/Translation.lean), with clean radius $n+5M$ and $n+7M+6\le\lfloor R/4\rfloor$. This proves the exact translation needed here without a separate surjectivity argument at intermediate rows.

## A cut between sections

[Alphabet.Connects](FccHP/Connections.lean) uses actual word indices, two signed arms and a backbone step between their P tips. [Section.transfer](FccHP/Section.lean) equates this relation at middle positions with the physical PP matching on the tip rows. The statement works on either side, including a turn within one side. Each section records centers and their program tests.

At a compulsory crossing use the actual partner of the reference tip as the next origin. At a designated cut the reference may turn. [Post.facing_post](FccHP/AcrossTag.lean) obtains a post on the opposite row with the required signed tag even then. It transports an adjacent compulsory crossing, uses the computed offset to locate a P site and recovers its real arm. The clock at the opposing post identifies the tag. It does not require the two reference tips to bond at this cut. Take the other arm at the new middle to continue the channel.

[Transition.count](FccHP/CenterGaps.lean) gives the same number of deleted pairs with the full alternating tiling in each gap at the middle rows. There is a useful strengthening. By splitting at any intervening through and inducting, [Cut.rigid](FccHP/RigidGap.lean) gives $s-j=r-i$ for **any** two throughs $i\mapsto r$ and $j\mapsto s$ in the window. The shift may be nonzero. At a compulsory cut the origin through anchors it to zero. An interior position cannot turn and its partner is within the window, so every interior index maps to itself.

## Quantitative scope

[Post.channel](FccHP/Channel.lean) supplies $h$ successive cuts with the same axial sign, using radius $n+20M+3Mh$. Each step moves the origin at most $3M$ in Cartesian maximum norm. [Channel.phase](FccHP/PacketPhase.lean) shows that from type zero, plus, the types before wrap are $2s$. Only cuts $s\equiv2\pmod3$ are designated, so the two internal steps of every unit preserve interior indices.

For $b>0$ bits set $q=216b$, $M=2(5000+11q)$, $F=10^8qM$. Take $R\ge10^{12}F$ and $T\ge100R$. [Fold.packet_channels](FccHP/PacketScale.lean) takes $h=108b$ and $n=F$. The full radius required above is at most $2F$. With the prior exceptional sets and the word program failures as seeds, the cost per seed is at most $(4F+1)^3$ for the entire channel. The start can be any signed leg at any surviving center. Bounding the seeds for the generated word and identifying its excursions are further obligations.

Run `python3 -B channel_windows.py` for a separate finite check of signed steps, partial order maps and all pairs of throughs in the short open windows. Removing either end-coverage test admits failures. Skew cuts include nonzero shifts.
