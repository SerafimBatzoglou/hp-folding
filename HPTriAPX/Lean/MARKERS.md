# Matching both visits of every anchor

All coordinates are relative to the slit. Rows $-1$ and $0$ carry the lower and upper visits. A label $j$ has socket separation $w=2j+4$ and requires $4j+8=2w$ steps. The visit may leave its baseline by one step. This matters because a lead can pass a turn at height $-2$.

## Consecutive markers

Use the increasing coordinate $u=x$ on the right and $u=-x$ on the left. Let a nonempty consecutive group start at list index $a$, with $n$ anchors. Write $u_i$ for the coordinate of the first socket at index $a+i$ and $w_i$ for its width. Put
\[
 d_i=\sum_{k<i} w_k,\qquad S=u_{n-1}-u_0+w_{n-1}.
\]
The gap after marker $i$ is $u_{i+1}-u_i-w_i>0$ by the $200E$ spacing and $w_i\le E$. Add ten steps on each end. [PaddedLine](TriAPX/PaddedLine.lean) appends the final horizontal connection to the strip list from [LineBuild](TriAPX/LineBuild.lean). Every step off the baseline has $u$ between $u_0$ and $u_0+S$ inclusive. The proof allows ties in abscissa at a socket.

[MarkerGroup](TriAPX/MarkerGroup.lean) verifies that socket $i$ is reached at time $10+u_i-u_0+d_i$. Indeed each gap changes elapsed time by exactly its length and each visit increases the difference between time and horizontal distance by its width. Total length is $20+S+d_n$. For every $i$ the sum $d_i$ equals the difference of the wall's prefix sums at $a+i$ and $a$.

## Orientation

[MarkerPose](TriAPX/MarkerPose.lean) places the local path by translation on the right and by a half-turn followed by translation on the left. If $x_0$ is the first socket abscissa the two maps are
\[
 z\mapsto z+(x_0-10,-1), \qquad z\mapsto (x_0+10,0)-z.
\]
The second map interchanges the two visits. On the left, build the local upper path to produce the physical lower visit, and conversely. The translation of the standard paired strip for an anchor starting at $x$ is $(x+1,-1)$ on the right and $(x-w+1,-1)$ on the left. It is the same for both visits. [MarkerWalk](TriAPX/MarkerWalk.lean) proves the trace at every time in the closed socket interval, as well as both endpoints, the two margins and the vertical bounds.

## Generated clocks

[MarkerSizes](TriAPX/MarkerSizes.lean) identifies the duration between the external sockets with $2w$ for a single marker. In either final group the displacement from the first socket is $1000E i$. The prefix sum difference is the extra time already used in the floor chord calculation. [TurnMarkers](TriAPX/TurnMarkers.lean) and [TurnWalk](TriAPX/TurnWalk.lean) thus realize the exact times of all turn markers on the [row clock](ROWWALKS.md). Every turn starts ten steps before its first socket and finishes at the next row time.

[SupplyMarkers](TriAPX/SupplyMarkers.lean) places a padded visit above each gate, from $v_i-10$ to $x_i-e_*-10$. [RoofMarkers](TriAPX/RoofMarkers.lean) realizes the two entire roof lists. Their starting times are ten steps before the first socket on the respective wall clocks. [MarkerPair](TriAPX/MarkerPair.lean) gives the joint statement Rail.pairedRead. Subtract one from the actual triple position, then subtract the starting time of the piece. At this offset plus any $s$ from zero through $4j+8$, the site on the piece equals the placed strip at time $s$. On the insert this uses the near-to-far direction. Reversal into final backbone order belongs to the assembly.

These are statements about the individual pieces. Their union must be made into a simple route and the traces transported to that route before applying the contact score theorem.
