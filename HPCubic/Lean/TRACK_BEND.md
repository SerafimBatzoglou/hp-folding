# Raised bends and the ladder exit

Rules 126–133 delete the marker at time u from the original sequence
0, u, d, n. Their edited walk must visit (0,0,0), (1,1,0) and (2,2,0)
at the three surviving times. All four times are even.

## Why the two pieces fit

[TrackLadderEnd](CubicHP/TrackLadderEnd.lean) and
[TrackLadderPay](CubicHP/TrackLadderPay.lean) give a reusable lemma.
Suppose an injective unit-step walk ends at (k,k,0) at time d.
Before d it satisfies the slab inequalities for width k+1 and x < k.
Append a translated ordinary ladder of even length n−d ≥ 2.
Its first vertex agrees with the end of the walk. Every vertex of
the ladder has x ≥ k, so the two parts intersect only at the join.
The ladder can descend arbitrarily far in z. Its last vertex is
(k+1,k+1,0). Before that vertex it stays inside the required slab.

Every contact already paid by time d is retained. If the last
gap has an outgoing H then n−d ≥ 4, and the ladder visits (k,k+1,0)
at time n−1. This gives the new nonconsecutive contact (d,n−1).
Its second endpoint is later than d, so it cannot duplicate any
previously counted pair. This extra contact is required for odd tags.
Here k = 1. The single-branch template already implies the necessary
inequalities before d, even at positions with x+y = 3.

## The first part of the walk

Let c and w be the first and second intervening H times after u.
Only the first is needed on the one-pair branch.
[TrackBendTags](CubicHP/TrackBendTags.lean) and
[TrackDoubleBendTags](CubicHP/TrackDoubleBendTags.lean) derive the
timing and H facts from the actual masks in both orientations.

| Tags | Contacts through d |
|---|---|
| 126, 127 | (0,d−1), (u,c), (u,d−1) |
| 132, 133 | the same three and (1,u) |
| 128, 129 | (u,c), (u,w), (t,u) |
| 130, 131 | (u,c), (u,w) |

For [one pair](CubicHP/TrackSingleBend.lean), raise the arms at
level zero and finish with the ordinary hook. Times 0, u, c, d−1
have sites (0,0,0), (0,1,−1), (0,2,−1), (0,1,0). The entry rules
also give H at time 1 at (0,0,−1) and u ≥ 4.

For [two returning H's](CubicHP/TrackDoubleBend.lean) we have
u+3 ≤ c, c+2 ≤ w, w+3 ≤ d. If a suitable H at time t in the first
gap is available, choose x = t−1. The masks on 128 and 129 ensure
this and imply x ≥ 2 even and x+4 ≤ u. Otherwise use x = 2.
For u > 2 use level one with outgoing times x,u and returning times
w,c indexed from the center. At times u, c, w the sites are
(−1,2,−1), (−1,3,−1), (0,2,−1). The elbow at x+1 is (−1,1,−1).
For u = 2 the earlier level does not fit. The extra-arm construction
at level zero gives (0,1,−1), (−1,1,−1), (0,2,−1) at u, c, w.
This proves both required contacts. In every case Lean checks the
strict time separation and distinctness of the reported pairs.

[TrackBendTime](CubicHP/TrackBendTime.lean) and
[TrackDoubleBendTime](CubicHP/TrackDoubleBendTime.lean) prove
polynomial coordinate evaluation using the same single-tape cost
model as the rest of the proof.

## Independent comparison

Run `python3 -B check_track_bend.py` after `lake build`.
The test forced 17,328 offers, including 912 two-step cases.
It matched all 538,950 positions on 9,974 distinct inputs to the
Lean drawing routine with the Python track and checked 30,245
contact pairs. The unbounded proof is in Lean and does not use
the sampled comparisons.
