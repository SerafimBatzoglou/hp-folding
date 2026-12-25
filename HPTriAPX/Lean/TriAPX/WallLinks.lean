module
public import TriAPX.MarkedWall

/-! Include the straight roof intervals before and after the anchors.
The outer wall margins follow from the notch bounds in Section 8. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (f : Bool)

def wallLo := if f then P.R/2+w 0 P.k else -(P.R/2)
def wallHi := if f then P.R else -w 2 P.k

private theorem padding {x y a b l r R K M u v : ℤ}
    (c : if f then 2*K ≤ x ∧ x+a ≤ r else -l ≤ x-a ∧ x ≤ -2*K)
    (d : if f then 2*K ≤ y ∧ y+b ≤ r else -l ≤ y-b ∧ y ≤ -2*K)
    (i : u < K) (j : v < K) (p : 10 ≤ K) (q : K ≤ M) (e : 10000*r < R)
    (g : 40000*M ≤ R) (h : l ≤ r) :
    (if f then R/2+u else -(R/2)) < orderX f (R/2+x)-10 ∧
    orderX f (R/2+y)+b+10 < if f then R else -v := by
  cases f <;> simp only [orderX,Bool.false_eq_true,ite_false,ite_true] at c d ⊢ <;> omega

theorem wallRoom :
    P.wallLo f < P.wallFirst f-10 ∧ P.wallLast f+10 < P.wallHi f := by
  have v : 0 < P.count f := (P.roofGroup f).pos
  have a := P.bounds f v
  have b := P.bounds f (i := P.count f-1) (by omega)
  have u : w 0 P.k < P.K := (Timing.wide (S := P.frameScale) 0).1
  have t : w 2 P.k < P.K := (Timing.wide (S := P.frameScale) 2).1
  rw [P.firstRef,P.lastRef]
  exact padding f a b u t P.frame.1 (P.buffer.2.1.trans
    (P.buffer.2.2.1.trans P.threshold.2)) P.radius.2.2.1 P.radius.2.2.2.2.2 P.distances.2.2

def fullWall := (P.markedWall f).extend (P.wallRoom f).1.le (P.wallRoom f).2.le

theorem fullWallLen :
    (P.fullWall f).path.len = P.wallHi f-P.wallLo f+P.anchors.total f := by
  have v : (P.markedWall f).path.len = (P.roofGroup f).span+P.anchors.total f+20 :=
    P.roofLen f
  rw [fullWall,RoofRun.extendLen,v,wallLast]
  ring

theorem eastWall :
    (P.fullWall true).path.start = (P.R/2+w 0 P.k,P.R) ∧
    (P.fullWall true).path.finish = (P.R,P.R) := by
  rw [(P.fullWall true).start,(P.fullWall true).finish]
  simp only [wallLo,wallHi,orderX,ite_true]
  trivial

theorem westWall :
    (P.fullWall false).path.start = (P.R/2,P.R) ∧
    (P.fullWall false).path.finish = (w 2 P.k,P.R) := by
  rw [(P.fullWall false).start,(P.fullWall false).finish]
  simp only [wallLo,wallHi,orderX,Bool.false_eq_true,ite_false,neg_neg]
  trivial

theorem eastSites {z : Site} (m : (P.fullWall true).path.visits z) :
    P.R/2+w 0 P.k ≤ z.1 ∧ z.1 ≤ P.R ∧ P.R ≤ z.2 ∧ z.2 ≤ P.R+1 ∧
    (z.1 = P.R/2+w 0 P.k ∨ z.1 = P.R → z.2 = P.R) := by
  simpa only [wallLo,wallHi,orderX,ite_true] using (P.fullWall true).sites m

theorem westSites {z : Site} (m : (P.fullWall false).path.visits z) :
    w 2 P.k ≤ z.1 ∧ z.1 ≤ P.R/2 ∧ P.R ≤ z.2 ∧ z.2 ≤ P.R+1 ∧
    (z.1 = w 2 P.k ∨ z.1 = P.R/2 → z.2 = P.R) := by
  have v := (P.fullWall false).sites m
  simp only [wallLo,wallHi,orderX,Bool.false_eq_true,ite_false] at v
  omega

end TriAPX.Patch.Dimensions
