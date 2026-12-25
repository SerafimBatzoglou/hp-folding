module
public import TriAPX.WallBook

/-! Word distance to the gate terminal adjacent to a supply anchor.
The near-to-far first terminal becomes the high word index. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) {I : P.anchors.Insert} {C : P.D.Catalog} (U : I.Disks C)

def axis (i : ℕ) := P.R/2 + P.column i

def Linked (i : Fin P.N) (x : C.Id) :=
  (U.first x : ℤ) =
    (I.data.pos ⟨true,⟨i,P.colIndex i.isLt⟩⟩ : ℤ)-1 +
    2*P.stripWidth true i + 10 + (P.T-1) + 10

theorem displacement {i : ℕ} (h : i < P.N) :
    P.anchors.x true i + P.stripWidth true i = P.axis i + P.M-P.port-20 := by
  have t : P.anchors.x true i + P.stripWidth true i = P.R/2 + P.gate i-P.port-20 :=
    P.supplySocket h
  rw [t,gate,axis,add_assoc]

theorem allowanceApproach : 14*P.E + P.port+40 + P.D.error ≤ P.T := by
  have := P.room
  have := P.terminal
  have := P.spacing
  omega

private theorem charge {E T e u w p l a j x s M z : ℤ}
    (size : 4 ≤ w ∧ w ≤ E) (port : 0 < u) (minE : 10 ≤ E) (locale : 10 ≤ e)
    (slack : 14*E + u+40 + e ≤ T)
    (socket : x+w = s+M-u-20)
    (next : l = p-1 + 2*w + 10 + (T-1) + 10)
    (clock : a+l = z) (marker : p+3 ≤ z-j ∧ z-j ≤ p+2*w-5) :
    10*E + |x-(s+M)| + |a-j| + e ≤ 4*T := by
  rw [abs_of_nonpos (show x-(s+M) ≤ 0 by omega),abs_of_nonpos (show a-j ≤ 0 by omega)]
  omega

theorem approach {i : Fin P.N} {x : C.Id} (t : P.Linked U i x) :
    (U.item x).approach (U.wall true) i (P.axis i) P.M P.T P.E P.D.error := by
  intro j h
  have r := U.anchors.read (P.colIndex i.isLt) h
  refine ⟨(U.item x).hi,.inr rfl,?_⟩
  have c : ((U.item x).hi.val : ℤ) + U.first x = U.anchors.zero := by
    exact_mod_cast (U.clock x).2
  apply charge (P.widthBound true i) P.terminal.1 (by have := P.room; omega) P.localMin
    P.allowanceApproach (P.displacement i.isLt) t c
  change (I.data.pos ⟨true,⟨i,P.colIndex i.isLt⟩⟩ : ℤ)+3 ≤ _ ∧ _ ≤
    (I.data.pos ⟨true,⟨i,P.colIndex i.isLt⟩⟩ : ℤ)+4*markLabel P.count true i+3 at r
  unfold stripWidth
  omega

def supplyColumn (F : U.FloorData P.n P.M P.m P.T P.q) (i : Fin P.N) (x : C.Id)
    (large : C.radius x.1 x.2 = P.M) (t : P.Linked U i x) : Column F.plan where
  s := P.axis i
  disk := U.item x
  sized := by
    have h := U.allDisks.sized x.1 x.2
    rw [large] at h
    exact h
  index := i
  hi := P.colIndex i.isLt
  approach := P.approach U t
  zone := F.zone x

end TriAPX.Patch.Dimensions
