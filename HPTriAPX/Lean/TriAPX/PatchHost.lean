module
public import TriAPX.PatchLayout

/-! The six guard rows and the two ordinary frames now use one
padded host. The only remaining offset before P-star is the last
bridge and the scheduled incoming leg. -/
@[expose] public section
namespace TriAPX.Patch.Schedule.Space
open Slots Triples
variable {k : ℕ} {D : DiskLabels} {C : D.Catalog} {α : Type} {M : Schedule k}
  {L : DiskLabels.Layout C α} (H : M.Space L) (S : GuardScale k)

abbrev full := H.layout.addFrames S

def placed : M.Placed (H.full S).host where
  I := H.copy.into (H.layout.suffix S) rfl
  forward := rfl
  only z lo hi := by
    obtain ⟨a,rfl⟩ := H.layout.suffixOnly S z lo
    rw [(H.layout.suffix S).tag] at hi
    obtain ⟨b,rfl⟩ := H.select a hi
    exact ⟨b,rfl⟩

variable [Fintype α]

def front : S.Front (H.full S).host := H.layout.front S H.above

theorem offset : (H.placed S).I.lo = (H.layout.suffix S).lo := by
  apply Fin.ext
  simp only [placed,copy,Insert.lo,Insert.into,Overlay.first,Inlay.copy,add_zero]

theorem approach : ((H.placed S).three.P.early.lo.val : ℤ) -
    (H.front S).second.I.hi.val = 2*S.d+M.p := by
  rw [(H.placed S).entry,H.offset]
  have h : ((H.layout.suffix S).lo.val : ℤ) - (H.front S).second.I.hi.val = 2*S.d :=
    H.layout.suffixGap S H.above
  omega

theorem ordered : (H.front S).second.I.hi.val < (H.placed S).three.P.early.lo.val := by
  have := H.approach S
  have : 1 < S.d := S.core.gap
  omega

def roof := (H.front S).roof ((H.placed S).three.last (H.front S) (H.ordered S))

theorem roofBound {β : Type} [Fintype β] {B : Triples β}
    (U : M.Placed B) (F : S.Front B) (ordered : F.second.I.hi.val < U.three.P.early.lo.val)
    (offset : (U.three.P.early.lo.val : ℤ) - F.second.I.hi.val = 2*S.d+M.p)
    (W : S.Window) (entry : (M.p : ℤ) ≤ 2*S.K)
    (rim : 2*(M.X+M.Y₁+M.Y₂-6*S.R) ≤ S.E)
    (swept : (Three.sweep W).path.len+2 ≤ M.G) :
    (F.roof (U.three.last F ordered)).Sized S.E S.R := by
  obtain ⟨x,g,y,z⟩ := U.gaps
  have near : (U.three.P.early.lo.val : ℤ) - F.second.I.hi.val ≤ 4*S.K :=
    offset.le.trans (by have := S.lengths.2.2.2; omega)
  exact U.three.roof W F ordered near (by rw [x,y,z]; exact rim) (by rw [g]; exact swept)

theorem sized (W : S.Window) (entry : (M.p : ℤ) ≤ 2*S.K)
    (rim : 2*(M.X+M.Y₁+M.Y₂-6*S.R) ≤ S.E)
    (swept : (Three.sweep W).path.len+2 ≤ M.G) :
    (H.roof S).Sized S.E S.R :=
  roofBound S (H.placed S) (H.front S) (H.ordered S) (H.approach S) W entry rim swept

def inventory {n N q : ℕ} (ne : 1 ≤ n) (columns : N ≤ 147*n) (rows : q ≤ 47*n+1)
    (bank : k = 200*n) (anchors : Fintype.card α = N+q+2*(100*n))
    (count : ∑ h, C.count h = N+95*n) : (H.full S).host.Inventory n D.bound :=
  H.layout.assembled S ne columns rows bank (by
    rw [Fintype.card_sum,anchors]
    simp only [Id,Fintype.card_prod,Fintype.card_fin]
    omega) count

end TriAPX.Patch.Schedule.Space
