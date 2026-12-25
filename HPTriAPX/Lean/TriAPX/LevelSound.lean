module
public import TriAPX.LevelAllocation

/-! Simultaneous soundness on the assembled host. The clocks and
catalog order still have to be constructed from the input formulas. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Listing.Times
open Formula
variable {v n : ℕ} {P : Dimensions} {F : Formula v n} {I : P.anchors.Insert}
    {C : P.D.Catalog} {B : P.Listing F C} {U : I.Disks C}
    {disk : Fin P.N → C.Id} {var : Fin v → Fin P.N}
    (h : B.Times U disk var) (Y : U.FloorData P.n P.M P.m P.T P.q) (G : P.Supply U disk)
variable {d : ℕ}

def layout (bound : F.Bounded d) : Y.plan.Layout (varTable U disk var) F P.D.period d :=
  (B.roles U).layout bound (show n ≤ P.n by have := B.rows; omega)
    (h.clause Y G) (h.allocated Y G)

include h G in
theorem sound (bound : F.Bounded d) (f : Fold U.valid.host.word) :
    (failures F (Y.plan.decode (varTable U disk var) f)).card*P.D.period ≤
      (82*(ceiling U.valid.host.word-f.score)*P.D.period + 968*n)*d := by
  have t := Plan.sound (h.layout Y G bound) f
  rw [U.valid.host.loss Triples.Inlay.even f,←Nat.mul_assoc 41 2] at t
  exact t

end TriAPX.Patch.Dimensions.Listing.Times

namespace TriAPX.Patch.Dimensions
variable {v d t : ℕ} {P : Dimensions} {I : P.anchors.Insert} {C : P.D.Catalog}
    {U : I.Disks C} {disk : Fin P.N → C.Id} {var : Fin v → Fin P.N}

theorem simultaneous (Y : U.FloorData P.n P.M P.m P.T P.q) (G : P.Supply U disk)
    {counts : Fin t → ℕ} {F : ∀ i, Formula v (counts i)}
    (B : ∀ i, P.Listing (F i) C) (times : ∀ i, (B i).Times U disk var)
    (bound : ∀ i, (F i).Bounded d) (f : Fold U.valid.host.word) :
    ∃ a : Assignment v, a = Y.plan.decode (varTable U disk var) f ∧
      ∀ i, (failures (F i) a).card*P.D.period ≤
        (82*(ceiling U.valid.host.word-f.score)*P.D.period + 968*counts i)*d :=
  ⟨_,rfl,fun i => (times i).sound Y G (bound i) f⟩

end TriAPX.Patch.Dimensions
