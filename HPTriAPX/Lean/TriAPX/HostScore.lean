module
public import TriAPX.DiskPose

/-! The forward score bound for a complete joint path, with arbitrary
substitutions on the released disk intervals. -/
@[expose] public section
namespace TriAPX.DiskLabels.Layout
open Finset Triples
variable {D : DiskLabels} {C : Catalog D} {α : Type} [Fintype α] {L : Layout C α}

/-- Geometry of the realized core, before adding the terminal runs.
No trace is required on an omitted disk interval. -/
structure Drawing (L : Layout C α) where
  path : Route
  outer : L.outer.Traces path univ
  disks : C.Placement
  released : Finset C.Id
  fits : ∀ x, x ∉ released → ∀ t : ℤ, 0 ≤ t → t ≤ (C.text x).s →
    path.atTime ((L.start x : ℤ)+t) = (disks.path x (L.rev x)).atTime t

namespace Drawing
variable (A : L.Drawing)

def scene : L.inlay.Scene A.path A.released where
  outer := A.outer
  part x := A.disks.path x (L.rev x)
  inner x := A.disks.traces x (L.rev x)
  matchAt x g t u v := A.fits x g t u (v.trans_eq (A.disks.length x (L.rev x)))

variable [DecidableEq α]

theorem missed_pairs :
    (Inlay.kept (α := α) (γ := Fin (4*1)) A.released)ᶜ.card = 4*A.released.card := by
  rw [Inlay.omitted,Fintype.card_fin,mul_comm]

theorem loss {f : Fold L.host.word} (agrees : L.host.Agrees A.path f) :
    ceiling L.host.word ≤ f.score + releaseRate D.bound*A.released.card :=
  (A.scene.traces.visits agrees).score L.same L.tags A.missed_pairs.le

theorem optimal {f : Fold L.host.word} (agrees : L.host.Agrees A.path f) (all : A.released = ∅) :
    f.score = ceiling L.host.word ∧ optimum L.host.word = ceiling L.host.word := by
  have t := A.loss agrees
  rw [all,card_empty,mul_zero,add_zero] at t
  have v : optimum L.host.word ≤ ceiling L.host.word := optimum_ceiling L.host.spelling.isolated
  have := f.le_optimum
  omega

theorem approximation {f witness : Fold L.host.word} {a b : ℕ}
    (agrees : L.host.Agrees A.path witness) (near : Approx f a b) :
    b*(ceiling L.host.word-f.score) ≤ b*(releaseRate D.bound*A.released.card) +
      a*ceiling L.host.word :=
  L.host.approx_loss L.same L.tags ((A.scene.traces.visits agrees).strips L.same)
    A.missed_pairs.le near

end Drawing
end TriAPX.DiskLabels.Layout
