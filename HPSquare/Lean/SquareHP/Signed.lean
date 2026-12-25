module

public import SquareHP.Distinct

/-! A permutation matching all four signed squares to the actual
    activation cells, retaining their slice estimates for the corner test. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan.Cluster
open Quadrant
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {l j : ℕ} {h : Program.Block l} (C : P.Cluster f low h j)

structure Placement (D : Signs → Box) (e : Signs ≃ Signs) : Prop where
  room : ∀ a, (C.cell a).Room (D a) (l+(activeRow a).val) (P.z l j) P.allowance
  slices : ∀ a, Scan.Budget (C.cell a).value (C.cell a).contour (D a) (P.cut l j)
  filled : ∀ a, (D a).Filled (C.cell a).region (P.z l j) (P.cut l j)
  sign : ∀ a, Assigned (D a) (P.origin f l j) (P.z l j) (P.cut l j) (e a)

theorem placement (scale : P.Scaled) : ∃ D e, C.Placement D e := by
  choose D R S F N using fun a =>
    (C.trigger a).placed scale (activeOff a) (activeChoice a)
  obtain ⟨p,_,w⟩ := scale.active_bounds h C.valid
  obtain ⟨e,E⟩ := permutation p w C.pair F N
  exact ⟨D,e,R,S,F,E⟩

theorem four (scale : P.Scaled) : Four C.region (P.origin f l j) (P.z l j) (P.cut l j) := by
  obtain ⟨D,e,U⟩ := C.placement scale
  exact covers e U.filled U.sign

namespace Placement
variable {C} {D : Signs → Box} {e : Signs ≃ Signs} (U : C.Placement D e)
include U

theorem clear (a : Signs) {p : Site}
    (sq : Square (e a) (P.origin f l j) (P.z l j) (P.cut l j) p) :
    p ∉ (C.cell a).rim ∧ Flux.Clear (C.cell a).value p ∧ p ∈ (C.cell a).region :=
  (C.cell a).trimmed (U.slices a) ((U.sign a).square _ sq)

theorem narrow (a : Signs) {p : Site} (mem : p ∈ (C.cell a).region) :
    -6*P.cut l j ≤ oriented (e a).1 (p.1-(P.origin f l j).1) ∧
    -6*P.cut l j ≤ oriented (e a).2 (p.2-(P.origin f l j).2) := by
  apply (U.sign a).narrow
  have := (U.room a).contains mem
  simp only [Finset.mem_coe,Box.faces,Finset.mem_product,Finset.mem_Ico] at this
  unfold Box.Has
  omega

end Placement
end SquareHP.Rails.Size.Plan.Cluster
