module

public import HP3D.DepthSide

/-! One shift assignment simultaneously recovers the predicted quadratic on the two faces and the interface, minus a linear tolerance term. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

theorem earns_mean {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) : ∃ a, expect f ≤ f a := by
  obtain ⟨a,_,g⟩ := exists_max_image univ f univ_nonempty
  exact ⟨a,(expect.mono (g := fun _ => f a) fun i => g i (mem_univ i)).trans
    (expect.const _).le⟩

variable {k s W w n : ℕ} {p : ℕ → ℝ} {δ : ℝ} {r t : Fin n → Row k}

def both (w : ℕ) (r t : Fin n → Row k) (a : Index n → Fin s) :=
  carried w r false a ∪ carried w t true a

theorem joint [NeZero s] (g : ∀ i, Ready p δ W w s (r i)) (h : ∀ i, Ready p δ W w s (t i))
    (v : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (d : 0 ≤ δ) :
    ∃ a : Index n → Fin s,
      rowSum r false (project a false) + rowSum t true (project a true) +
      4*((n-1:ℕ):ℝ)*(strip W w).card*(totalEdges k p - (6*k+7)*δ) ≤
      (volume (both w r t a):ℝ) := by
  let e (a : Index n → Fin s) : ℝ := links (carried w r false a) (carried w t true a)
  obtain ⟨a,b⟩ := earns_mean (fun a => surplus w r false a + surplus w t true a + 2*e a)
  rw [expect.add,expect.add,expect.mul] at b
  have u := side g false v d
  have y := side h true v d
  have c := central_paid g h (v 0) d
  have z : 4*((n-1:ℕ):ℝ)*(strip W w).card*(totalEdges k p - (6*k+7)*δ) ≤
      surplus w r false a + surplus w t true a + 2*e a := by
    unfold totalEdges
    unfold e at b ⊢
    linarith only [u,y,c,b]
  refine ⟨a,?_⟩
  rw [both,volume_union (separate ..)]
  push_cast
  unfold surplus e at z
  linarith only [z]

end

end HP3D.Profile.Runs.Depth
