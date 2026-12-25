module

public import HP3D.TubePicks

/-! Choose one H per internal run, so only the extreme representatives can be used up in climbs of length at most three. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Long
open Grid Lower FccHP Tube

variable {n k : ℕ} {r : ℕ → ℕ} {w : Gaps}

def Mark (r : ℕ → ℕ) (k : ℕ) (i : ℕ) := ∃ j < k, r j = i

def Reps (w : Gaps) (k : ℕ) (r : ℕ → ℕ) := Picks (Face.Inside w) (Lower.span w) k r

theorem reps (w : Gaps) (k : ℕ) (h : k+1 ≤ positives w) : ∃ r, Reps w k r := by
  induction k generalizing w with
  | zero => exact ⟨fun _ => 0,by simp [Reps,Picks]⟩
  | succ k ih =>
    obtain ⟨a,b,rfl,t⟩ := Face.split_at w 1 (by omega)
    rw [positives_add] at h
    obtain ⟨r,g⟩ := ih b (by omega)
    have := Face.long_enough a
    have := Face.long_enough b
    let u : ℕ → ℕ := fun i => Lower.span a + (if i = 0 then 0 else r (i-1))
    refine ⟨u,?_,?_⟩
    · intro i e
      unfold Face.Inside u
      rw [span_append]
      cases i with
      | zero =>
        simp only [ite_true,add_zero]
        exact ⟨by omega,by omega,by omega,Face.at_cut ..⟩
      | succ i =>
        obtain ⟨_,j,l,m⟩ := g.1 i (by omega)
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
        refine ⟨by omega,by omega,by omega,?_⟩
        rw [seam,Lower.span,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
        exact m
    intro i d
    cases i with
    | zero =>
      have v := (g.1 0 (by omega)).2.1
      simp [u]
      omega
    | succ i =>
      have v := g.2 i (by omega)
      simp only [u,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      omega

theorem spaced (h : Reps w k r) {i j : ℕ} (d : i ≤ j) (e : j < k) :
    r i + 2*(j-i) ≤ r j := by
  induction j, d using Nat.le_induction with
  | base => simp
  | succ j t ih =>
    have := h.2 j e
    specialize ih (by omega)
    omega

theorem Mark.inside (h : Mark r k n) (a : Reps w k r) : Face.Inside w n := by
  obtain ⟨j,l,rfl⟩ := h
  exact (a.1 j l).2

theorem Mark.sparse {i j : ℕ} (a : Reps w k r) (h : Mark r k i) (g : Mark r k j)
    (d : i < j) : i+2 ≤ j := by
  obtain ⟨x,b,rfl⟩ := h
  obtain ⟨y,c,rfl⟩ := g
  rcases le_total y x with e|e
  · have := spaced a e b
    omega
  have := spaced a e c
  have : x ≠ y := by rintro rfl; omega
  omega

end Long

end HP3D.Profile.Runs.Returns
