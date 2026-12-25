module

public import HP3D.DepthBand

/-! Pair and triple base cases and an induction for the unperforated part of a variable-depth row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


variable {n : ℕ} {l h : ℕ → ℕ}

theorem two (x z : ℤ) (v : l 0 < h 0) (w : l 1 < h 1)
    (a : l 1 ≤ l 0) (b : l 0 ≤ l 1+1) : Traversal x z 2 l h := by
  have p := Tiles.pair x z (l 0) (l 1) (Nat.sub_pos_of_lt v) (Nat.sub_pos_of_lt w)
    (by omega)
  rw [show (l 0:ℤ)+↑(h 0-l 0)=h 0 by omega,show (l 1:ℤ)+↑(h 1-l 1)=h 1 by omega] at p
  unfold Traversal
  rw [show 2=(1:ℕ)+1 by rfl,band_append x z 1 1 l h,band_one,band_one]
  simpa [sum_range_succ,show x+2-1=x+1 by omega] using p

theorem three (x z : ℤ) (v : 0<h 0) (w : 0<h 1) (u : 0<h 2) (a : h 1 ≤ h 2+1) :
    Traversal x z 3 (fun _ => 0) h := by
  have p := Tiles.triple x z 0 v w u a
  have y : band x z 3 (fun _ => 0) h =
      post x z 0 (h 0) ∪ (post (x+1) z 0 (h 1) ∪ post (x+2) z 0 (h 2)) := by
    rw [band_append x z 1 2,band_one,band_append (x+↑(1:ℕ)) z 1 1,band_one,band_one]
    simp [show x+1+1=x+2 by omega]
  rw [Traversal,y]
  simpa [sum_range_succ,show x+3-1=x+2 by omega] using p

theorem plain (x z : ℤ) (u : 2 ≤ n) (v : ∀ i < n, 0 < h i)
    (d : ∀ i, 0 < i → i+1<n → h i ≤ h (i+1)+1)
    (g : ∀ i, 0 < i → i+2<n → h (i+1) ≤ h i) :
    Traversal x z n (fun _ => 0) h := by
  induction n using Nat.strong_induction_on generalizing x h with
  | ind n ih =>
    by_cases e : n=2
    · subst n
      exact two _ _ (v 0 (by decide)) (v 1 (by decide)) le_rfl (by decide)
    by_cases f : n=3
    · subst n
      exact three _ _ (v 0 (by decide)) (v 1 (by decide)) (v 2 (by decide))
        (d 1 (by decide) (by decide))
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
    have p := two (l:=fun _ => 0) x z (v 0 (by omega)) (v 1 (by omega)) le_rfl (by decide)
    exact p.concat (ih s (by omega) (x+↑(2:ℕ)) (by omega)
      (fun i a => v (2+i) (by omega)) (fun i _ a => d (2+i) (by omega) (by omega))
      (fun i _ a => g (2+i) (by omega) (by omega))) (by omega)
      (g 1 (by decide) (by omega)) (d 1 (by decide) (by omega))

end HP3D.Profile.Runs.Depth
