module

public import FccHP.SplitNumbering
public import FccHP.ExpanderCut

/-! A cut guarantee on each numbered graph suffices for all formulas. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

open Expander

def coloring (F : Formula v l) (u : Occ l → Bool) (z : Fin v) (i : Fin (Width F z)) :=
  u (label F z i)

theorem color_bound (F : Formula v l) (u : Occ l → Bool) (z : Fin v) (t : Bool) :
    (group F u z t).card ≤ (color (coloring F u z) t).card := by
  have h : group F u z t ⊆ (color (coloring F u z) t).image (label F z) := by
    intro x a
    obtain ⟨m,b⟩ := Finset.mem_filter.mp a
    obtain ⟨i,rfl⟩ := label_exists (Finset.mem_filter.mp m).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩,rfl⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

theorem cut_bound (P : Library D) (F : Formula v l) (u : Occ l → Bool) (z : Fin v) :
    (boundary (P (Width F z)) (coloring F u z)).card ≤ (cut F (wire P F) u z).card := by
  refine Finset.card_le_card_of_injOn (tag F z) ?_ (tag_inj F z).injOn
  intro e h
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,label_name _ _ _⟩
  rw [wire_tag]
  exact (Finset.mem_filter.mp h).2

theorem wire_expands (P : Library D) (h : ∀ n, Cuts (P n)) (F : Formula v l) :
    Expands F (wire P F) := by
  apply from_cuts
  intro u z
  exact (min_le_min (color_bound F u z false) (color_bound F u z true)).trans
    ((h _ _).trans (cut_bound P F u z))

open Coding Graded Seven Tripartite
variable {J K r : ℕ} {vars len : Fin J → ℕ}
  {A : ∀ i, Formula (vars i) (len i)} {R : ∀ i, Wiring (len i) D}

theorem from_library (A : ∀ i, Formula (vars i) (len i)) (hJ : 0 < J)
    (valid : ∀ i, 0 < len i) (P : Library D) (h : ∀ n, Cuts (P n)) (K u : ℕ) :
    Guarantee A (fun i => wire P (A i)) K
      (parameter J (target D K) u) (parameter_ok J (target D K) u).1 :=
  with_expansion hJ valid (fun i => wire_local P (A i)) (fun i => wire_expands P h (A i)) K u

end FccHP.Clause.Split
