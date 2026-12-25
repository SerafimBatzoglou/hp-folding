module

public import SquareFold.RowBellman

/-! Instantiate the optimizer on the row codes. All-polar and empty
inputs have feasible paths, as does every other input. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP

variable {w : Word}

instance (i j : Idx w) : Decidable (Consecutive i j) := by
  unfold Consecutive
  infer_instance

def good (a : Row w) :=
  decide (∀ i, (a i).below → ¬(a i).here) &&
  decide (∀ i j, (a i).here → (a j).here → (a i).x = (a j).x → i = j) &&
  decide (∀ i j, Consecutive i j → (a i).below → (a j).below ∨ (a j).here) &&
  decide (∀ i j, Consecutive i j → (a i).here → (a j).here →
    (a i).x+1 = (a j).x ∨ (a j).x+1 = (a i).x)

def linked (a b : Row w) :=
  decide (∀ i, (b i).below ↔ (a i).below ∨ (a i).here) &&
  decide (∀ i j, Consecutive i j → (a i).here → (b j).here → (a i).x = (b j).x)

theorem good_iff (a : Row w) : good a ↔ Proper a := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨b,c⟩,d⟩,e⟩ => ⟨b,c,d,e⟩,fun ⟨b,c,d,e⟩ => ⟨⟨⟨b,c⟩,d⟩,e⟩⟩

theorem linked_iff (a b : Row w) : linked a b ↔ Link a b := by
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨c,d⟩ => ⟨c,d⟩,fun ⟨c,d⟩ => ⟨c,d⟩⟩

namespace Code

def graph (w : Word) (K : ℕ) : Network where
  width := size w K
  pos := Nat.pow_pos (pos _)
  first z := good (row w K z) && decide (∀ i, ¬(row w K z i).below ∧ ¬(row w K z i).here)
  last z := decide (∀ i, (row w K z i).below)
  edge z u := good (row w K u) && linked (row w K z) (row w K u)
  weight z u := gain (row w K z) (row w K u)

variable {K : ℕ} {z : ℕ → ℕ}

theorem route_iff : Route w K z ↔
    (graph w K).Valid (side w) z ∧ (graph w K).last (z (side w)) := by
  constructor
  · rintro ⟨b,s,t,g,p⟩
    refine ⟨⟨b,?_,?_⟩,decide_eq_true t⟩
    · exact Bool.and_eq_true_iff.mpr ⟨(good_iff _).mpr (g 0 (by omega)),decide_eq_true s⟩
    intro y f
    exact Bool.and_eq_true_iff.mpr ⟨(good_iff _).mpr (g (y+1) f),(linked_iff _ _).mpr (p y f)⟩
  rintro ⟨⟨b,s,e⟩,l⟩
  have a := Bool.and_eq_true_iff.mp s
  refine ⟨b,of_decide_eq_true a.2,of_decide_eq_true l,?_,?_⟩
  · rintro (_|y) h
    · exact (good_iff _).mp a.1
    exact (good_iff _).mp (Bool.and_eq_true_iff.mp (e y h)).1
  intro y h
  exact (linked_iff _ _).mp (Bool.and_eq_true_iff.mp (e y h)).2

theorem feasible (w : Word) (K : ℕ) : ∃ z, Route w K z := by
  let p : Idx w → Site := fun i => (i.val,0)
  have l : legal w p := by
    constructor
    · intro i j e
      simp [p] at e
      exact Fin.ext e
    intro i j t
    simp only [unit,p]
    omega
  have t : Thin p K := fun _ => ⟨∅,by simp,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨z,h,_⟩ := complete l t
  exact ⟨z,h⟩

def search (w : Word) (K : ℕ) := (graph w K).solve (side w)

theorem search_best (w : Word) (K : ℕ) : Best w K (search w K) := by
  have win (u : ℕ → ℕ) (r : Route w K u) :
      Route w K (search w K) ∧ price (rows w K u) (side w) ≤
        price (rows w K (search w K)) (side w) := by
    obtain ⟨a,b⟩ := route_iff.mp r
    obtain ⟨c,d,e⟩ := Network.optimal a b
    exact ⟨route_iff.mpr ⟨c,d⟩,e⟩
  obtain ⟨z,r⟩ := feasible w K
  exact ⟨(win z r).1,fun u h => (win u h).2⟩

end Code
end SquareFold.Sweep
