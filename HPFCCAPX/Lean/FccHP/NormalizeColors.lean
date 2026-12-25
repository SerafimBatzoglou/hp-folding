module

public import FccHP.PowerAmplify

/-! Plurality on a fiber of copies. Every nonwinning color is a small side of its cut. -/
@[expose] public section
namespace FccHP.Normalize
open Expander Mix Power
variable {V X I A : Type} {m n N r D : ℕ}

variable [DecidableEq A] [Fintype X] (M : Menu A) (u : X → A)

def group (a : A) := Finset.univ.filter (fun x => u x = a)

def winner := M.pick (fun a => ((group u a).card : ℚ))

theorem largest (a : A) : (group u a).card ≤ (group u (winner M u)).card :=
  Nat.cast_le (α := ℚ) |>.mp (M.wins (fun i => ((group u i).card : ℚ)) a)

theorem frequency [Fintype A] :
    Fintype.card X ≤ Fintype.card A * (group u (winner M u)).card := by
  have p : ∑ a, (group u a).card = Fintype.card X := by
    unfold group
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  apply p.ge.trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => largest M u i)

def indicator (a : A) (x : X) := decide (u x = a)

theorem small_side (a : A) (h : a ≠ winner M u) :
    (group u a).card ≤ min (color (indicator u a) false).card
      (color (indicator u a) true).card := by
  apply le_min
  · apply (largest M u a).trans
    apply Finset.card_le_card
    intro x hmem
    obtain ⟨m,t⟩ := Finset.mem_filter.mp hmem
    exact Finset.mem_filter.mpr ⟨m,by simp [indicator,t,Ne.symm h]⟩
  apply Finset.card_le_card
  intro x hmem
  obtain ⟨m,t⟩ := Finset.mem_filter.mp hmem
  exact Finset.mem_filter.mpr ⟨m,by simp [indicator,t]⟩

def changed := Finset.univ.filter (fun x => u x ≠ winner M u)

def broken [Fintype I] (P : Equiv.Perm (X × I)) :=
  Finset.univ.filter (fun e => u e.1 ≠ u (P e).1)

end FccHP.Normalize
