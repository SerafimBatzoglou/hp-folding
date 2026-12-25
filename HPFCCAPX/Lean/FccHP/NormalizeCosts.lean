module

public import FccHP.NormalizeCorrect

/-! Charge failed decoded source constraints and changes to designated copies to the normalized graph. -/
@[expose] public section
namespace FccHP.Normalize
open Expander Mix Power
variable {V X I A : Type} {m n N r D : ℕ}

variable (S : Source V A m N)

variable [DecidableEq V] [DecidableEq A]

def project (M : Menu A) (u : Copy m N → A) := round (owner S) M u

def charge (p : 0 < m) (x : Copy m N) : Fin m :=
  match (idx m N).symm x with
  | .inl (i,_) => i
  | .inr _ => ⟨0,p⟩

variable (M : Menu A) (u : Copy m N → A)

theorem missed (p : 0 < m) :
    (S.graph.bad (project S M u)).card ≤ (failed S u).card + (edits (owner S) M u).card := by
  have h : S.graph.bad (project S M u) ⊆ failed S u ∪ (edits (owner S) M u).image (charge p) := by
    intro i hi
    by_cases q : i ∈ failed S u
    · exact Finset.mem_union_left _ q
    apply Finset.mem_union_right
    by_contra no
    have k (x : Copy m N) (e : charge p x = i) : u x = project S M u (owner S x) := by
      by_contra ne
      exact no (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,e⟩)
    have a := k (head i) (by simp [charge,head])
    have b := k (tail i) (by simp [charge,tail])
    rw [head_owner] at a
    rw [tail_owner] at b
    apply q
    apply Finset.mem_filter.mpr
    rw [a,b]
    exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  exact ((Finset.card_le_card h).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left Finset.card_image_le _)

variable [Fintype V] [Fintype A]

theorem edit_cost :
    (edits (owner S) M u).card ≤ 2*((graph S).bad u).card := by
  have t : ∀ n, Cuts (Mix.global n) :=
    all_cuts (by decide : 1 < Mix.base) sequence_cuts
  exact (rounding (owner S) M u Mix.global t).trans (Nat.mul_le_mul_left 2 (broken_cost S u))

theorem source_cost (p : 0 < m) :
    (S.graph.bad (project S M u)).card ≤ 3*((graph S).bad u).card := by
  have h := missed S M u p
  have q := failed_cost S u
  have r := edit_cost S M u
  omega

end FccHP.Normalize
