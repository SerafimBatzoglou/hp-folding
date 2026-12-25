module
public import TriAPX.SingleStrip

/-! Explicit HP words, unrestricted attaining folds, and exact scores
for a family of long-tailed strips of arbitrary positive label. -/
@[expose] public section
namespace TriAPX.Strip
open Finset

def pair (j : ℕ) (pos : 0 < j) : Triples (Unit × Bool) where
  s := 8*j+15
  pos x := if x.2 then 4*j+9 else 0
  tag _ := j
  positive _ := pos
  stop x := by split <;> omega
  apart := by
    rintro ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩ ne
    cases a <;> cases b <;> simp at ne ⊢

def solution (j : ℕ) (pos : 0 < j) : Fold (pair j pos).word where
  pos i := whole j ((i.val : ℤ)-(pair j pos).offset ((),false))
  avoid := by
    intro i k e
    have h := whole_simple (show 0 ≤ (j : ℤ) by omega) e
    exact Fin.ext (by omega)
  step := by
    intro i k e
    rw [show (k.val : ℤ)-(pair j pos).offset ((),false) =
      (i.val : ℤ)-(pair j pos).offset ((),false)+1 by omega]
    exact whole_edge (by omega) _

theorem same (j : ℕ) (pos : 0 < j) : (pair j pos).Paired := fun _ => rfl

def visits (j : ℕ) (pos : 0 < j) : (pair j pos).Visits (solution j pos) univ where
  place _ := id
  unique _ _ := Function.injective_id
  step _ _ _ _ h := h
  rev _ _ := false
  trace := by
    rintro ⟨⟩ _ t i a b
    change i ≤ steps j at b
    change whole j ((((pair j pos).offset ((),t)+i.toNat : ℕ) : ℤ)-
      (pair j pos).offset ((),false)) = walk j t false i
    cases t
    · rw [show ((((pair j pos).offset ((),false)+i.toNat : ℕ) : ℤ)-
        (pair j pos).offset ((),false)) = i by omega,whole,ite_eq_right (by omega),ite_eq_left b]
      rfl
    have e := (pair j pos).offset_eq ((),true)
    have g := (pair j pos).offset_eq ((),false)
    change (pair j pos).offset ((),true)+1 = (pair j pos).spelling.pad+(4*j+9) at e
    change (pair j pos).offset ((),false)+1 = (pair j pos).spelling.pad+0 at g
    rw [show ((((pair j pos).offset ((),true)+i.toNat : ℕ) : ℤ)-
      (pair j pos).offset ((),false)) = steps j+1+i by unfold steps; omega]
    unfold whole
    split_ifs <;> try omega
    rw [show steps j+1+i-steps j-1 = i by omega]
    rfl

theorem exact_score (j : ℕ) (pos : 0 < j) : (solution j pos).score = 8*j+9 ∧ optimum (pair j pos).word = 8*j+9 := by
  have e := (pair j pos).saturated (same j pos) ((visits j pos).strips (same j pos))
  rw [(pair j pos).full_value (same j pos)] at e
  simpa [Triples.pairLabel,pair] using e

end TriAPX.Strip
