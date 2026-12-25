module

public import FccHP.FormatInput

/-! Exact unrestricted FCC scores on arbitrary pairs of binary lists. -/
@[expose] public section
namespace FccHP.Format
open Verifier Protect Valuation Threshold
variable {X Y : Type} {n t m : ℕ}

def letters (w : Word) : Data := w.map fun c => decide (c = .H)
def word (u : Data) : Word := u.map fun b => if b then .H else .P

theorem word_letters (w : Word) : word (letters w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp_all [word,letters]

theorem letters_word (u : Data) : letters (word u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp_all [word,letters]

theorem letters_length (w : Word) : (letters w).length = w.length := by simp [letters]

def get (n : ℕ) (v : Data) : Option (Bits n) :=
  if e : v.length = n then some fun i => v.get (i.cast e.symm) else none

theorem get_ofFn (f : Bits n) : get n (List.ofFn f) = some f := by
  simp [get]

theorem get_iff (v : Data) (f : Bits n) : get n v = some f ↔ v = List.ofFn f := by
  refine ⟨fun h => ?_,fun h => h.symm ▸ get_ofFn f⟩
  unfold get at h
  split at h
  · rename_i e
    subst n
    cases h
    exact (List.ofFn_get v).symm
  contradiction

def check (u a : Data) : Option ℕ := do
  let f ← get (StepCode.size (word u)) a
  StepCode.verify (word u) f

theorem check_iff (u a : Data) (k : ℕ) : check u a = some k ↔
    ∃ f, a = List.ofFn f ∧ StepCode.verify (word u) f = some k := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,get_iff]

theorem exact_score (u : Data) (k : ℕ) :
    (∃ a, check u a = some k) ↔ ∃ f : Fold (word u), f.score = k := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨_,_,v⟩ := (check_iff u a k).mp h
    obtain ⟨f,_,g⟩ := StepCode.verified v
    exact ⟨f,g⟩
  rintro ⟨f,rfl⟩
  exact ⟨_,(check_iff _ _ _).mpr ⟨_,rfl,StepCode.every f⟩⟩

theorem check_size (u a : Data) (k : ℕ) (h : check u a = some k) :
    a.length = (u.length-1)*4 := by
  obtain ⟨_,rfl,_⟩ := (check_iff u a k).mp h
  rw [List.length_ofFn]
  simp [StepCode.size,word]

end FccHP.Format
