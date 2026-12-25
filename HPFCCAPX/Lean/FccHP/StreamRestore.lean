module

public import FccHP.StreamDelimiter

/-! A polynomial-time final decoding pass for every precision and every supplied fold string. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

open NPComplete.CookLevin

def unpad (a : Data) := Source.unpack (readBits a)

theorem taken (a : Data) : unpad a = a.take (Source.cutoff (readBits a)) := by
  unfold unpad Source.unpack
  rw [show List.ofFn (readBits a) = a from List.ofFn_get _]

theorem cap (a : Data) : Source.cutoff (readBits a) ≤ a.length := by
  by_contra! lt
  obtain ⟨i,v,_⟩ := (Source.below _ _).mp lt
  omega

def delimiter : Spec (fun x => unpad x.2) where
  x := beforeLast
  y := .bit true (.reg 0)
  left := by decide
  right := by decide
  len u a := by simp [taken,length,Nat.min_eq_left (cap a)]
  atBit u a i h := by
    change cell a i = cell (unpad a) i
    rw [taken] at h ⊢
    have t := h.trans_le (List.length_take_le _ _)
    simp [cell,t]

noncomputable def restore : TM0ComputableInPolyTime id id unpad := delimiter.unary

theorem unpad_eq (k : ℕ) (a : Data) (h : a.length = k+1) :
    unpad a = Source.Algorithm.restore k a := by
  have g : unpad a = Source.unpack (readBits a) := rfl
  suffices ∀ t, a.length = t → unpad a =
      match Format.get t a with
      | none => []
      | some w => Source.unpack w from by
    rw [this (k+1) h,Source.Algorithm.restore]
    cases Format.get (k+1) a <;> rfl
  rintro _ rfl
  have v : Format.get a.length a = some (readBits a) := (get_iff _ _).mpr (List.ofFn_get _).symm
  rw [v]; exact g

theorem final_pass {P : Source.Problem} (A : Source.Algorithm P) {R : ℚ} (v : 1 < R)
    (h : P.valid u) (a : Data) :
    unpad (Format.solutionMap A.lower v (A.input u).pack a) = A.solutionMap v u a := by
  apply unpad_eq
  have p : Format.validate (A.input u).pack = some (A.source h) :=
    (Format.validate_iff _ _).mpr rfl
  simp only [Format.solutionMap,p]
  exact Format.Source.recover_length _ _ _ _

end FccHP.Stream
