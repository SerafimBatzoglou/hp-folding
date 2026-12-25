module

public import FccHP.TableEvaluation

/-! An endpoint is decoded once, independently of all its incident edges. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

theorem unique_good {f : (A → Bit) → Bit} (h : ∃ i, error f i < 1/32) :
    ∃! i, i ∈ (Finset.univ : Finset A) ∧ error f i < 1/32 := by
  obtain ⟨i,p⟩ := h
  refine ⟨i,⟨Finset.mem_univ _,p⟩,?_⟩
  rintro j ⟨_,q⟩
  exact unique f (by linarith) (by linarith)

def decode (d : A) (f : (A → Bit) → Bit) :=
  if h : ∃ i, error f i < 1/32 then
    Finset.choose (fun i => error f i < 1/32) Finset.univ (unique_good h)
  else d

theorem decode_ok (d : A) {f : (A → Bit) → Bit} (h : Pass f) :
    error f (decode d f) < 1/32 := by
  have e := (unique_near h).exists
  rw [decode,dite_eq_left e]
  exact (Finset.choose_spec _ _ (unique_good e)).2

theorem eval_decode (d i : A) : decode d (fun x : A → Bit => x i) = i := by
  have p := decode_ok d (complete i)
  apply unique (fun x : A → Bit => x i) (by linarith)
  simp [error,err,avg_const]

end FccHP.Table
