module
public import TriAPX.VerifierTask

/-! Threshold one detects a verifier witness for any positive precision.
The leading bit allows even an empty NP witness. -/
@[expose] public section
namespace TriAPX.Decision.Verifier
open CubicHP.Machine CubicHP.BinarySource
variable {α : Type} {enc : α → Tape} {L : α → Prop} (V : Verifier enc L) (x : α)

theorem hit (v : ℕ) (pv : 0 < v) (y : Candidate) :
    (source V.algorithm (V.input x)).test (v+1) v 1 y = true ↔
    (binary y).length ≤ V.bound.eval (enc x).length + 1 ∧
    0 < (binary y).length ∧ V.run (enc x) (binary y).tail = true := by
  rw [CubicHP.Threshold.Instance.test_iff]
  change (decide ((binary y).length ≤ V.bound.eval (binary (digits (enc x))).length + 1) =
    true ∧ ((v+1)^1*1 ≤ v^1*(if V.accepts (digits (enc x)) y then 2 else 1))) ↔ _
  simp only [accepts,binary_digits,decide_eq_true_eq,pow_one,mul_one,
    Bool.and_eq_true]
  split
  · rename_i h
    exact and_congr_right fun _ => iff_of_true (by omega) h
  rename_i h
  exact and_congr_right fun _ => iff_of_false (by omega) h

theorem threshold (v : ℕ) (pv : 0 < v) :
    L x ↔ ∃ y, (source V.algorithm (V.input x)).test (v+1) v 1 y = true := by
  rw [V.spec]
  constructor
  · rintro ⟨w,h,e⟩
    refine ⟨digits (false :: w),(V.hit x v pv _).mpr ?_⟩
    rw [binary_digits]
    exact ⟨Nat.succ_le_succ h,Nat.zero_lt_succ _,e⟩
  rintro ⟨y,b⟩
  obtain ⟨len,_,ok⟩ := (V.hit x v pv y).mp b
  exact ⟨_,by rw [List.length_tail]; omega,ok⟩

end TriAPX.Decision.Verifier
