module
public import TriAPX.Trial

/-! Integer offsets of the three types of tests of Section 7.
The scale factor on time and offset is 100000 throughout. -/
@[expose] public section
namespace TriAPX

def literalTime (M p : ℤ) (positive : Bool) :=
  if positive then p-25000*M else p+25000*M

def advanceLo (M : ℤ) (k : ℕ) := (8000+8000*(k : ℤ))*M

def advanceTime (M : ℤ) (k : ℕ) :=
  min (196000*M) (max (104000*M) (advanceLo M k + 54000*M))

theorem advance_step (M : ℤ) (k : ℕ) :
    advanceLo M (k+1) = advanceLo M k + 8000*M := by
  unfold advanceLo
  rw [Int.natCast_succ]
  ring

theorem advance_edges (M : ℤ) :
    advanceLo M 0 = 8000*M ∧ advanceLo M 23 = 192000*M := by
  constructor <;> rfl

theorem advance_bounds {M : ℤ} (pos : 0 < M) (k : Fin 23) :
    4000*M ≤ advanceTime M k.val - advanceLo M (k.val+1) ∧
    advanceTime M k.val - advanceLo M k.val ≤ 96000*M := by
  have c : 8000*M ≤ advanceLo M k.val ∧ advanceLo M k.val ≤ 184000*M := by
    unfold advanceLo
    exact ⟨mul_le_mul_of_nonneg_right (by omega) pos.le,mul_le_mul_of_nonneg_right (by omega) pos.le⟩
  rw [advance_step,advanceTime]
  omega

namespace Trial
variable {M m : ℤ} {R : Transit M m} (T : Trial R) {p : ℤ}

theorem range : -100*m ≤ T.gamma ∧ T.gamma ≤ 100000*M+100*m := by
  have := T.gate.horizontal
  unfold gamma
  omega

theorem reliable (short : R.Short) (start : T.lead) (time : T.schedule (-1000*M)) :
    98000*M < T.gamma := by
  have := R.scale
  have := T.range
  by_contra! small
  have t := T.force (h := M) time (by omega : M - (-400*m) ≤ 17000*M)
    (by omega) (by omega) (T.initial start time)
  exact t.not_ge ((R.ends T.atExit).2.trans short)

def holds (positive : Bool) := readBit T.o M T.s = positive

theorem literal {positive : Bool} (time : T.schedule (literalTime M p positive))
    (miss : ¬T.holds positive) (entry : p-8000*M ≤ R.delay T.entry) :
    p+8000*M < R.delay T.exit := by
  have := R.scale
  have q := T.range
  apply T.force time (l := p-8000*M) (by omega) _ _ entry
  all_goals
    unfold gamma at q ⊢
    cases positive <;> simp [holds,readBit,literalTime] at miss ⊢ <;> omega

theorem advance {k : Fin 23} (time : T.schedule (p+advanceTime M k.val))
    (reliable : 98000*M < T.gamma) (entry : p+advanceLo M k.val ≤ R.delay T.entry) :
    p+advanceLo M (k.val+1) < R.delay T.exit := by
  have := R.scale
  have q := T.range
  have v := advance_bounds (by omega : 0 < M) k
  have := advance_step M k.val
  apply T.force time (l := p+advanceLo M k.val) _ _ _ entry <;> omega

end Trial
end TriAPX
