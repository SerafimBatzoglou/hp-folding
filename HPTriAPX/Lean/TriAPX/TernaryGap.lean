module
public import TriAPX.SourceRows

/-! A single fixed choice of degree and tolerance works for all
nonempty systems of ternary Boolean predicates. -/
@[expose] public section
namespace TriAPX.Source.Ternary
open CubicHP.Amplify CubicHP.Normalize Patch

def gap : GapParameters where
  d := Rows.degree
  g := Rows.factor*(threshold*2)
  degree := Rows.degreePos
  fraction := Nat.mul_pos Rows.factorPos (Nat.mul_pos amplifier.positive (by decide))

variable (P : Problem)

def stage := amplifier.amplify P
def clauses := Rows.list (stage P).out
def restore (a : Assignment (Rows.vars (stage P).out)) :=
  (stage P).back (Rows.read (stage P).out a)

theorem live : 1 ≤ Rows.count (stage P).out := Rows.positive _
theorem order : (clauses P).Sorted := Rows.order _
theorem degree : (clauses P).Bounded gap.d := Rows.bounded _

theorem complete (h : P.Sat) : ∃ a, failures (clauses P) a = ∅ :=
  Rows.complete (stage P).out (amplifier.perfect P h _)

private theorem cancel {m b r e u : ℕ} (loss : e ≤ 2*u)
    (few : (b*(r*2))*u < m*b) : r*e < m := by
  rw [Nat.mul_comm m b, Nat.mul_assoc b, Nat.mul_assoc r] at few
  exact (Nat.mul_le_mul_left r loss).trans_lt (Nat.lt_of_mul_lt_mul_left few)

theorem recover (a : Assignment (Rows.vars (stage P).out))
    (few : gap.g*(failures (clauses P) a).card < Rows.count (stage P).out) :
    P.accepts (restore P a) := by
  exact exactRecovery P (Rows.read (stage P).out a)
    (cancel (Rows.loss (stage P).out a) (few.trans_eq (Rows.length _)))

theorem far (h : ¬P.Sat) : (clauses P).Far gap.g :=
  fun a => le_of_not_gt (fun g => h ⟨restore P a,recover P a g⟩)

def word := gap.word (clauses P) (live P) (order P)
def decode (f : Fold (word P)) := restore P (gap.decode (clauses P) (live P) (order P) f)

theorem solution (f : Fold (word P)) (h : highScore f gap.K) : P.accepts (decode P f) :=
  recover P _ (gap.transfer (clauses P) (live P) (order P) (degree P) f h)

theorem separation :
    1 < gap.K ∧ Isolated (word P) ∧ 0 < ceiling (word P) ∧
    (P.Sat → optimum (word P) = ceiling (word P)) ∧
    (¬P.Sat → Below (word P) gap.K) := by
  obtain ⟨u,v,_⟩ := gap.shape (clauses P) (live P) (order P)
  exact ⟨gap.large,u,v,fun h => gap.yes _ _ _ (complete P h),
    fun h => gap.no _ _ _ (degree P) (far P h)⟩

theorem decideSat (f : Fold (word P)) (near : Approx f 1 gap.K) :
    highScore f gap.K ↔ P.Sat :=
  ⟨fun h => ⟨decode P f,solution P f h⟩,fun h => high_of_saturation gap.large
    (separation P).2.2.1 ((separation P).2.2.2.1 h) near⟩

end TriAPX.Source.Ternary
