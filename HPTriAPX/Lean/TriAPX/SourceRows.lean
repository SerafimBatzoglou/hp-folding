module
public import TriAPX.PacketTruth

/-! From arbitrary ternary Boolean relations to sorted, distinct,
bounded-occurrence clauses. Count every emitted row explicitly. -/
@[expose] public section
namespace TriAPX.Source.Rows
open CubicHP.Amplify CubicHP.Machine.Stack
variable (P : Problem)

def degree := (1+6*(2*Positions.ports)+1)*7
def factor := (CubicHP.Constraint.factor 3 + CubicHP.Constraint.factor 3*3*Positions.ports*2)*7

theorem degreePos : 1 ≤ degree :=
  Nat.mul_pos (Nat.zero_lt_succ _) (by decide)

theorem factorPos : 1 ≤ factor :=
  Nat.mul_pos (Nat.add_pos_left (by decide) _) (by decide)

def count := (Forms.convert P).out.rows*7
def vars := Packet.width (Forms.convert P).out.rows (Forms.convert P).out.vars

def list : Formula (vars P) (count P) := Packet.formula (Forms.reduced P)

theorem positive : 1 ≤ count P := Nat.mul_pos (Forms.convert P).out.pos (by decide)

theorem length : count P = P.rows*factor := by
  let k := CubicHP.Constraint.factor 3
  let d := Positions.ports
  change (P.rows*k + P.rows*k*3*d*2)*7 = P.rows*((k+k*3*d*2)*7)
  ring

theorem order : (list P).Sorted := Packet.sorted (Forms.reduced P)

theorem bounded : (list P).Bounded degree :=
  Packet.degree (Forms.reduced P) (Forms.reduction.2 P).1

def read (a : Assignment (vars P)) : P.State :=
  (Forms.convert P).back (Packet.project (Forms.convert P).out.rows a)

theorem complete (yes : P.Sat) : ∃ a, failures (list P) a = ∅ := by
  obtain ⟨y,g⟩ := (Forms.reduction.2 P).2.1 yes
  exact ⟨_,Packet.complete (Forms.reduced P) y
    (fun i => (passes (Forms.reduced P) y i).mp (g i))⟩

theorem loss (a : Assignment (vars P)) :
    P.errors (read P a) ≤ 2*(failures (list P) a).card := by
  let y : (Forms.convert P).out.State := Packet.project (Forms.convert P).out.rows a
  have eq : (Forms.convert P).out.errors y =
      (CubicHP.Clause.failures (Forms.reduced P) y).card :=
    congrArg Finset.card (counted (Forms.reduced P) y)
  have t := (Forms.reduction.2 P).2.2 y
  rw [eq] at t
  exact t.trans (Nat.mul_le_mul_left 2 (Packet.loss (Forms.reduced P) a))

end TriAPX.Source.Rows
