module

public import CubicHP.WalkCompiler

/-! The amplifier constructed from normalization alone. No walk or alphabet reduction hypothesis remains. -/
@[expose] public section
namespace CubicHP.Amplify

open PortWalk
abbrev Triple := Clause.Assignment 3
def triples := (Numbering.fin 3).fn (Numbering.fin 2)
theorem eight : Fintype.card Triple = 8 := triples.size

/-- Exactly what the single occurrence-normalization stage must supply. -/
structure Normalizer (A : Type) [Fintype A] (D : ℕ) where
  ports : Numbering A
  n : Problem → ℕ
  pos : ∀ P, 0 < n P
  bound : ∀ P, n P ≤ D * P.rows
  system : ∀ P, PortWalk.System (Fin (n P)) A Triple
  mixing : ∀ P, (system P).graph.Mixing
  perfect : ∀ P, P.Sat → ∃ x, (system P).base.Valid x
  back : ∀ P, (Fin (n P) → Triple) → P.State
  charge : ∀ P x, P.rate (back P x) ≤ (24*(D:ℚ)^3)*(system P).base.error x

theorem low_rate (P : Problem) (x : P.State) (h : threshold * P.errors x < P.rows) :
    (threshold:ℚ)*P.rate x < 1 := by
  rw [Problem.rate,← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr P.pos),one_mul]
  exact_mod_cast h

theorem contract_rate (P Q : Problem) (x : P.State) (y : Q.State)
    (h : 2*P.rate x ≤ Q.rate y) : 2*P.errors x * Q.rows ≤ Q.errors y * P.rows := by
  rw [Problem.rate,Problem.rate,← mul_div_assoc,
    div_le_div_iff₀ (Nat.cast_pos.mpr P.pos) (Nat.cast_pos.mpr Q.pos)] at h
  exact_mod_cast h

namespace Normalizer
variable {D : ℕ} {A : Type} [Fintype A] [Inhabited A] [DecidableEq A] (N : Normalizer A D)

instance (P : Problem) : NeZero (N.n P) := ⟨(N.pos P).ne'⟩

def step (P : Problem) : Step P where
  out := (N.system P).result (Numbering.fin (N.n P)) N.ports triples (stretch D)
  back y := N.back P ((N.system P).recover (Numbering.fin (N.n P)) N.ports triples (stretch D) y)

def scale := D * (PortWalk.System.rowFactor N.ports triples (stretch D) +
  PortWalk.System.varFactor N.ports triples (stretch D))

theorem complete (P : Problem) (yes : P.Sat) : (N.step P).out.Sat := by
  obtain ⟨x,h⟩ := N.perfect P yes
  exact (N.system P).perfect _ _ _ _ x h

theorem contracts (P : Problem) (y : (N.step P).out.State)
    (few : threshold * (N.step P).out.errors y < (N.step P).out.rows) :
    2*P.errors ((N.step P).back y)*(N.step P).out.rows ≤ (N.step P).out.errors y * P.rows :=
  contract_rate P (N.step P).out _ y
    ((N.system P).sound_compile (Numbering.fin (N.n P)) N.ports triples D (N.mixing P) eight y _
      (N.charge P _) (low_rate (N.step P).out y few))

theorem combined_size (P : Problem) :
    (N.step P).out.rows + (N.step P).out.vars ≤ N.scale * P.rows := by
  simp only [step,PortWalk.System.rows,PortWalk.System.count_vars,← Nat.mul_add,scale]
  refine (Nat.mul_le_mul_right _ (N.bound P)).trans_eq ?_
  rw [Nat.mul_right_comm]

def amplifier : Amplifier threshold N.scale where
  step := N.step
  positive := by decide
  complete := N.complete
  growth P := (Nat.le_add_right _ _).trans (N.combined_size P)
  space P := (Nat.le_add_left _ _).trans (N.combined_size P)
  contracts P _ := N.contracts P

end Normalizer

end CubicHP.Amplify
