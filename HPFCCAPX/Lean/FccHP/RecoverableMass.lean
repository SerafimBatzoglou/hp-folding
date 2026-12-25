module

public import FccHP.GradeIndex

/-! At a threshold of sufficient mass, the global error budget
is strictly smaller than the recovery allowance for that threshold. -/
@[expose] public section
namespace FccHP.Graded
open Seven Coding Alphabet Tripartite
variable {r e P g j R T D h m a b k n : ℕ} {w : Word} {f : Fold w}

theorem strict_mass {C : ℕ} (lg : 0 < g) (margin : 4*C < r)
    (loss : r^(1+e)*j ≤ g) (mass : g ≤ 4*r^e*m) : C*j < m := by
  by_cases h : j = 0
  · subst j
    rw [Nat.mul_zero]
    by_contra z
    rw [show m = 0 by omega,Nat.mul_zero] at mass
    omega
  have y := Nat.pow_pos (show 0 < r by omega) (n := e)
  apply Nat.lt_of_mul_lt_mul_left (a := 4*r^e)
  calc
    _ = 4*C*(r^e*j) := by ring
    _ < r*(r^e*j) := Nat.mul_lt_mul_of_pos_right margin (Nat.mul_pos y (by omega))
    _ = r^(1+e)*j := by rw [pow_add,pow_one,mul_assoc]
    _ ≤ _ := loss.trans mass

end FccHP.Graded

namespace FccHP.Tripartite
open Graded Coding Seven
variable {n g D r C J : ℕ}

theorem recoverable_word (G : Tripartite (Fin n) g) (big : Large r)
    (lg : 2^(2*r) ≤ g) (copies : Copies Finset.univ G.vertex D) (bound : D ≤ 36)
    (margin : 4*C < r) (ok : ∀ i < J, r^exponent (i+1) ≤ 2^r) :
    let code := Tape.encode big n
    let w := (G.family code).word big.bits_pos
    w.length ≤ wordCoeff r * (n+g+1)^2 ∧
    ∀ f : Fold w,
      let result := G.decode code big.bits_pos f.coord
      G.Packing result ∧
      ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
        ∀ i < J, ∀ c, G.Packing c → r^exponent (i+1)*(g-c.size) ≤ 4*g →
          ∀ m, g ≤ 4*r^exponent i*m → C*(g-result.size) < m := by
  obtain ⟨_,_,length,dec⟩ := G.graded_word big lg copies bound
  have hg : 0 < g := (Nat.pow_pos (by decide : 0 < 2)).trans_le lg
  refine ⟨length,?_⟩
  intro f
  refine ⟨(dec f).1,?_⟩
  intro a b app ratio i hi c pc j m mass
  exact strict_mass hg margin ((dec f).2 a b app ratio (exponent i) (ok i hi) c pc j) mass

end FccHP.Tripartite
