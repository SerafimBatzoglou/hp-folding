module

public import CubicHP.StackTowerRepeat

/-! Identify the two loops with Chart.power and the homogeneous change of coordinates. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open Tower QuadraticAlgebra
open scoped Tower.Chart
variable {F : Type} [Field F] {n d : ℕ} {T : Chart F n} {enc : F → Tape}

theorem inverse_power {c : F} (e : Encodes d c enc) (z : F) (i : ℕ) :
    enc (z/c^i) = rounds unshift d (enc z) i := by
  induction i with
  | zero => simp [rounds]
  | succ i ih =>
    rw [pow_succ,div_mul_eq_div_div,div_eq_mul_inv (z / c^i),mul_comm,e.inverse,ih,rounds]

theorem power_bits (e : Encodes d T.x (pack T enc)) (z : T.E) (i : ℕ) :
    pack T enc (T.power z i) = rounds squareBits d (pack T enc z) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Chart.power,pow_two,e.mul,ih,rounds,squareBits]

theorem adjusted (p : 0 < n) (e : Encodes d T.x (pack T enc)) (z : Next T.x) :
    pack T enc (T.adjust z).re ++ pack T enc (T.adjust z).im =
      rounds unshift (d+1) (pack (T.double p) enc z) (n-1) := by
  rw [← halves T enc p]
  exact inverse_power (doubleLaw p e) z _

variable {U R : Type} {k : U → R} {x : U → Tape} {i j m : U → ℕ}

theorem powerFast {z : ∀ u, (extChart (i u) (j u)).E}
    (a : Count k x i) (b : Count k x j) (c : Count k x m)
    (v : Fast k x (fun u => extBits (i u) (j u) (z u))) :
    Fast k x (fun u => extBits (i u) (j u)
      ((extChart (i u) (j u)).power (z u) (m u))) := by
  apply (squareOp.repeatFast (a.add b) c v (fun u => (extension_law _ _).size (z u))).congr
  intro u
  exact (power_bits (extension_law (i u) (j u)) (z u) (m u)).symm

end CubicHP.Machine.Stack.BinaryTower
