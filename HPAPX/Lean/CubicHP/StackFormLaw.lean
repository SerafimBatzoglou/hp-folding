module

public import CubicHP.StackFormBits

/-! Identify the bit recursion with the original homogeneous chart, including both quadratic arguments. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open Tower QuadraticAlgebra
open scoped Tower.Chart
variable {F : Type} [Field F] {n d : ℕ} {T : Chart F n} {enc : F → Tape}

def Evaluates (i j : ℕ) (T : Chart F n) (enc : F → Tape) : Prop :=
  ∀ z r s, enc (T.form (RingHom.id F) z r s) =
    form i j (pack T enc z) (enc r) (enc s)

theorem evalCast {m i j : ℕ} (e : n = m) (p : Evaluates i j T enc) :
    Evaluates i j (e ▸ T : Chart F m) enc := by
  subst m
  exact p

theorem evalStep {i j : ℕ} {c : F}
    (p : 0 < n) (e : n = 2^j) (b : Encodes i c enc)
    (h : Encodes (i+j) T.x (pack T enc)) (a : Evaluates i j T enc) :
    Evaluates i (j+1) (T.double p) enc := by
  subst n
  intro z r s
  change enc (T.twice (RingHom.id F) z r s) = _
  have q := adjusted p h z
  have split : adjustBits i j (pack (T.double p) enc z) =
      pack T enc (T.adjust z).re ++ pack T enc (T.adjust z).im := q.symm
  have parts' := parts _ _ (pack T enc (T.adjust z).im) (h.size (T.adjust z).re)
  unfold Evaluates at a
  simp only [Chart.twice,form,split,parts'.1,parts'.2,combine,nextR,nextS,squareBits,
    b.add,b.mul,a,pow_two]

variable [DecidableEq F] [CharP F 2] {c : F}

theorem evalTower {i : ℕ} (good : Good c) (p : Encodes i c enc) (j : ℕ) :
    Evaluates i j (Chart.tower good j) enc := by
  induction j with
  | zero =>
    rw [Chart.tower]
    intro z r s
    exact (start_eq (enc := enc) good z).symm
  | succ j ih =>
    rw [Chart.tower]
    exact evalCast _ (evalStep (Nat.two_pow_pos j) rfl p (towerLaw good p j) ih)

theorem evalBits (i j : ℕ) (z : (extChart i j).E) (r s : (ground i).E) :
    groundBits i ((extChart i j).form (RingHom.id _) z r s) =
      form i j (extBits i j z) (groundBits i r) (groundBits i s) :=
  evalTower (ground i).ok (ground_law i) j z r s

end CubicHP.Machine.Stack.BinaryTower
