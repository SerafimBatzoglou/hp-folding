module

public import CubicHP.StackPower

/-! Bounded greatest-witness search with a unary counter, including division and remainder. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

def seek (x : U → Tape) (n : U → ℕ) (v : Visit n) :=
  pairBits (x v.1) (unary (v.2.val+1))

abbrev tag (k : U → R) (n : U → ℕ) (v : Visit n) := k v.1

theorem Count.onSeek (a : Count k x m) (n : U → ℕ) :
    Count (tag k n) (seek x n) (fun v => m v.1) :=
  (Fast.first (Fast.refl (tag k n) (seek x n))).trans (a.pull Sigma.fst)

theorem Count.index (k : U → R) (x : U → Tape) (n : U → ℕ) :
    Count (tag k n) (seek x n) (fun v => v.2.val+1) :=
  (Fast.refl _ _).second

theorem Count.greatest (b : Count k x n) (p : U → ℕ → Prop) [∀ u, DecidablePred (p u)]
    (check : Fast (tag k n) (seek x n) (fun v => [decide (p v.1 (v.2.val+1))])) :
    Count k x (fun u => Nat.findGreatest (p u) (n u)) := by
  let y := fun u i => unary (Nat.findGreatest (p u) i)
  apply Fast.fold (a := y) b (Fast.const k x [])
  · exact b.bound.range fun _ _ e => (Nat.findGreatest_le _).trans e
  · have i := (Advance.index k x n y).succ
    have input : Fast (tag k n) (fun v => argument x y v.1 v.2.val) (seek x n) :=
      (Advance.source k x n y).pair i
    apply ((input.trans check).guard i (Advance.state k x n y)).congr
    intro u
    dsimp only [y]
    rw [Nat.findGreatest_succ]
    by_cases h : p u.1 (u.2.val+1) <;> simp only [h,decide_true,decide_false,
      ite_true,ite_false,Bool.false_eq_true]

theorem Count.div (a : Count k x n) (b : Count k x m) (h : ∀ u, 0 < m u) :
    Count k x (fun u => n u / m u) := by
  have t := a.greatest (fun u i => i * m u ≤ n u)
    (((index k x n).mul (b.onSeek n)).le (a.onSeek n))
  apply t.congr
  intro u
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.div_le_self _ _,fun _ => (Nat.le_div_iff_mul_le (h u)).mp le_rfl,?_⟩
  intro i hi _ hle
  exact Nat.not_le_of_gt hi ((Nat.le_div_iff_mul_le (h u)).mpr hle)

theorem Count.modulo (a : Count k x n) (b : Count k x m) (h : ∀ u, 0 < m u) :
    Count k x (fun u => n u % m u) :=
  (a.sub (b.mul (a.div b h))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

end CubicHP.Machine.Stack
