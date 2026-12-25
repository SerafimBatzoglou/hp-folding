module

public import FccHP.EffectiveMap

/-! Computable ratio bijection and inverse on every rational above one. There is no polynomial dependence on precision in this statement. -/
@[expose] public section
namespace FccHP.Effective
open Threshold
variable {X : Type} [Primcodable X] {b : ℕ}

def Names (x : Fr) (R : ℚ) := 1 < R ∧ Rep x (R-1)

theorem names_exist (R : ℚ) (h : 1 < R) : ∃ x, Names x R := by
  obtain ⟨a,c,p,e⟩ := Threshold.represent h
  exact ⟨(a,c),h,p,e.symm⟩

theorem names_unique {x : Fr} {R S : ℚ} (p : Names x R) (q : Names x S) : R = S :=
  sub_left_inj.mp (p.2.2.symm.trans q.2.2)

/-- Which finite threshold family the reduction should use when the baseline is insufficient. -/
def plan (b : ℕ) (x : Fr) := find (leftEdge b) x - 1

theorem plan_pr (b : ℕ) : Primrec (plan b) :=
  Primrec.nat_sub.comp (find_pr (left_pr b)) (Primrec.const 1)

theorem plan_eq (h : 2 ≤ b) {x : Fr} {R : ℚ} (p : Names x R) (q : R < b) :
    plan b x = level b h R := by
  have top : R-1 ≤ (src b h).edge 0 := by change R-1 ≤ b; linarith
  have e := (src b h).index (band p.2 (sub_pos.mpr p.1) (left_rep h) top)
  rw [plan,level,e]

def up (b : ℕ) := transform (leftEdge b) (rightEdge b)
def down (b : ℕ) := transform (rightEdge b) (leftEdge b)

theorem up_ok (h : 2 ≤ b) {x : Fr} {R : ℚ} (p : Names x R) :
    Names (up b x) (forward b h R) := by
  refine ⟨above b h p.1,?_⟩
  rw [forward,add_sub_cancel_left]
  exact map_ok (left_rep h) (right_rep b) p.2 (sub_pos.mpr p.1)

theorem down_ok (h : 2 ≤ b) {x : Fr} {R : ℚ} (p : Names x R) :
    Names (down b x) (backward b h R) := by
  refine ⟨below b h p.1,?_⟩
  rw [backward,add_sub_cancel_left]
  exact map_ok (right_rep b) (left_rep h) p.2 (sub_pos.mpr p.1)

theorem effective (h : 2 ≤ b) :
    Primrec (up b) ∧ Primrec (down b) ∧
    ∀ x R, Names x R →
      Names (up b x) (forward b h R) ∧ Names (down b x) (backward b h R) ∧
      Names (down b (up b x)) R ∧ Names (up b (down b x)) R := by
  refine ⟨map_pr (left_pr _) (right_pr _),map_pr (right_pr _) (left_pr _),?_⟩
  intro x R p
  have a := up_ok h p
  have c := down_ok h p
  exact ⟨a,c,by simpa only [forward_back b h p.1] using down_ok h a,
    by simpa only [back_forward b h p.1] using up_ok h c⟩

end FccHP.Effective
