module

public import FccHP.Stripe

/-! A lower bound on the black degree, including the two ends
of the visit. The kernel checks seven fixed direction sets. -/
@[expose] public section
namespace FccHP.Stack
open Route
variable {w : Word} {f : Fold w} {l a r y z x : ℤ}

theorem size0 : (shape 0 2 1).card = 7 := by decide
theorem size1 : (shape (-1) 2 1).card = 9 := by decide
theorem size2 : (shape (-1) 1 1).card = 11 := by decide
theorem size3 : (shape (-1) 0 1).card = 12 := by decide
theorem size4 : (shape (-1) (-1) 1).card = 11 := by decide
theorem size5 : (shape (-1) (-2) 1).card = 9 := by decide
theorem size6 : (shape (-1) (-2) 0).card = 7 := by decide

def target (l a r x : ℤ) : ℕ :=
  if x = l ∨ x = r then 7 else if x = a then 12 else if x = a-1 ∨ x = a+1 then 11 else 9

theorem Full.point (ok : Full f l a r y z) (lo : l ≤ x) (hi : x ≤ r) :
    target l a r x ≤ f.degree (cart (x,y,z)) := by
  have le := ok.before
  have ge := ok.after
  by_cases c0 : x = l
  · have eq : target l a r x = 7 := by unfold target; split_ifs <;> omega
    rw [eq,← size0]
    apply ok.degree lo hi; intro d; unfold pattern; omega
  by_cases c1 : x = r
  · have eq : target l a r x = 7 := by unfold target; split_ifs <;> omega
    rw [eq,← size6]
    apply ok.degree lo hi; intro d; unfold pattern; omega
  by_cases c2 : x < a-1
  · have eq : target l a r x = 9 := by unfold target; split_ifs <;> omega
    rw [eq,← size1]
    apply ok.degree lo hi; intro d; unfold pattern; omega
  by_cases c3 : x = a-1
  · have eq : target l a r x = 11 := by unfold target; split_ifs <;> omega
    rw [eq,← size2]
    apply ok.degree lo hi; intro d; unfold pattern; omega
  by_cases c4 : x = a
  · have eq : target l a r x = 12 := by unfold target; split_ifs <;> omega
    rw [eq,← size3]
    apply ok.degree lo hi; intro d; unfold pattern; omega
  by_cases c5 : x = a+1
  · have eq : target l a r x = 11 := by unfold target; split_ifs <;> omega
    rw [eq,← size4]
    apply ok.degree lo hi; intro d; unfold pattern; omega
  have eq : target l a r x = 9 := by unfold target; split_ifs <;> omega
  rw [eq,← size5]
  apply ok.degree lo hi; intro d; unfold pattern; omega

end FccHP.Stack
