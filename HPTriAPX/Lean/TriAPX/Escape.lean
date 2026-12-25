module
public import TriAPX.ExitOrder

/-! All four local escapes are disjoint, meet the central strip only at
their own sockets, and reach a common line in the required order. -/
@[expose] public section
namespace TriAPX.Exit
open Corner
variable {m : ℤ} {a : 0 ≤ m} {small : Bool} {c d : Corner} {p : Site}

def region (m : ℤ) (small : Bool) (p : Site) : Corner → Prop
  | bl => if small then
      (-3 ≤ p.1 ∧ p.1 ≤ -1 ∧ p.2 = 0) ∨ (p.1 = -3 ∧ 0 ≤ p.2 ∧ p.2 ≤ 4) ∨
      (-3 ≤ p.1 ∧ p.1 ≤ m+5 ∧ p.2 = 4) ∨ (p.1 = m+5 ∧ -2 ≤ p.2 ∧ p.2 ≤ 4)
    else (p.1 = -1 ∧ p.2 = 0) ∨ (p.1 = -2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 0)
  | br => (m+1 ≤ p.1 ∧ p.1 ≤ m+2 ∧ p.2 = 0) ∨ (p.1 = m+2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 0)
  | tl => (-2 ≤ p.1 ∧ p.1 ≤ -1 ∧ p.2 = 1) ∨ (p.1 = -2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3) ∨
      (-2 ≤ p.1 ∧ p.1 ≤ m+4 ∧ p.2 = 3) ∨ (p.1 = m+4 ∧ -2 ≤ p.2 ∧ p.2 ≤ 3)
  | tr => (m+1 ≤ p.1 ∧ p.1 ≤ m+3 ∧ p.2 = 1) ∨ (p.1 = m+3 ∧ -2 ≤ p.2 ∧ p.2 ≤ 1)

theorem zone (h : (escape m a small c).visits p) : region m small p c := by
  cases c <;> simp only [region,escape] at h ⊢
  · split at h <;> rename_i e
    · rw [ite_eq_left e]
      exact over_sites _ _ _ _ h
    rw [ite_eq_right e]
    obtain ⟨i,l,r,rfl⟩ := h
    simp only [direct] at r ⊢
    split <;> simp
    omega
  · exact elbow_sites _ _ h
  · exact over_sites _ _ _ _ h
  exact elbow_sites _ _ h

theorem separated (h : (escape m a small c).visits p) (g : (escape m a small d).visits p) : c = d := by
  have u := zone h
  have v := zone g
  cases c <;> cases d <;> first | rfl | (cases small <;> simp [region] at u v <;> omega)

theorem box (h : (escape m a small c).visits p) :
    -3 ≤ p.1 ∧ p.1 ≤ m+5 ∧ -2 ≤ p.2 ∧ p.2 ≤ 4 ∧ (p.2 = -2 → p.1 = exitX m small c) := by
  have u := zone h
  cases c <;> cases small <;> simp [region,exitX] at u ⊢ <;> omega

theorem leaves (h : (escape m a small c).visits p)
    (l : -1 ≤ p.1) (r : p.1 ≤ m+1) (b : -1 ≤ p.2) (t : p.2 ≤ 2) : p = base m c := by
  have u := zone h
  cases c <;> cases small <;> simp [region,base,Prod.ext_iff] at u ⊢ <;> omega

theorem length (m : ℤ) (a : 0 ≤ m) (small : Bool) (c : Corner) :
    (escape m a small c).len ≤ m+20 := by
  cases c <;> cases small <;> simp [escape,direct,over,elbow] <;> omega

end TriAPX.Exit
