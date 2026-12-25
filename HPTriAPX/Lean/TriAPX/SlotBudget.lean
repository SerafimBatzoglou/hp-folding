module
public import TriAPX.BelowSlots

/-! Put each lower route in the direction of the backbone. Verify the
length and coordinate bounds with the actual spacing 10T of Section 4. -/
@[expose] public section
namespace TriAPX.Slots
variable {k i j : ℕ} {T w : ℤ}

def Short.draw (h : Short k i) (pos : 0 < w) :=
  if start k i ≤ finish k i then h.route pos else (h.route pos).reverse

theorem Short.direction (h : Short k i) (pos : 0 < w) :
    (h.draw pos).start = (axis w (arm k (i-1) true),0) ∧
    (h.draw pos).finish = (axis w (arm k i false),0) := by
  have z : (h.route pos).start = (axis w (lo k i),0) ∧
      (h.route pos).finish = (axis w (hi k i),0) :=
    under_ends (mono pos h.ends.1) h.deep
  unfold draw
  unfold lo hi at z
  split
  · rename_i a
    rw [min_eq_left a,max_eq_right a] at z
    exact z
  rename_i a
  have b := (lt_of_not_ge a).le
  rw [min_eq_right b,max_eq_left b] at z
  rw [Route.reverse_start,Route.reverse_finish]
  exact z.symm

theorem Short.sites (h : Short k i) (pos : 0 < w) (z : Site) :
    (h.draw pos).visits z ↔ (h.route pos).visits z := by
  unfold draw
  split
  · rfl
  exact Route.reverse_visits ..

theorem Short.length (h : Short k i) (pos : 0 < w) :
    (h.draw pos).len = depth k i * (w+2) := by
  have e : (h.route pos).len = depth k i * (w+2) := by
    simp only [route,under,depth,axis]
    ring
  unfold draw
  split <;> exact e

def spanBudget (k : ℕ) (T : ℤ) := 1000*T*(8*(k : ℤ)+1)

theorem slot_limit (a : i < 16*k) (p : 1 ≤ T) :
    4*|axis (10*T) i| < spanBudget k T := by
  have s : (i : ℤ) < 16*k := by omega
  have := mul_lt_mul_of_pos_right s (show 0 < T by omega)
  have t := mul_nonneg (show 0 ≤ (i : ℤ) by omega) (show 0 ≤ T by omega)
  have u := mul_nonneg (show 0 ≤ (k : ℤ) by omega) (show 0 ≤ T by omega)
  rw [axis,spanBudget]
  rcases le_total 0 (((i : ℤ)-3)*(10*T)) with h|h
  · rw [abs_of_nonneg h]
    nlinarith
  rw [abs_of_nonpos h]
  nlinarith

theorem Short.budget (h : Short k i) (pos : 0 < 10*T) :
    2*(h.draw pos).len < spanBudget k T := by
  have d : depth k i < 16*(k : ℤ) := by
    have := h.ends
    unfold depth
    omega
  have m := mul_lt_mul_of_pos_right d (show 0 < 10*T+2 by omega)
  have t := mul_le_mul_of_nonneg_left (show 1 ≤ T by omega) (show 0 ≤ (k : ℤ) by omega)
  rw [h.length,spanBudget]
  nlinarith

theorem Short.inside (h : Short k i) (pos : 0 < 10*T) {z : Site}
    (hz : (h.draw pos).visits z) : |z.1| < spanBudget k T ∧ |z.2| < spanBudget k T := by
  obtain ⟨x,y,d,u,_⟩ := under_sites ((h.sites pos z).mp hz)
  have a := slot_limit (h.ends.1.trans h.ends.2) (show 1 ≤ T by omega)
  have b := slot_limit h.ends.2 (show 1 ≤ T by omega)
  have c := h.budget pos
  rw [h.length] at c
  have t := mul_le_mul_of_nonneg_left (show 1 ≤ 10*T+2 by omega) h.deep.le
  rw [mul_one] at t
  simp only [abs_eq_max_neg] at a b ⊢
  omega

def number (k : ℕ) (u : Fin (8*k) × Bool) : Fin (16*k) :=
  ⟨arm k u.1.val u.2,arm_lt u.1.isLt _⟩

theorem permutation (k : ℕ) : Function.Bijective (number k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b e
    obtain ⟨x,y⟩ := arm_inj a.1.isLt b.1.isLt (x := a.2) (y := b.2) (congrArg Fin.val e)
    exact Prod.ext (Fin.ext x) y
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
  omega

theorem gaps (a : 0 < k) (p : 1 ≤ T) :
    axis (10*T) (start k (7*k)) = 0 ∧
    axis (10*T) (finish k (6*k)) = 10*T*(4*k-3 : ℤ) ∧
    axis (10*T) (start k (6*k)) = 10*T*(14*k-4 : ℤ) ∧
    axis (10*T) (finish k (7*k)) = 10*T*(14*k-3 : ℤ) ∧
    0 < axis (10*T) (finish k (6*k)) ∧
    axis (10*T) (finish k (6*k)) < axis (10*T) (start k (6*k)) ∧
    axis (10*T) (start k (6*k)) < axis (10*T) (finish k (7*k)) ∧
    axis (10*T) (finish k (7*k)) < spanBudget k T := by
  obtain ⟨_,_,g,u,l,v⟩ := openings a
  rw [g,u,l,v]
  have h : 0 < 10*T := by omega
  have x := mono (i := 3) (j := 4*k) h (by omega)
  have e : axis (10*T) 3 = 0 := by simp [axis]
  have b := slot_limit (i := 14*k) (by omega : 14*k < 16*k) p
  refine ⟨e,?_,?_,?_,by omega,mono h (by omega),mono h (by omega),?_⟩
  · simp [axis,mul_comm]
  · unfold axis
    rw [Int.natCast_sub (by omega : 1 ≤ 14*k)]
    push_cast
    ring
  · simp [axis,mul_comm]
  rw [abs_eq_max_neg] at b
  omega

end TriAPX.Slots
