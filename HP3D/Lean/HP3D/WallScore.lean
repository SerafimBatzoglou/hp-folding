module

public import HP3D.Wall

/-! The first broad sheet inequality uses only in-row borrowed
slots and two-gap repairs. It does not yet take transverse spares. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid Finset

def middle (t : ℕ × ℕ × ℕ) := site (pt (t.1+1) t.2.1 (t.2.2+1))

theorem middle_inj : Function.Injective middle := by
  rintro ⟨i,j,k⟩ ⟨u,v,w⟩ h
  have g := site_injective h
  have a := congrFun g 0
  have b := congrFun g 1
  have c := congrFun g 2
  simp only [px,py,pz] at a b c
  simp only [Prod.mk.injEq]; omega

def middleSet (w n : ℕ) :=
  (range (w-1) ×ˢ (range 2 ×ˢ range (n-1))).image middle

theorem middle_count (w n : ℕ) : (middleSet w n).card = (w-1)*(2*(n-1)) := by
  rw [middleSet,card_image_of_injective _ middle_inj]
  simp

theorem interior {w n : ℕ} {p : Site} (h : p ∈ middleSet w n) :
    p ∈ wall w 0 n ∧ 9 ≤ (FccHP.star p ∩ wall w 0 n).card := by
  obtain ⟨⟨i,j,k⟩,t,rfl⟩ := mem_image.mp h
  simp only [mem_product,mem_range] at t
  unfold middle
  rw [wall_mem]
  constructor
  · simp only [px,py,pz]; omega
  apply inner_degree <;> simp only [px,py,pz] <;> omega

theorem wall_min (w n : ℕ) :
    9*(2*(w+1)*(n+1)) ≤ volume (wall w 0 n) + 36*((w+1)+(n+1)) := by
  have u : 9*((w-1)*(2*(n-1))) ≤ volume (wall w 0 n) := by
    rw [← middle_count, mul_comm]
    calc
      _ = ∑ _p ∈ middleSet w n, 9 := by simp
      _ ≤ ∑ p ∈ middleSet w n, (FccHP.star p ∩ wall w 0 n).card :=
        sum_le_sum fun _ h => (interior h).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ h => (interior h).1)
        (fun _ _ _ => Nat.zero_le _)
  have q := Nat.mul_le_mul (show w+1 ≤ w-1+2 by omega) (show n+1 ≤ n-1+2 by omega)
  rw [Nat.add_mul (w-1), Nat.mul_add (w-1), Nat.mul_add 2] at q
  rw [mul_assoc 2 (w+1)]
  rw [← mul_assoc (w-1), mul_comm (w-1) 2, mul_assoc 2] at u
  omega

theorem Series.score {a : Gaps} {m W N : ℕ} (h : Series a m)
    (p : 0 < W) (q : 0 < N) (l : a.length = 2*W*N) :
    7*a.length + 2*positives a ≤
      2*value 4 a + 18*Menu.ones m a.length + 36*(W+N) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  obtain ⟨b,r,v,B,rfl,t,g⟩ := h.stack w n 0 0 (.inl rfl) l
  have e := t.earns r
  unfold credit gain price at e
  have k := remove g fun _ ht => max_degree ht
  have z := wall_min w n
  rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one] at l
  omega

end HP3D.Lower
