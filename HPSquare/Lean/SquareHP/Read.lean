module

public import SquareHP.Frame

/-! Read the face on either side of a backbone edge. Count a right reading
    with reversed sign, to keep the same formulas on both pages. -/
@[expose] public section
namespace SquareHP
open Flux
variable {w : Word}

/-- Oriented membership of step t in the backbone interval from i to j. -/
def probe (t : ℕ) (i j : HPos w) : ℤ :=
  (if i.val.val ≤ t then 1 else 0) - (if j.val.val ≤ t then 1 else 0)

theorem probe_swap (t : ℕ) (i j : HPos w) : probe t j i = -probe t i j := by
  unfold probe
  omega

theorem probe_ne (t : ℕ) (i j : HPos w) :
    probe t i j ≠ 0 ↔ min i.val.val j.val.val ≤ t ∧ t < max i.val.val j.val.val := by
  unfold probe
  split_ifs <;> omega

namespace Fold
variable (f : Fold w) {i j : HPos w} {t : ℕ}

def sample (b : Bool) (F : Site → ℤ) (t : ℕ) := if b then f.lhs F t else -f.rhs F t

theorem readings (tail : Tailed w) (m : f.graph.Adj i j) (ht : t+1 < w.length) (b : Bool) :
    f.sample b (f.winding i.val j.val) t =
      if f.page i.val j.val = b then probe t i j else 0 := by
  have left := f.left_oriented tail m ht
  change f.lhs _ _ = if f.page i.val j.val then probe t i j else 0 at left
  have e := f.winding_along m (r := ⟨t,by omega⟩) (t := ⟨t+1,ht⟩) rfl
  rw [← f.at_index, ← f.at_index] at e
  change f.lhs (f.winding i.val j.val) t - f.rhs (f.winding i.val j.val) t =
    (if t < j.val.val then 1 else 0) - (if t < i.val.val then 1 else 0) at e
  cases b
  · unfold sample
    cases h : f.page i.val j.val <;> simp only [h,Bool.false_eq_true,↓reduceIte,
      Bool.true_eq_false,probe] at left ⊢ <;> split_ifs at * <;> omega
  · exact left

variable {p q : ℕ → HPos w} {l h : ℕ}

theorem strip_read (tail : Tailed w) (a : f.linked p l h) (ht : t+1 < w.length) (b : Bool) :
    f.sample b (f.strip p l h) t =
      ∑ r ∈ Finset.Ico l h, if f.page (p r).val (p (r+1)).val = b then
        probe t (p r) (p (r+1)) else 0 := by
  have eq : f.sample b (f.strip p l h) t =
      ∑ r ∈ Finset.Ico l h, f.sample b (f.winding (p r).val (p (r+1)).val) t := by
    cases b <;> simp [sample,lhs,rhs,strip,Finset.sum_neg_distrib]
  rw [eq]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨u,v⟩ := Finset.mem_Ico.mp hr
  exact f.readings tail (a r u v) ht b

structure Paired (p q : ℕ → HPos w) (l h : ℕ) : Prop where
  first : f.linked p l h
  second : f.linked q l h
  pages : ∀ r, l ≤ r → r < h →
    f.page (p r).val (p (r+1)).val = f.page (q r).val (q (r+1)).val
  flip : ∀ r, l ≤ r → r+1 < h →
    (!f.page (p r).val (p (r+1)).val) = f.page (p (r+1)).val (p (r+2)).val

namespace Paired
variable {f} (a : f.Paired p q l h)
include a

theorem read (tail : Tailed w) (ht : t+1 < w.length) (b : Bool) :
    f.sample b (f.field p q l h) t =
      ∑ r ∈ Finset.Ico l h, if f.page (p r).val (p (r+1)).val = b then
        probe t (p r) (q r) - probe t (p (r+1)) (q (r+1)) else 0 := by
  have eq : f.sample b (f.field p q l h) t =
      f.sample b (f.strip p l h) t - f.sample b (f.strip q l h) t := by
    cases b <;> simp only [sample,lhs,rhs,field,Bool.false_eq_true,↓reduceIte]
    omega
  rw [eq, f.strip_read tail a.first ht, f.strip_read tail a.second ht,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r m
  obtain ⟨u,v⟩ := Finset.mem_Ico.mp m
  rw [← a.pages r u v]
  unfold probe
  split <;> omega

theorem blank (tail : Tailed w) (ht : t+1 < w.length) (b : Bool)
    (out : ∀ r, l ≤ r → r ≤ h → probe t (p r) (q r) = 0) :
    f.sample b (f.field p q l h) t = 0 := by
  rw [a.read tail ht]
  apply Finset.sum_eq_zero
  intro r m
  obtain ⟨u,v⟩ := Finset.mem_Ico.mp m
  simp [out r u v.le,out (r+1) (by omega) (by omega)]

/-- An interval on one physical row can contribute only in the two bands
    touching it. The formula includes the bottom and top boundary rows. -/
theorem isolated (tail : Tailed w) (ht : t+1 < w.length) (b : Bool)
    {m : ℕ} (lm : l ≤ m) (mh : m ≤ h)
    (out : ∀ r, l ≤ r → r ≤ h → r ≠ m → probe t (p r) (q r) = 0) :
    f.sample b (f.field p q l h) t =
      (if m < h ∧ f.page (p m).val (p (m+1)).val = b then probe t (p m) (q m) else 0) -
      (if l < m ∧ f.page (p (m-1)).val (p m).val = b then probe t (p m) (q m) else 0) := by
  let C (r : ℕ) := f.page (p r).val (p (r+1)).val
  let P (r : ℕ) := probe t (p r) (q r)
  have splitSum :
      f.sample b (f.field p q l h) t =
      (∑ r ∈ Finset.Ico l h, if C r = b then P r else 0) -
      (∑ r ∈ Finset.Ico l h, if C r = b then P (r+1) else 0) := by
    rw [a.read tail ht, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [C,P]
    split <;> omega
  rw [splitSum]
  congr 1
  · by_cases yes : m < h
    · rw [Finset.sum_eq_single_of_mem m (Finset.mem_Ico.mpr ⟨lm,yes⟩)]
      · simp [yes,C,P]
      intro r hr ne
      obtain ⟨u,v⟩ := Finset.mem_Ico.mp hr
      simp [P,out r u v.le ne]
    · rw [Finset.sum_eq_zero]
      · simp [yes]
      intro r hr
      obtain ⟨u,v⟩ := Finset.mem_Ico.mp hr
      simp [P,out r u v.le (by omega)]
  · by_cases yes : l < m
    · rw [Finset.sum_eq_single_of_mem (m-1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)]
      · simp [yes,C,P,Nat.sub_add_cancel (show 1 ≤ m by omega)]
      intro r hr ne
      obtain ⟨u,v⟩ := Finset.mem_Ico.mp hr
      simp [P,out (r+1) (by omega) (by omega) (by omega)]
    · rw [Finset.sum_eq_zero]
      · simp [yes]
      intro r hr
      obtain ⟨u,v⟩ := Finset.mem_Ico.mp hr
      simp [P,out (r+1) (by omega) (by omega) (by omega)]

theorem middle (tail : Tailed w) (ht : t+1 < w.length)
    {m : ℕ} (lm : l < m) (mh : m < h)
    (out : ∀ r, l ≤ r → r ≤ h → r ≠ m → probe t (p r) (q r) = 0) :
    f.lhs (f.field p q l h) t =
      if f.page (p m).val (p (m+1)).val then probe t (p m) (q m) else -probe t (p m) (q m) := by
  have fl := a.flip (m-1) (by omega) (by omega)
  rw [show m-1+1 = m by omega,show m-1+2 = m+1 by omega] at fl
  change f.sample true (f.field p q l h) t = _
  rw [a.isolated tail ht true lm.le mh.le out, ← fl]
  cases f.page (p (m-1)).val (p m).val <;> simp [lm,mh]

end Paired
end Fold
end SquareHP
