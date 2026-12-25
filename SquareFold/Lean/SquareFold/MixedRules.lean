module

public import SquareFold.MixedBounds
public import SquareFold.NestedEdges

/-! Replay mixed interval arguments in the signed difference
format used by the all-double tests. -/
@[expose] public section
namespace SquareFold.Mixed.Proof
open Swing.Arcs.Proof
variable (X Y : ℕ → ℕ) (n a : ℕ) (p : Wheel X Y n a)
include p

theorem read_at (i : ℕ) (h : i < 2*n) (e : Bool) :
    read X Y n (idx n i e) + offset n a i = (if e then Y i else X i) := by
  by_cases lo : i < n
  · rw [read_zero X Y n i lo e]; simp [offset,lo]
  have k : i-n < n := by omega
  have id : idx n i e = idx n (i-n) e := by simp [idx,lo,k]
  rw [id,read_zero X Y n _ k]
  have step := p.period (i-n)
  rw [Nat.sub_add_cancel (by omega)] at step
  cases e <;> simp [offset,lo,step.1,step.2]

theorem seeds (i : ℕ) (ok : decide (i < n ∧ 2 ≤ n) = true) :
    Le X Y n (idx n i true) (idx n i false) 64 ∧
    Le X Y n (idx n i false) (idx n i true) 66 ∧
    Le X Y n (idx n (i+1) false) (idx n i true) (65 + offset n a (i+1)) ∧
    Le X Y n (idx n (i+1) false) (idx n i false) (64 + offset n a (i+1)) ∧
    Le X Y n (idx n (i+1) true) (idx n i true) (64 + offset n a (i+1)) ∧
    Le X Y n (idx n (i+2) false) (idx n i true) (64 + offset n a (i+2)) := by
  have k := of_decide_eq_true ok
  have := p.band i
  have := p.step i
  have := p.overlap i
  have := read_at X Y n a p (i+1) (by omega) false
  have := read_at X Y n a p (i+1) (by omega) true
  have := read_at X Y n a p (i+2) (by omega) false
  unfold Le
  simp only [read_zero X Y n _ k.1,Bool.false_eq_true,ite_false,ite_true] at *
  omega

theorem space (i j k b : ℕ)
    (ok : decide (i < j ∧ j < 2*n ∧ b + offset n a i + k ≤ 64 + offset n a j) = true)
    (pay : Le X Y n (idx n j false) (idx n i true) b) :
    Y i + k ≤ X j := by
  have h := of_decide_eq_true ok
  have := read_at X Y n a p i (by omega) true
  have := read_at X Y n a p j (by omega) false
  unfold Le at pay
  simp only [Bool.false_eq_true,ite_false,ite_true] at *
  omega

theorem one (t : ℕ) (q : NoRoutes X Y n t) (i j b : ℕ)
    (ok : decide (i < n ∧ i < j ∧ j ≤ i+n ∧ i+n+1 = j+t ∧
      b+offset n a j = t+63) = true) :
    Le X Y n (idx n i true) (idx n j false) b := by
  obtain ⟨hi,l,r,len,eq⟩ := of_decide_eq_true ok
  have h : ¬Y i+t ≤ X j := fun z =>
    q i hi true (.left l le_rfl r len z .done)
  have := read_at X Y n a p j (by omega) false
  unfold Le
  rw [read_zero X Y n _ hi]
  simp only [Bool.false_eq_true,ite_false,ite_true] at *
  omega

omit p in
theorem low (t : ℕ) (q : NoRoutes X Y n t) (i : ℕ) (d : Bool) (hi : decide (i < n) = true)
    (r : Route X Y d i (i+n) t) : False := q i (of_decide_eq_true hi) d r

omit p in
theorem left (i j l r k s : ℕ)
    (ok : decide (i < l ∧ l ≤ r ∧ r ≤ j ∧ j+1 = r+k) = true)
    (pay : Y i + k ≤ X l) (next : Route X Y false l r s) :
    Route X Y true i j (k+s) := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true ok
  exact .left a b c d pay next

omit p in
theorem right (i j l r k s : ℕ)
    (ok : decide (i ≤ l ∧ l ≤ r ∧ r < j ∧ l+1 = i+k) = true)
    (pay : Y r + k ≤ X j) (next : Route X Y true l r s) :
    Route X Y false i j (k+s) := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true ok
  exact .right a b c d pay next

end SquareFold.Mixed.Proof
