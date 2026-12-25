module

public import SquareFold.NestedGrant

/-! Difference constraints for the two periodic rows. A cost b encodes
the signed cost b−64. Each inference is a theorem over natural numbers. -/
@[expose] public section
namespace SquareFold.Swing.Arcs.Proof
variable (X Y : ℕ → ℕ) (n : ℕ)

def read (i : ℕ) := if i < n then X i else Y (i-n)
def Le (i j b : ℕ) := read X Y n j + 64 ≤ read X Y n i + b

theorem refl (i : ℕ) : Le X Y n i i 64 := le_rfl

theorem link (i j k b c cost : ℕ) (eq : b+c = cost+64)
    (l : Le X Y n i j b) (r : Le X Y n j k c) : Le X Y n i k cost := by
  unfold Le at *
  omega

theorem branch (i j b c : ℕ) (eq : b+c = 127)
    (l : Le X Y n i j b → False) (r : Le X Y n j i c → False) : False := by
  apply l
  apply le_of_not_gt
  intro bad
  apply r
  unfold Le
  omega

theorem force (i j b c : ℕ) (eq : b+c = 127)
    (r : Le X Y n j i c → False) : Le X Y n i j b := by
  apply le_of_not_gt
  intro bad
  apply r
  unfold Le
  omega

theorem neg (i b : ℕ) (eq : decide (b < 64) = true) (p : Le X Y n i i b) : False := by
  unfold Le at *
  simp only [decide_eq_true_eq] at eq
  omega

theorem cross (i j b c : ℕ) (eq : decide (b+c < 128) = true)
    (l : Le X Y n i j b) (r : Le X Y n j i c) : False := by
  unfold Le at *
  simp only [decide_eq_true_eq] at eq
  omega

def idx (n i : ℕ) (closed : Bool) := (if i < n then i else i-n) + if closed then n else 0
def offset (n a i : ℕ) := if i < n then 0 else a

theorem read_zero (i : ℕ) (h : i < n) (e : Bool) :
    read X Y n (idx n i e) = (if e then Y i else X i) := by
  cases e <;> simp [read,idx,h]

variable (a top : ℕ) (p : Wheel X Y n a top)
include p

theorem read_period (i : ℕ) (h : i < 2*n) (e : Bool) :
    read X Y n (idx n i e) + offset n a i = (if e then Y i else X i) := by
  by_cases lo : i < n
  · rw [read_zero X Y n i lo e]; simp [offset,lo]
  have k : i-n < n := by omega
  have id : idx n i e = idx n (i-n) e := by simp [idx,lo,k]
  rw [id,read_zero X Y n _ k]
  have step := p.period (i-n) k
  rw [Nat.sub_add_cancel (by omega)] at step
  cases e <;> simp [offset,lo,step.1,step.2]

theorem adjacent (i : ℕ) (h : decide (i < n) = true) :
    Le X Y n (idx n i true) (idx n i false) 64 ∧
    Le X Y n (idx n i false) (idx n i true) 65 ∧
    Le X Y n (idx n (i+1) false) (idx n i true) (64 + offset n a (i+1)) := by
  have k := of_decide_eq_true h
  have v := p.adjacent i k
  have t := read_period X Y n a top p (i+1) (by omega) false
  unfold Le
  simp only [read_zero X Y n _ k,Bool.false_eq_true,ite_false,ite_true] at *
  omega

theorem one (i b : ℕ) (e : Bool)
    (ok : decide (i < n ∧ 0 < top ∧ b + offset n a (i+(n-top)) = top+65) = true) :
    Le X Y n (idx n i e) (idx n (i+(n-top)) e) b := by
  have k := of_decide_eq_true ok
  have v := p.one i k.1
  have t := read_period X Y n a top p (i+(n-top)) (by omega) e
  unfold Le
  rw [read_zero X Y n i k.1]
  cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem space (G : ℕ → ℕ → ℕ) (i j k b : ℕ) (L R : Bool)
    (ok : decide (i < j ∧ j < 2*n ∧ b + offset n a i + (if L then 1 else 0) + k +
      (if R then 1 else 0) ≤ 64 + offset n a j) = true)
    (pay : Le X Y n (idx n j R) (idx n i (!L)) b) :
    Space X Y G i j L R k := by
  have h := of_decide_eq_true ok
  have u := read_period X Y n a top p i (by omega) (!L)
  have v := read_period X Y n a top p j (by omega) R
  left
  unfold Le at pay
  cases L <;> cases R <;>
    simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

omit p in
theorem credit (G : ℕ → ℕ → ℕ) (i j k : ℕ) (L R : Bool)
    (ok : decide (k ≤ G i j) = true) : Space X Y G i j L R k :=
  .inr (of_decide_eq_true ok)

omit p in
theorem low (G : ℕ → ℕ → ℕ) (q : NoRoutes X Y G n top)
    (i : ℕ) (d : Bool) (hi : decide (i < n) = true)
    (r : Route X Y G d true i (i+n) (top+1)) : False :=
  q i (of_decide_eq_true hi) d r

omit p in
theorem left (G : ℕ → ℕ → ℕ) (i j l r k s : ℕ) (o : Bool)
    (ok : decide (i < l ∧ l ≤ r ∧ r ≤ j ∧ j+1 = r+k) = true)
    (pay : Space X Y G i l o (s != 0) k) (next : Route X Y G false false l r s) :
    Route X Y G true o i j (k+s) := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true ok
  exact .left a b c d pay next

omit p in
theorem right (G : ℕ → ℕ → ℕ) (i j l r k s : ℕ) (o : Bool)
    (ok : decide (i ≤ l ∧ l ≤ r ∧ r < j ∧ l+1 = i+k) = true)
    (pay : Space X Y G r j (s != 0) o k) (next : Route X Y G true false l r s) :
    Route X Y G false o i j (k+s) := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true ok
  exact .right a b c d pay next

end SquareFold.Swing.Arcs.Proof
