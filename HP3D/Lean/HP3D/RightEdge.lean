module

public import HP3D.PackedMask

/-! Replace the last d positions by a fixed completion and translate the surviving prefix to the right edge. No assertion of minimal width is needed. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

open Mask

def extend {α : Type} (step : α → α) (x : α) : ℕ → α
  | 0 => x
  | n+1 => step (extend step x n)

def pad {α : Type} (step : α → α) (r : ℕ → α) (d offset j : ℕ) : α :=
  extend step (r (offset + min j (6-d))) (j-(6-d))

def label (e : History.Edge) (j : ℕ) := Scan.read (e.val.1 ⟨j%7,by omega⟩)

def word (e : History.Edge) (b : Bool) (d offset j : ℕ) : Label :=
  let s := pad advance (label e) d offset (index b j % 7)
  if b then s.reverse else s

def columns (b : Bool) (d offset j : ℕ) : Plane :=
  let v := pad Plane.advance planes d offset (index b j % 7)
  if b then v.reverse else v

variable {i : ℕ} {e : History.Edge}

theorem pad_read (h : Encodes planes e i) {d o : ℕ} (l : o ≤ d) (u : d ≤ 6) (j : ℕ) :
    Models i (pad Plane.advance planes d o j) (pad advance (label e) d o j) := by
  unfold pad
  generalize j-(6-d) = n
  induction n with
  | zero =>
    have v : o + min j (6-d) < 7 := by omega
    simp only [extend,label,Nat.mod_eq_of_lt v]
    exact h.2 ⟨_,v⟩
  | succ n ih => exact ih.advance h.1

theorem encoded (h : Encodes planes e i) (b : Bool) {d o : ℕ} (l : o ≤ d) (u : d ≤ 6)
    (j : ℕ) : Models i (columns b d o j) (word e b d o j) := by
  have v := pad_read h l u (index b j % 7)
  cases b
  · exact v
  exact v.reverse

def bits (b : Bool) (k d o : ℕ) :=
  packed (columns b d o) (book k).expr (book k).atPos

def mask (b : Bool) (k d o : ℕ) (a : History.Edge) :=
  (book k).expr.value (word a b d o) (book k).atPos

theorem bit_eq (h : Encodes planes e i) (b : Bool) (k : ℕ) {d o : ℕ} (l : o ≤ d) (u : d ≤ 6) :
    (bits b k d o).testBit i = mask b k d o e :=
  packed_read h.1 (encoded h b l u) _ _

theorem raw (b : Bool) (k : ℕ) :
    mask b k 0 0 = (book k).expr.evaluate b (book k).atPos := by
  funext x
  have v : word x b 0 0 = sample x b := by
    funext j
    have l : index b j % 7 ≤ 6 := by omega
    simp only [word,pad,tsub_zero,min_eq_left l,zero_add,Nat.sub_eq_zero_of_le l,
      extend,label,Nat.mod_mod,sample]
  rw [mask,v]; rfl

theorem translation (a : Gaps) (j d : ℕ) (u : d ≤ 6) (b : Bool) (k : ℕ) :
    mask b k d 0 (History.window a (j+d)) = mask b k d d (History.window a j) := by
  have v : word (History.window a (j+d)) b d 0 = word (History.window a j) b d d := by
    funext t
    have l : d + min (index b t % 7) (6-d) < 7 := by omega
    have q : min (index b t % 7) (6-d) < 7 := by omega
    simp only [word,pad,zero_add,label,History.symbol,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt q,
      Nat.add_assoc]
  rw [mask,v,mask]

def allows (b : Bool) (k d : ℕ) :=
  decide (d ≤ 6) && (bits b k 0 0 == bits b k d 0)

theorem slide (L : Limit) {b : Bool} {k d : ℕ} (v : allows b k d) :
    counts L b k = History.freq L (mask b k d d) := by
  simp only [allows,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  have a : mask b k 0 0 = mask b k d 0 := by
    funext x
    obtain ⟨r,h⟩ := contains x
    rw [← bit_eq h b k le_rfl (by decide),← bit_eq h b k (Nat.zero_le d) v.1,v.2]
  change History.freq L ((book k).expr.evaluate b (book k).atPos) = _
  rw [← raw,a,← History.represents,← History.represents,
    ← L.shift (fun a j => mask b k d 0 (History.window a j)) d]
  exact congrArg L.rate (funext fun w => funext fun j => translation w j d v.1 b k)

end Batch
end Local
end
end HP3D.Profile
