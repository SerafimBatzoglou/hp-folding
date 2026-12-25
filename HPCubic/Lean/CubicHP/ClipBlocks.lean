module

public import CubicHP.ShiftCost

/-! Nominal prices of complete blocks. A dummy is needed only if
the incomplete tail would discard a protected double. Everything
beyond the end of the input has the default ordinary tag. -/
@[expose] public section
namespace CubicHP.Ratio.Arm.Clip

def dummy (xs : Tags) : ℕ :=
  if xs.length % 4 = 3 ∧ (read xs (xs.length-1)).guard then 1 else 0

def blocks (xs : Tags) := (xs.length + dummy xs)/4

def four (f : Tag → ℕ) (xs : Tags) (i : ℕ) :=
  f (read xs (4*i)) + f (read xs (4*i+1)) +
    f (read xs (4*i+2)) + f (read xs (4*i+3))

def mass (xs : Tags) (i : ℕ) := four Tag.need xs i
def worth (xs : Tags) (i : ℕ) := four Tag.net xs i

def lock (xs : Tags) (i : ℕ) := (read xs (4*i+2)).guard = true
def light (xs : Tags) (i : ℕ) := mass xs i < 12

variable {xs : Tags} {i l : ℕ}

theorem dummy_le (xs : Tags) : dummy xs ≤ 1 := by unfold dummy; split <;> omega

theorem fit (a : Ready 0 xs) (i : ℕ) : (read xs i).Fits (i%4) := by
  simpa using a.fits i

theorem block_sum (xs : Tags) (f : Tag → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, four f xs i =
      ∑ i ∈ Finset.range (4*n), f (read xs i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.mul_succ]
    simp only [Finset.sum_range_succ,four]
    omega

theorem count_need (xs : Tags) :
    ∑ i ∈ Finset.range (blocks xs), mass xs i ≤ total Tag.need xs := by
  rw [total_sum]
  unfold mass
  rw [block_sum]
  have d := dummy_le xs
  have le : 4*blocks xs ≤ xs.length+1 := by unfold blocks; omega
  have h := Finset.sum_le_sum_of_subset (f := fun i => (read xs i).need) (Finset.range_mono le)
  rw [Finset.sum_range_succ,read_out le_rfl] at h
  exact h

theorem locked_cost (h : lock xs i) : 22 ≤ mass xs i := by
  have := Tag.heavy h
  unfold mass four
  omega

theorem unlocked (h : light xs i) : ¬lock xs i :=
  fun v => (not_le_of_gt h) ((by decide : 12 ≤ 22).trans (locked_cost v))

theorem small (a : Ready 0 xs) (h : light xs i) : worth xs i ≤ 22 := by
  have localBound (j : ℕ) (u : (read xs j).need < 12) :
      (read xs j).net ≤ 2*(read xs j).need :=
    (Nat.sub_le _ _).trans (Tag.light (fit a _) u)
  unfold light mass four at h
  have := localBound (4*i) (by omega)
  have := localBound (4*i+1) (by omega)
  have := localBound (4*i+2) (by omega)
  have := localBound (4*i+3) (by omega)
  unfold worth four
  omega

theorem small_net (a : Ready 0 xs) (v : i%4 ≠ 2) : (read xs i).net ≤ 8 :=
  (Nat.sub_le _ _).trans (Tag.short (fit a i) v)

theorem normal (a : Ready 0 xs) (h : ¬ lock xs i) : worth xs i ≤ 86 := by
  have := small_net (i := 4*i) a (by omega)
  have := small_net (i := 4*i+1) a (by omega)
  have := small_net (i := 4*i+3) a (by omega)
  have z : (read xs (4*i+2)).guard = false := by simpa [lock] using h
  have r : (read xs (4*i+2)).net ≤ 62 :=
    (Nat.sub_le _ _).trans (Tag.unprotected (fit a _) z)
  unfold worth four
  omega

theorem outside (a : Ready 0 xs) (lo : 4*blocks xs ≤ i) (hi : i < xs.length) :
    (read xs i).net ≤ 62 := by
  apply (Nat.sub_le _ _).trans
  apply Tag.unprotected (fit a i)
  by_contra! bad
  have g : (read xs i).guard := by simpa using bad
  have dbl : (read xs i).two := by
    cases h : read xs i <;> simp [h,Tag.guard,Tag.two] at *
  have := Tag.rank (fit a i) dbl
  unfold blocks at lo
  have last : i = xs.length-1 := by omega
  have : dummy xs = 1 := by
    unfold dummy
    rw [← last]
    exact ite_eq_left ⟨by omega,g⟩
  omega

theorem tail (a : Ready 0 xs) :
    total Tag.net xs ≤ (∑ i ∈ Finset.range (blocks xs), worth xs i) + 3*62 := by
  rw [total_sum]
  unfold worth
  rw [block_sum]
  by_cases e : xs.length ≤ 4*blocks xs
  · exact (Finset.sum_le_sum_of_subset (Finset.range_mono e)).trans (by omega)
  let k := 4*blocks xs
  have b : xs.length-k ≤ 3 := by unfold k blocks; omega
  have v : (∑ i ∈ Finset.range (xs.length-k), (read xs (k+i)).net) ≤
      ∑ _i ∈ Finset.range (xs.length-k), 62 := by
    apply Finset.sum_le_sum
    intro j hj
    apply outside a (by unfold k; omega)
    have := Finset.mem_range.mp hj
    omega
  have z := Finset.sum_range_add (fun i => (read xs i).net) k (xs.length-k)
  rw [show k+(xs.length-k) = xs.length by unfold k; omega] at z
  rw [z]
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at v
  change _ ≤ (∑ i ∈ Finset.range k, (read xs i).net) + 3*62
  omega

structure Safe (xs : Tags) (l : ℕ) : Prop where
  ready : Ready 0 xs
  side : Meeting.Side xs.length (total Tag.need xs) l

noncomputable section
open scoped Classical

theorem Safe.room (h : Safe xs l) : 2*l+1 ≤ blocks xs := by
  have := h.side.enough
  unfold blocks
  omega

theorem Safe.locks (h : Safe xs l) : tally (lock xs) (blocks xs) < l := by
  apply h.side.protect
  rw [tally.sum,Finset.mul_sum]
  apply le_trans _ (count_need xs)
  apply Finset.sum_le_sum
  intro j _
  split
  · simpa using locked_cost (xs := xs) (i := j) (by assumption)
  simp

theorem Safe.lights (h : Safe xs l) :
    blocks xs ≤ tally (light xs) (blocks xs) + (2*l+1) := by
  have b : tally (fun i => ¬light xs i) (blocks xs) ≤ 2*l+1 := by
    apply h.side.prioritize
    rw [tally.sum,Finset.mul_sum]
    apply le_trans _ (count_need xs)
    apply Finset.sum_le_sum
    intro j _
    split
    · rename_i z; unfold light at z; omega
    · omega
  have t := tally.split (fun _ => True) (light xs) (blocks xs)
  simp only [true_and] at t
  rw [show (fun i => light xs i) = light xs from rfl] at t
  have : tally (fun _ => True) (blocks xs) = blocks xs := by simp [tally]
  omega

end
end CubicHP.Ratio.Arm.Clip
