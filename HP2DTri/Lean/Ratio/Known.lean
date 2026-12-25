module
public import Ratio.Pack
public import Mathlib.Data.Int.Interval

/-! A padded H mask gives exact translation on all inspected coordinates.
The padding prevents a translated row from wrapping to the next column. -/
@[expose] public section
namespace Ratio.Pack.HMask
open Finset

def box := (Icc (-3 : ℤ) 2) ×ˢ (Icc (-2 : ℤ) 2)
def address (p : Site) := (8*(p.1+7)+p.2+2).toNat
def mask : ℕ := 0x1f1f1f1f1f1f
def bits (h : ℕ) := (h &&& mask) <<< 32
def known (h : ℕ) := box.filter fun p => (bits h).testBit (address p)

theorem in_box {p : Site} (h : p ∈ box) :
    -3 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 := by
  simp [box] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem guard : ∀ p ∈ (Icc (-6 : ℤ) 5 ×ˢ Icc (-3 : ℤ) 3),
    (mask <<< 32).testBit (address p) = true → p ∈ box := by decide +kernel

private theorem subset (h m i : ℕ) (on : (((h &&& m) <<< 32)).testBit i = true) :
    (m <<< 32).testBit i = true := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true] at on
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
  exact ⟨on.1,on.2.2⟩

theorem remembered {p : Site} {h : ℕ}
    (region : -6 ≤ p.1 ∧ p.1 ≤ 5 ∧ -3 ≤ p.2 ∧ p.2 ≤ 3)
    (on : (bits h).testBit (address p) = true) : p ∈ known h := by
  refine mem_filter.mpr ⟨guard p ?_ ?_,on⟩
  · simp [region.1,region.2.1,region.2.2.1,region.2.2.2]
  · exact subset h mask _ on

def allowed (q : ℕ) := decide (q < 56 ∧ 2 ≤ q%8 ∧ q%8 ≤ 4)

theorem disp_ok {q : ℕ} (h : allowed q) :
    -3 ≤ (xy q).1 ∧ (xy q).1 ≤ 3 ∧ -1 ≤ (xy q).2 ∧ (xy q).2 ≤ 1 ∧
      8 * (xy q).1 + (xy q).2 = (q : ℤ) - 27 := by
  have ok : ∀ i : Fin 56, allowed i → -3 ≤ (xy i).1 ∧ (xy i).1 ≤ 3 ∧
      -1 ≤ (xy i).2 ∧ (xy i).2 ≤ 1 ∧ 8*(xy i).1 + (xy i).2 = (i.val : ℤ)-27 := by
    decide +kernel
  exact ok ⟨q,(of_decide_eq_true h).1⟩ h

def old (h q : ℕ) := ((bits h >>> q) <<< 27) ||| (2^58 : ℕ)
def keeps (h g q : ℕ) := decide (bits g &&& old h q = bits g)

theorem keep {h g q : ℕ} (a : allowed q) (u : keeps h g q) :
    ∀ p ∈ known g, p = 0 ∨ xy q + p ∈ known h := by
  intro p m
  obtain ⟨mem,on⟩ := mem_filter.mp m
  have := in_box mem
  have b := disp_ok a
  have e := congrArg (fun n : ℕ => n.testBit (address p)) (of_decide_eq_true u)
  simp only [Nat.testBit_and,on,Bool.true_and,old,Nat.testBit_or,Nat.testBit_two_pow,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with prev|origin
  · right
    refine remembered (by simp only [Prod.fst_add,Prod.snd_add];omega) ?_
    rw [show address (xy q + p) = q + (address p - 27) by
      simp only [address,Prod.fst_add,Prod.snd_add]; omega]
    exact (Bool.and_eq_true_iff.mp prev).2
  · left
    unfold address at origin
    apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> omega

end Ratio.Pack.HMask
