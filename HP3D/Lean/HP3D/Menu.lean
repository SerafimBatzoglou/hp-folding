module

public import HP3D.LayerCount

/-! The full BORROW menu. A bit is set for each long gap without a loan.
Only the interior steps of a row must be clear. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid Finset

/-- A matching need not be maximal. Bits beyond the end are ignored. -/
def Loans (a : Gaps) (m : ℕ) := ∃ b : ℕ → ℕ,
  (∀ i, i < a.length → m.testBit i = false → 2 ≤ a[i]?.getD 0 →
    (b i+1 = i ∨ b i = i+1) ∧ a[b i]? = some 0) ∧
  ∀ i, i < a.length → m.testBit i = false → 2 ≤ a[i]?.getD 0 →
    ∀ j, j < a.length → m.testBit j = false → 2 ≤ a[j]?.getD 0 → b i = b j → i = j

/-- This local form can be inherited by suffixes even when loans
cross the cut. -/
def RowsOK (a : Gaps) (m : ℕ) :=
  ∀ i n, i+n ≤ a.length →
    (∀ j, i < j → j+1 < i+n → m.testBit j = false) → FitsRow ((a.drop i).take n)

theorem Loans.rows {a : Gaps} {m : ℕ} (h : Loans a m) : RowsOK a m := by
  obtain ⟨b,v,u⟩ := h
  intro i n e r
  apply fits_segment (l:=a.take i) (r:=(a.drop i).drop n) (b:=b)
  rw [List.append_assoc,List.take_append_drop,List.take_append_drop,
    List.length_take,List.length_take,List.length_drop,min_eq_left (by omega),
    min_eq_left (by omega)]
  exact ⟨fun j j₁ j₂ => v j (by omega) (r j j₁ j₂),
    fun j j₁ j₂ p k k₁ k₂ => u j (by omega) (r j j₁ j₂) p k (by omega) (r k k₁ k₂)⟩

theorem RowsOK.drop {a : Gaps} {m : ℕ} (h : RowsOK a m) (k : ℕ) :
    RowsOK (a.drop k) (m >>> k) := by
  intro i n e r
  rw [List.length_drop] at e
  rw [List.drop_drop]
  by_cases t : k ≤ a.length
  · apply h _ _ (by omega)
    intro j s p
    have := r (j-k) (by omega) (by omega)
    rwa [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega)] at this
  apply short_row
  rw [List.length_take]
  omega

namespace Menu

abbrev Tile := Fin 8

def side (p : Bool) : ℤ := if p then 1 else 0
def offset (j : Tile) (p : Bool) : ℤ :=
  if p then ([0,-1,0,0,-1,1,0,0] : List ℤ)[j.val]'(by simp) else 0

/-- Number of horizontal steps on one face. -/
def span (j : Tile) (p : Bool) : ℕ :=
  if p then [2,3,2,3,4,2,3,4][j.val]'(by simp)
  else [2,2,3,3,3,4,4,4][j.val]'(by simp)

def size (j : Tile) := span j false + span j true + 2
def inside (j : Tile) : ℕ := [9,11,11,13,15,12,15,17][j.val]'(by simp)
def mask (j : Tile) (p : Bool) : ℕ :=
  if p then [0,2,16,34,70,48,98,198][j.val]'(by simp)
  else [0,16,2,34,98,6,70,198][j.val]'(by simp)

def region (j : Tile) (x z : ℤ) :=
  bar x 0 z (span j false) ∪ bar (x+offset j true) 1 z (span j true)

def port (j : Tile) (p : Bool) (x z : ℤ) := pt (x+offset j p) (side p) z

theorem by_phase (j : Tile) (p : Bool) : size j = span j p + 1 + span j (!p) + 1 := by
  cases p <;> simp [size] <;> omega

theorem bounds : ∀ (j : Tile) (p : Bool), 6 ≤ size j ∧ size j ≤ 10 ∧
    offset j true + span j true ≤ (span j false : ℤ) ∧
    (span j false : ℤ) ≤ offset j true + span j true + 1 ∧
    ∀ i : Fin 10, (0 < i.val ∧ i.val+1 < span j p ∨
      span j p + 1 < i.val ∧ i.val+1 < span j p + 1 + span j (!p)) →
      (mask j p).testBit i.val = true := by decide +kernel

theorem layer {a : Gaps} {m : ℕ} (h : RowsOK a m) (j : Tile) (p : Bool)
    (x z : ℤ) (s : size j ≤ a.length) (yes : m &&& mask j p = 0) :
    Stack (a.take (size j-1)) (port j p x z) (port j (!p) x z) (region j x z) := by
  obtain ⟨_,upper,l,r,t⟩ := bounds j p
  have eq := by_phase j p
  have bit (i : ℕ) (b : 0 < i ∧ i+1 < span j p ∨
      span j p + 1 < i ∧ i+1 < span j p + 1 + span j (!p)) : m.testBit i = false := by
    have no := congrArg (fun k : ℕ => k.testBit i) yes
    change (m &&& mask j p).testBit i = _ at no
    rw [Nat.testBit_and,show (mask j p).testBit i = true from t ⟨i,by omega⟩ b,
      Bool.and_true] at no
    exact no.trans (by simp)
  have u := h 0 (span j p) (by omega) (fun i k d => bit i (by omega))
  rw [List.drop_zero] at u
  have v := h (span j p+1) (span j (!p)) (by omega) (fun i k d => bit i (by omega))
  have index : span j p < a.length := by omega
  rw [show size j-1 = span j p + 1 + span j (!p) by omega,List.take_add,
    List.take_succ_eq_append_getElem index]
  have leng : (a.take (span j p)).length = span j p := by
    rw [List.length_take,min_eq_left (by omega)]
  have lenb : ((a.drop (span j p+1)).take (span j (!p))).length = span j (!p) := by
    rw [List.length_take,List.length_drop,min_eq_left (by omega)]
  have g := deck u v (x+offset j p) (side p) (x+offset j (!p)) (side (!p)) z a[span j p]
  rw [leng,lenb] at g
  have f : aligns (x+offset j p+span j p) (x+offset j (!p)+span j (!p)) (side p) (side (!p)) := by
    cases p <;> simp [aligns,side,show offset j false = 0 from rfl] <;> omega
  specialize g f
  cases p
  · simpa only [show side false = 0 from rfl,show side true = 1 from rfl,port,region,Bool.not_false,show offset j false = 0 from rfl,add_zero] using g
  rw [region,union_comm]
  simpa only [show side false = 0 from rfl,show side true = 1 from rfl,port,Bool.not_true,show offset j false = 0 from rfl,add_zero] using g

end Menu
end HP3D.Lower
