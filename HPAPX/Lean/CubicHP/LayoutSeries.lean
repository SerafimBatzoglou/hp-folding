module

public import CubicHP.LayoutCounts

/-! Emit digit blocks from high to low and scan joins from low to high. -/
@[expose] public section
namespace CubicHP.Wires.Layout

variable {X : Type} (x : X) (f : ℕ → Gen X) (c w q m : ℕ) (ρ : X → ℕ)

def digitBlock (i : ℕ) := f i (m+(w-(i+1))*q) ρ

def advanceRow (i : ℕ) : Row :=
  ⟨(digitBlock f w q m ρ i).out,m+w*q+i,operation (advance (c/2^i))⟩

def sequenceRows :=
    (List.finRange w).reverse.flatMap (fun i => (digitBlock f w q m ρ i.val).rows) ++
    (constant x true (m+w*q) ρ).rows ++
    (List.finRange w).flatMap (fun i => [advanceRow f c w q m ρ i.val])

theorem sequence_out (h : ∀ i j, (f i j ρ).rows.length = q) :
    (chain f c (constant x true) w m ρ).out = m+w*q+w := by
  cases w with
  | zero => simp only [chain,Nat.zero_mul,Nat.add_zero]; rfl
  | succ w =>
    have a := chain_count m ρ x f c (w+1) q h
    rw [chain] at a ⊢
    rw [join_out,a,Nat.mul_succ]
    omega

theorem digit_shift (i : Fin w) :
    digitBlock f (w+1) q m ρ i.val = digitBlock f w q (m+q) ρ i.val := by
  have a : w+1-(i.val+1) = w-(i.val+1)+1 := by omega
  unfold digitBlock
  rw [a,Nat.succ_mul,show m+((w-(i.val+1))*q+q) = m+q+(w-(i.val+1))*q by omega]

theorem series (h : ∀ i j, (f i j ρ).rows.length = q) :
    (chain f c (constant x true) w m ρ).rows = sequenceRows x f c w q m ρ := by
  induction w generalizing m with
  | zero => simp [sequenceRows,chain]
  | succ w ih =>
    have a : m+(w+1)*q = m+q+w*q := by rw [Nat.succ_mul]; omega
    have eq : digitBlock f (w+1) q m ρ w = f w m ρ := by simp [digitBlock]
    rw [chain]
    simp only [join,combine,h,ih,sequence_out x f c w q _ ρ h]
    unfold sequenceRows
    rw [List.finRange_succ_last,List.reverse_append,List.reverse_singleton,
      ← List.map_reverse,List.singleton_append,List.flatMap_cons,List.flatMap_map,
      List.flatMap_append,List.flatMap_map,List.flatMap_singleton]
    simp only [advanceRow,Fin.val_castSucc,Fin.val_last,digit_shift f w q m ρ,eq,a,List.append_assoc]

end CubicHP.Wires.Layout
