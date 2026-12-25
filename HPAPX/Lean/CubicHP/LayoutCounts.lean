module

public import CubicHP.LayoutQuadratic
public import CubicHP.LayoutChoice

/-! Exact size of the comparison and selector, including the constant shortcut. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Clause
variable {X I : Type} {a b : Gen X} (m : ℕ) (ρ : X → ℕ)

theorem join_count (op : Bool → Bool → Bool) (a b : Gen X) :
    (join op a b m ρ).rows.length = (a m ρ).rows.length +
      (b (m+(a m ρ).rows.length) ρ).rows.length + 1 := by
  simp only [join,combine,List.length_append,List.length_singleton]

theorem join_out (op : Bool → Bool → Bool) (a b : Gen X) :
    (join op a b m ρ).out = m + (join op a b m ρ).rows.length - 1 := by
  rw [join_count]
  simp only [join,combine]
  omega

theorem constant_count (x : X) (b : Bool) : (constant x b m ρ).rows.length = 1 := rfl

theorem chain_count (x : X) (f : ℕ → Gen X) (c w q : ℕ)
    (h : ∀ i j, (f i j ρ).rows.length = q) :
    (chain f c (constant x true) w m ρ).rows.length = 1 + w*(q+1) := by
  induction w generalizing m with
  | zero => simp [chain,constant_count]
  | succ w ih =>
    rw [chain,join_count,h,ih,Nat.succ_mul w]
    omega

def digits (w c q : ℕ) := if c / 2^w = 0 then w*(q+1) else 0

theorem compare_count (x : X) (f : ℕ → Gen X) (c w q : ℕ)
    (h : ∀ i j, (f i j ρ).rows.length = q) :
    (compare x w c f m ρ).rows.length = 1 + digits w c q := by
  unfold compare digits
  split
  · exact chain_count _ _ _ _ _ _ _ h
  · exact constant_count _ _ _ _

theorem choose_count (t v : I → Gen X) (a : Gen X) (l : List I) (q : ℕ)
    (zero : ∀ i j, (t i j ρ).rows.length = 0)
    (cost : ∀ i j, (v i j ρ).rows.length = q)
    (init : ∀ j, (a j ρ).rows.length = q) :
    (choose t v a l m ρ).rows.length = q + l.length*(q+3) := by
  induction l generalizing m with
  | nil => simp [choose,init]
  | cons i l ih =>
    rw [choose,join_count,join_count,join_count,zero,cost,zero,ih,List.length_cons,Nat.succ_mul l.length]
    omega

theorem choose_out (t v : I → Gen X) (a : Gen X) (l : List I) (h : l ≠ []) :
    (choose t v a l m ρ).out = m + (choose t v a l m ρ).rows.length - 1 := by
  cases l with
  | nil => contradiction
  | cons i l => exact join_out _ _ _ _ _

end CubicHP.Wires.Layout
