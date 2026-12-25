module

public import HP3D.SixSize

/-! At most fourteen rows are vertically excluded. Charge the other end losses to P and charge the full interval to excluded rows. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

variable {t : Sample} {B L P W w s : ℕ} {f : Bool} {b : Gaps} {F : FaceRows (Fin t.n) t}

def border (F : FaceRows (Fin t.n) t) (f : Bool) :=
  univ.filter fun i => ¬ (bottom f t.n+8 ≤ F.level i ∧ F.level i+6 ≤ top f t.n)

theorem Setup.border_bound (h : Setup F f B L P W w s b) : (Sweep.border F f).card ≤ 14 := by
  let x := bottom f t.n
  let y := top f t.n
  let U := Ico x (x+8)
  let V := Ioc (y-6) y
  have e : (Sweep.border F f).image F.level ⊆ U ∪ V := by
    intro a u
    obtain ⟨i,g,rfl⟩ := mem_image.mp u
    have r := (mem_filter.mp g).2
    have q := h.bounds i
    simp only [U,V,mem_union,mem_Ico,mem_Ioc,x,y]
    omega
  have j := (card_le_card e).trans (card_union_le ..)
  rw [card_image_of_injective _ F.separate] at j
  simp only [U,V,Int.card_Ico,Int.card_Ioc] at j
  omega

def missed (F : FaceRows (Fin t.n) t) (f : Bool) (s W : ℕ) (i : Fin t.n) :=
  loss t.span s W (bottom f t.n) (top f t.n) (F.level i) (F.panel i).line (F.panel i).len

theorem Setup.miss (h : Setup F f B L P W w s b) :
    ∑ i, missed F f s W i ≤ 110*(t.n*P)+28*B := by
  have e (i : Fin t.n) : missed F f s W i ≤
      110*P+(if i ∈ border F f then 2*B else 0) := by
    simp only [missed,loss,border,mem_filter,mem_univ,true_and,h.length,Parse.debt]
    have := h.dim
    have := (h.widths i).2
    split_ifs <;> omega
  have p := sum_le_sum (s:=univ) (fun i _ => e i)
  rw [sum_add_distrib,← sum_filter,show univ.filter (fun i => i ∈ border F f)=border F f by simp] at p
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at p
  have d := Nat.mul_le_mul_right (2*B) h.border_bound
  rw [mul_left_comm t.n 110] at p
  omega

end Sweep
end

end Tiles

end HP3D.Profile.Runs
