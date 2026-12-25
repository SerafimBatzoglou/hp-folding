module

public import SquareHP.Arc
public import Mathlib.Algebra.BigOperators.Intervals

/-! The difference of two sums of contact circuits has jumps only on
    two columns and the top and bottom subwalks connecting them. -/
@[expose] public section
namespace SquareHP.Fold
open Flux
variable {w : Word} (f : Fold w) (p q : ℕ → HPos w) (l h : ℕ)

def linked := ∀ r, l ≤ r → r < h → f.graph.Adj (p r) (p (r+1))
def rail := (Finset.Icc l h).image (fun r => f.pos (p r).val)
def strip (z : Site) := ∑ r ∈ Finset.Ico l h, f.winding (p r).val (p (r+1)).val z

def boundary :=
  f.arc (p l) (q l) ∪ f.rail q l h ∪ f.arc (q h) (p h) ∪ f.rail p l h

def field (z : Site) := f.strip p l h z - f.strip q l h z

theorem field_vanish : Vanish (f.field p q l h) := by
  have one (u : ℕ → HPos w) (s : Finset ℕ) :
      Vanish (fun z => ∑ r ∈ s, f.winding (u r).val (u (r+1)).val z) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,fun z _ => by simp⟩
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (f.vanish _ _).combine ih (· + ·) rfl
  exact (one p (Finset.Ico l h)).combine (one q (Finset.Ico l h)) (· - ·) rfl

variable {p q l h}

theorem travel_rail (le : l ≤ h) (a : f.linked p l h) :
    Travel (f.pos (p l).val) (f.pos (p h).val) (h-l) (f.rail p l h) :=
  Travel.chain (fun r => f.pos (p r).val) l h le fun r b c =>
    (f.mem_mates.mp (show (p (r+1)).val ∈ f.mates (p r).val from a r b c)).2.2

theorem border_box (le : l ≤ h) (a : f.linked p l h) (b : f.linked q l h) :
    ∃ B : Box, (∀ x ∈ f.boundary p q l h, B.Has x) ∧
      B.border ≤ (spacing (p l) (q l) : ℤ) + spacing (p h) (q h) + 2*(↑(h-l) : ℤ) := by
  have z := (((f.travel_arc (p l) (q l)).join (f.travel_rail le b)).join
    (f.travel_arc (q h) (p h))).join (f.travel_rail le a).reverse
  obtain ⟨B,t,u⟩ := z.closed
  rw [spacing_comm (q h)] at u
  exact ⟨B,t,by omega⟩

theorem strip_jump (le : l ≤ h) (a : f.linked p l h)
    {x y : Site} (test : Adj x y) (out : x ∉ f.rail p l h) :
    jump (f.strip p l h) x y = f.flow (p h).val.val x y - f.flow (p l).val.val x y := by
  have miss (r) (u : l ≤ r) (v : r ≤ h) : f.pos (p r).val ≠ x :=
    fun e => out (Finset.mem_image.mpr ⟨r,Finset.mem_Icc.mpr ⟨u,v⟩,e⟩)
  have aux (r) (m : r ∈ Finset.Ico l h) :
      jump (f.winding (p r).val (p (r+1)).val) x y =
        f.flow (p (r+1)).val.val x y - f.flow (p r).val.val x y := by
    obtain ⟨u,v⟩ := Finset.mem_Ico.mp m
    rw [f.winding_jump (a r u v) test]
    simp [toll,miss r u v.le,miss (r+1) (by omega) (by omega)]
  unfold jump at aux
  unfold jump strip
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl aux]
  exact Finset.sum_Ico_sub (fun r => f.flow (p r).val.val x y) le

theorem field_clear (le : l ≤ h) (a : f.linked p l h) (b : f.linked q l h)
    {x : Site} (out : x ∉ f.boundary p q l h) : Clear (f.field p q l h) x := by
  simp only [boundary,Finset.mem_union,not_or] at out
  obtain ⟨⟨⟨u,v⟩,r⟩,s⟩ := out
  intro y test
  have j := f.strip_jump le a test s
  have k := f.strip_jump le b test v
  rw [f.flow_eq _ _ u y,← f.flow_eq _ _ r y] at j
  unfold jump at j k ⊢
  unfold field
  omega

theorem field_support (le : l ≤ h) (a : f.linked p l h) (b : f.linked q l h) :
    Supported (f.field p q l h) (f.boundary p q l h) := by
  intro x y test ne
  constructor
  · exact by_contra fun out => ne (f.field_clear le a b out _ test)
  · by_contra out
    have z := f.field_clear le a b out _ (adj_symm test)
    rw [jump_symm,neg_eq_zero] at z
    exact ne z

end SquareHP.Fold
