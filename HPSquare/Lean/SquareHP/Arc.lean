module

public import SquareHP.Interior
public import SquareHP.Middle

/-! Subwalks with either word orientation and the two possible orientations
    of a contact in an enclosing walk. -/
@[expose] public section
namespace SquareHP
open Flux
variable {w : Word}

def spacing (i j : HPos w) : ℕ :=
  max i.val.val j.val.val - min i.val.val j.val.val

theorem spacing_comm (i j : HPos w) : spacing i j = spacing j i := by
  unfold spacing
  omega

namespace Fold
variable (f : Fold w) (i j : HPos w)

def arc := (Finset.Icc (min i.val.val j.val.val) (max i.val.val j.val.val)).image f.atTime
def openArc := (Finset.Ioo (min i.val.val j.val.val) (max i.val.val j.val.val)).image f.atTime

theorem travel_arc : Travel (f.pos i.val) (f.pos j.val) (spacing i j) (f.arc i j) := by
  have aux (u v : HPos w) (ord : u.val.val ≤ v.val.val) :=
    Travel.chain f.atTime u.val.val v.val.val ord
      (fun t _ b => f.step_time (by omega : t+1 < w.length))
  rcases le_total i.val.val j.val.val with a|a
  · simpa only [arc,spacing,min_eq_left a,max_eq_right a,f.at_index] using aux i j a
  · simpa only [arc,spacing,min_eq_right a,max_eq_left a,f.at_index] using (aux j i a).reverse

theorem open_size : (f.openArc i j).card = spacing i j - 1 := by
  unfold openArc spacing
  rw [Finset.card_image_of_injOn, Nat.card_Ioo]
  intro t a r b eq
  have := (Finset.mem_Ioo.mp a).2
  have := (Finset.mem_Ioo.mp b).2
  exact (f.time_unique (by omega : t < w.length) (by omega : r < w.length)).mp eq

theorem flow_eq {x : Site} (out : x ∉ f.arc i j) (y : Site) :
    f.flow i.val.val x y = f.flow j.val.val x y := by
  have aux (u v : HPos w) (ord : u.val.val ≤ v.val.val)
      (miss : ∀ n, u.val.val ≤ n → n ≤ v.val.val → f.atTime n ≠ x) :
      f.flow v.val.val x y = f.flow u.val.val x y := by
    have extra (n) (hn : n ∈ Finset.range (v.val.val-u.val.val)) :
        toll (f.atTime (u.val.val+n)) (f.atTime (u.val.val+n+1)) x y = 0 := by
      have := Finset.mem_range.mp hn
      have a := miss (u.val.val+n) (by omega) (by omega)
      have b := miss (u.val.val+n+1) (by omega) (by omega)
      simp [toll,a,b]
    have e := Finset.sum_range_add (fun n => toll (f.atTime n) (f.atTime (n+1)) x y)
      u.val.val (v.val.val-u.val.val)
    rw [Nat.add_sub_of_le ord,Finset.sum_eq_zero extra,add_zero] at e
    exact e
  rcases le_total i.val.val j.val.val with a|a
  · exact (aux i j a (fun n u v e => out (Finset.mem_image.mpr
      ⟨n,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,e⟩))).symm
  · exact aux j i a (fun n u v e => out (Finset.mem_image.mpr
      ⟨n,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,e⟩))

variable {i j}

theorem winding_rev (m : f.graph.Adj i j) (z : Site) :
    f.winding j.val i.val z = -f.winding i.val j.val z := by
  have u := unit_cases (f.mem_mates.mp (show j.val ∈ f.mates i.val from m)).2.2
  unfold winding edge
  split_ifs <;> omega

theorem left_forward (tail : Tailed w) (m : f.graph.Adj i j) (lt : i.val.val < j.val.val)
    {t : ℕ} (ht : t+1 < w.length) :
    f.lhs (f.winding i.val j.val) t =
      if f.page i.val j.val then
        (if i.val.val ≤ t then 1 else 0) - (if j.val.val ≤ t then 1 else 0)
      else 0 := by
  obtain ⟨a,b⟩ := f.ends tail i.property m lt
  have c := (tail i.val i.property j.val j.property lt).1
  rw [f.propagate m lt (by omega) ht,a,← b, Arms.mark_page f]
  split_ifs <;> omega

theorem left_oriented (tail : Tailed w) (m : f.graph.Adj i j)
    {t : ℕ} (ht : t+1 < w.length) :
    f.lhs (f.winding i.val j.val) t =
      if f.page i.val j.val then
        (if i.val.val ≤ t then 1 else 0) - (if j.val.val ≤ t then 1 else 0)
      else 0 := by
  have ne : i.val.val ≠ j.val.val := fun e => m.ne (Subtype.ext (Fin.ext e))
  rcases lt_or_gt_of_ne ne with a|a
  · exact f.left_forward tail m a ht
  have eq : f.lhs (f.winding i.val j.val) t = -f.lhs (f.winding j.val i.val) t :=
    f.winding_rev m.symm _
  rw [eq,f.left_forward tail m.symm a ht,f.page_swap tail i.property m]
  split <;> omega

end Fold
end SquareHP
