module

public import SquareHP.Read
public import SquareHP.Global
public import SquareHP.Widths

/-! A single common box suffices for all intervening rows of two columns.
    Count open sites, including every P, with a strict lattice margin. -/
@[expose] public section
namespace SquareHP
open Flux
variable {w : Word}

/-- Closed interval of backbone positions. -/
def betweenTimes (i j : HPos w) (t : ℕ) :=
  min i.val.val j.val.val ≤ t ∧ t ≤ max i.val.val j.val.val

def Separate (p q : ℕ → HPos w) (l h : ℕ) : Prop :=
  ∀ m, l ≤ m → m ≤ h → ∀ r, l ≤ r → r ≤ h → ∀ t,
    betweenTimes (p m) (q m) t → betweenTimes (p r) (q r) t → r = m

namespace Fold
variable (f : Fold w) {p q : ℕ → HPos w} {l m h : ℕ}

theorem arc_time {i j : HPos w} {t : ℕ} (len : t < w.length)
    (inside : f.atTime t ∈ f.arc i j) : betweenTimes i j t := by
  obtain ⟨k,m,e⟩ := Finset.mem_image.mp inside
  have a := Finset.mem_Icc.mp m
  have eq := (f.time_unique (by omega : k < w.length) len).mp e
  exact eq ▸ a

theorem bare (sep : Separate p q l h) (lm : l < m) (mh : m < h)
    {x : Site} (u : x ∈ f.openArc (p m) (q m)) : x ∉ f.boundary p q l h := by
  obtain ⟨t,mem,rfl⟩ := Finset.mem_image.mp u
  obtain ⟨a,b⟩ := Finset.mem_Ioo.mp mem
  have len : t < w.length := by omega
  have eq (r) (lr : l ≤ r) (rh : r ≤ h) :=
    sep m lm.le mh.le r lr rh t ⟨a.le,b.le⟩
  simp only [boundary,Finset.mem_union]
  rintro (((u|u)|u)|u)
  · exact lm.ne (eq l le_rfl (by omega) (f.arc_time len u))
  · obtain ⟨r,mr,e⟩ := Finset.mem_image.mp u
    obtain ⟨lr,rh⟩ := Finset.mem_Icc.mp mr
    rw [← f.at_index] at e
    have E := (f.time_unique (q r).val.isLt len).mp e
    have := eq r lr rh (by unfold betweenTimes; omega)
    subst r
    omega
  · have e := f.arc_time len u
    exact mh.ne (eq h (by omega) le_rfl (by unfold betweenTimes at *; omega)).symm
  · obtain ⟨r,mr,e⟩ := Finset.mem_image.mp u
    obtain ⟨lr,rh⟩ := Finset.mem_Icc.mp mr
    rw [← f.at_index] at e
    have E := (f.time_unique (p r).val.isLt len).mp e
    have := eq r lr rh (by unfold betweenTimes; omega)
    subst r
    omega

namespace Paired
variable {f} (a : f.Paired p q l h)
include a

theorem inside (tail : Tailed w) (sep : Separate p q l h) (lm : l < m) (mh : m < h)
    {x : Site} (u : x ∈ f.openArc (p m) (q m)) :
    Clear (f.field p q l h) x ∧ f.field p q l h x ≠ 0 := by
  have c := f.field_clear (by omega) a.first a.second (f.bare sep lm mh u)
  refine ⟨c,?_⟩
  obtain ⟨t,mem,rfl⟩ := Finset.mem_image.mp u
  obtain ⟨y,z⟩ := Finset.mem_Ioo.mp mem
  have ht : t+1 < w.length := by omega
  have miss (r) (lr : l ≤ r) (rh : r ≤ h) (ne : r ≠ m) :
      probe t (p r) (q r) = 0 := by
    by_contra e
    obtain ⟨d,k⟩ := (probe_ne _ _ _).mp e
    exact ne (sep m lm.le mh.le r lr rh t ⟨y.le,z.le⟩ ⟨d,k.le⟩)
  have b := a.middle tail ht lm mh miss
  have ne := (probe_ne _ _ _).mpr (show min (p m).val.val (q m).val.val ≤ t ∧
      t < max (p m).val.val (q m).val.val from ⟨y.le,z⟩)
  unfold lhs at b
  rw [c.at_left (f.step_time ht)] at b
  split at b <;> omega

theorem enclosure (tail : Tailed w) (sep : Separate p q l h) (le : l ≤ h) :
    ∃ B : Box, (∀ x ∈ f.boundary p q l h, B.Has x) ∧
      B.border ≤ (spacing (p l) (q l) : ℤ) + spacing (p h) (q h) + 2*(↑(h-l) : ℤ) ∧
      (∀ m, l < m → m < h → f.openArc (p m) (q m) ⊆ B.core) := by
  obtain ⟨B,dn,cost⟩ := f.border_box le a.first a.second
  refine ⟨B,dn,cost,fun m lm mh x hx => ?_⟩
  obtain ⟨c,ne⟩ := a.inside tail sep lm mh hx
  exact B.mem_core.mpr (inner_box (f.field_vanish p q l h)
    (f.field_support le a.first a.second) dn c ne)

theorem perimeter (tail : Tailed w) (sep : Separate p q l h) (lm : l < m) (mh : m < h)
    {V : ℤ} (side : 3 ≤ V) (load : V^2 - V ≤ (spacing (p m) (q m) : ℤ)) :
    4*V < (spacing (p l) (q l) : ℤ) + spacing (p h) (q h) + 2*(↑(h-l) : ℤ) := by
  obtain ⟨B,_,cost,sub⟩ := a.enclosure tail sep (by omega)
  have card := f.open_size (p m) (q m)
  have pos : 2 ≤ V^2 - V := by
    rw [sq]
    have := mul_le_mul_of_nonneg_left side (show 0 ≤ V by omega)
    omega
  obtain ⟨a,b,d⟩ := B.capacity (X := f.openArc (p m) (q m)) (Finset.card_pos.mp (by omega)) (sub m lm mh)
  unfold Box.border at cost
  apply Rails.Code.perimeter (x := B.width-1) (y := B.height-1) side <;> omega

end Paired
end Fold
end SquareHP
