module

public import CubicHP.TrackOrder

/-! The cyclic successor rule in the unrotated, edited row. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Bands
noncomputable section

def originals (w : Word) (t v : Index) (o : Bool) := lists w o (tableFor t v o)

variable {w : Word} {t v : Index} {o b : Bool} {i j k m : ℕ} {p q : Slot}

theorem tick_order (h : useCut w t v) (x : (originals w t v o)[j]? = some p)
    (y : (originals w t v o)[k]? = some q) :
    tick w o (tableFor t v o).2.2 p < tick w o (tableFor t v o).2.2 q ↔ j < k := by
  have e : (originals w t v o).Pairwise (fun p q =>
      tick w o (tableFor t v o).2.2 p < tick w o (tableFor t v o).2.2 q) := by
    apply (placed_row w o (tableFor t v o)).1.imp_of_mem
    exact fun _ _ a => (good h.positive (by assumption)).earlier (good h.positive (by assumption)) a
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨r,rfl⟩ := List.getElem?_eq_some_iff.mp y
  refine ⟨fun l => ?_,fun l => e.rel_getElem_of_lt u r l⟩
  rcases lt_trichotomy j k with t|rfl|t
  · exact t
  · exact False.elim (lt_irrefl _ l)
  exact False.elim (lt_asymm l (e.rel_getElem_of_lt r u t))

namespace useCut
variable (h : useCut w t v)
include h

theorem successor (l : i+1 < (chosen w t v).n)
    (x : (originals w t v o)[j]? = some (material w t v o b i))
    (y : (originals w t v o)[k]? = some (material w t v o b (i+1))) :
    j+1 = k ∨ j+1 = (originals w t v o).length ∧ k = 0 := by
  have q := (List.getElem?_eq_some_iff.mp x).choose
  have v1 := (List.getElem?_eq_some_iff.mp y).choose
  have e := tick_order h x y
  by_cases a : j+1 < (originals w t v o).length
  · let r := (originals w t v o)[j+1]
    have f : (originals w t v o)[j+1]? = some r := List.getElem?_eq_getElem a
    have d := (h.nearest_tick b l (o := o) (List.mem_of_getElem? f)).1
      ((tick_order h x f).mpr (by omega))
    have := e.mp d.1
    have g := mt (tick_order h f y).mpr (not_lt.mpr d.2)
    exact Or.inl (by omega)
  have z : 0 < (originals w t v o).length := by omega
  have f := List.getElem?_eq_getElem (l := originals w t v o) z
  right
  refine ⟨by omega,?_⟩
  by_contra! n
  have d := (h.nearest_tick b l (o := o) (List.mem_of_getElem? f)).2
    ((tick_order h f y).mpr (by omega))
  have := e.mp d.1
  omega

theorem advance (l : i+1 < (chosen w t v).n)
    (x : (originals w t v o)[j]? = some (material w t v o b i))
    (u : j+1 < (originals w t v o).length) :
    (originals w t v o)[j+1]? = some (material w t v o b (i+1)) := by
  obtain ⟨k,y⟩ := List.mem_iff_getElem?.mp (h.in_row o b l)
  rcases h.successor l x y with e|e
  · rw [e]; exact y
  omega

theorem retreat (l : i+1 < (chosen w t v).n)
    (x : (originals w t v o)[j+1]? = some (material w t v o b (i+1))) :
    (originals w t v o)[j]? = some (material w t v o b i) := by
  obtain ⟨k,y⟩ := List.mem_iff_getElem?.mp (h.in_row o b (show i < (chosen w t v).n by omega))
  have e := h.successor l y x
  rw [show j = k by omega]
  exact y

end useCut
end
end CubicHP.Ratio.Frontier.Interval.Edit
