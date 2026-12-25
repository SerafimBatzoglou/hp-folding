module

public import CubicHP.TrackNeighbors

/-! Project an adjacent pair on a track to the ordered physical row.
If there is any later slot in pricing order, the next track marker
has to be the first such slot. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Bands Circle Slide
noncomputable section

variable {c : Scene} {w : Word} {t v : Index} {o b : Bool} {i j : ℕ} {p : Slot}

theorem raw_lt (g : c.OK w) (l : i < c.s.size) (r : j < c.s.size) :
    c.raw i < c.raw j ↔ i < j := by
  refine ⟨fun e => ?_,fun e => g.earlier e r⟩
  rcases lt_trichotomy i j with m|rfl|m
  · exact m
  · exact False.elim (lt_irrefl _ e)
  exact False.elim (lt_asymm e (g.earlier m l))

theorem signed_lt (g : c.OK w) (o : Bool) (l : i < c.s.size) (r : j < c.s.size) :
    orient w (c.rev o) (c.raw i) < orient w (c.rev o) (c.raw j) ↔
      if c.rev o then j < i else i < j := by
  cases e : c.rev o
  · exact raw_lt g l r
  have := (g.valid i l).1
  have := (g.valid j r).1
  have := period_long w
  have := raw_lt g r l
  simp only [orient,↓reduceIte]
  omega

theorem signed_nearest (g : c.OK w) (b : Bool) (l : i+1 < c.n)
    (u : j < c.s.size) (z : c.s.color j = o)
    (m : orient w (c.rev o) (c.raw (c.posAt o b i)) < orient w (c.rev o) (c.raw j)) :
    orient w (c.rev o) (c.raw (c.posAt o b i)) <
      orient w (c.rev o) (c.raw (c.posAt o b (i+1))) ∧
    orient w (c.rev o) (c.raw (c.posAt o b (i+1))) ≤ orient w (c.rev o) (c.raw j) := by
  have x := (g.position o b (show i < c.n by omega)).1
  have y := (g.position o b l).1
  rw [signed_lt g o x u] at m
  rw [signed_lt g o x y,← not_lt,signed_lt g o u y]
  have := g.nearest b l u z
  cases e : c.rev o <;> simp only [e,Bool.false_eq_true,↓reduceIte] at * <;>
    exact ⟨(this m).1,not_lt.mpr (this m).2⟩

theorem signed_prior (g : c.OK w) (b : Bool) (l : i+1 < c.n)
    (u : j < c.s.size) (z : c.s.color j = o)
    (m : orient w (c.rev o) (c.raw j) < orient w (c.rev o) (c.raw (c.posAt o b (i+1)))) :
    orient w (c.rev o) (c.raw (c.posAt o b i)) <
      orient w (c.rev o) (c.raw (c.posAt o b (i+1))) ∧
    orient w (c.rev o) (c.raw j) ≤ orient w (c.rev o) (c.raw (c.posAt o b i)) := by
  have x := (g.position o b (show i < c.n by omega)).1
  have y := (g.position o b l).1
  rw [signed_lt g o u y] at m
  rw [signed_lt g o x y,← not_lt,signed_lt g o x u]
  have := g.prior b l u z
  cases e : c.rev o <;> simp only [e,Bool.false_eq_true,↓reduceIte] at * <;>
    exact ⟨(this m).1,not_lt.mpr (this m).2⟩

theorem in_calendar (e : p ∈ lists w o (tableFor t v o)) :
    ∃ j < (chosen w t v).s.size, slot (calendar w t v) j = (o,p) := by
  have a : (o,p) ∈ calendar w t v := by
    apply (calendar_perm _ _ _).mem_iff.mpr
    cases o
    · exact List.mem_append_left _ (List.mem_map_of_mem e)
    exact List.mem_append_right _ (List.mem_map_of_mem e)
  obtain ⟨j,l,r⟩ := List.getElem_of_mem a
  have h : (chosen w t v).s.size = (calendar w t v).length := clock_size _ _ _
  exact ⟨j,h.symm ▸ l,by simp [slot,List.getElem?_eq_getElem l,r]⟩

namespace useCut
variable (h : useCut w t v)
include h

theorem positive : 0 < minority w := lt_of_lt_of_le (by decide : 0 < cutoff) h.1

theorem event (o b : Bool) (l : i < (chosen w t v).n) :
    slot (calendar w t v) ((chosen w t v).posAt o b i) = (o,material w t v o b i) := by
  exact Prod.ext ((chosen_ok h).position o b l).2 rfl

theorem in_row (o b : Bool) (l : i < (chosen w t v).n) :
    material w t v o b i ∈ lists w o (tableFor t v o) := by
  have m := ((chosen_ok h).position o b l).1
  change (chosen w t v).posAt o b i < (clock w t v).size at m
  rw [clock_size] at m
  have e : (o,material w t v o b i) ∈ calendar w t v := by
    rw [← h.event o b l]
    simp [slot,List.getElem?_eq_getElem m]
  exact belongs e

theorem clock_eq (o b : Bool) (l : i < (chosen w t v).n) :
    (chosen w t v).raw ((chosen w t v).posAt o b i) =
      date w o (tableFor t v o).2.2 (material w t v o b i) := by
  change time _ _ _ (slot _ _) = _
  rw [h.event o b l]
  rfl

theorem nearest_tick (b : Bool) (l : i+1 < (chosen w t v).n)
    (u : p ∈ lists w o (tableFor t v o)) :
    let f := tick w o (tableFor t v o).2.2
    let x := f (material w t v o b i)
    let y := f (material w t v o b (i+1))
    (x < f p → x < y ∧ y ≤ f p) ∧ (f p < y → x < y ∧ f p ≤ x) := by
  dsimp only
  obtain ⟨j,r,e⟩ := in_calendar u
  have col : (chosen w t v).s.color j = o := congrArg Prod.fst e
  have dj : (chosen w t v).raw j = date w o (tableFor t v o).2.2 p := by
    change time _ _ _ (slot _ _) = _
    rw [e]
    rfl
  have eq (k : ℕ) (m : k < (chosen w t v).n) :
      orient w ((chosen w t v).rev o) ((chosen w t v).raw ((chosen w t v).posAt o b k)) =
        tick w o (tableFor t v o).2.2 (material w t v o b k) := by
    rw [h.clock_eq o b m]
    exact (good h.positive (h.in_row o b m)).restore
  have f : orient w ((chosen w t v).rev o) ((chosen w t v).raw j) =
      tick w o (tableFor t v o).2.2 p := dj.symm ▸ (good h.positive u).restore
  rw [← eq i (by omega),← eq (i+1) l,← f]
  exact ⟨signed_nearest (chosen_ok h) b l r col,signed_prior (chosen_ok h) b l r col⟩

end useCut
end
end CubicHP.Ratio.Frontier.Interval.Edit
