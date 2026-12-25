module

public import CubicHP.RowMerge

/-! The row tilings are now fixed functions of the HP word. Only the
choice of a merged order and the scoring walk remain in the interface. -/
@[expose] public section
namespace CubicHP.Ratio
namespace Frontier.Interval.Edit
noncomputable section
open Bands

def actions (w : Word) (i : Bool) (t : Index) :=
  script t.1 t.2.1 (row w i t.2.2)

def lists (w : Word) (i : Bool) (t : Index) := generate (actions w i t) 0 0

def tilings (w : Word) : Tilings := fun i t => tiling (actions w i t)

def mix (w : Word) (t u : Index) := origin (lists w false t) (lists w true u)
def ledger (w : Word) (t u : Index) := roll (lists w false t) (lists w true u)

theorem prices (w : Word) (l h i j : Bool) :
    (rows (tilings w) i (l,h,j)).price = Opt.value (Opt.plan l h (row w i j)) :=
  (selected l h (row w i j)).price

theorem earns (w : Word) : Supplies w (rows (tilings w)) :=
  (Opt.supplies_iff _ _).mpr fun l h i j => (prices w l h i j).ge

theorem summary_row (w : Word) (i : Bool) (t : Index) (b : 0 < minority w) :
    let xs := lists w i t
    0 < xs.length ∧
    Slide.Edit (minority w) (rows (tilings w) i t) xs.length
      (xs.map Slot.cost).sum (xs.map Slot.bonus).sum ∧
    ∀ r ∈ xs, r.bonus ≤ 9 := by
  have p := selected t.1 t.2.1 (row w i t.2.2)
  obtain ⟨m,d,g,e⟩ := accounting p.valid 0 0
  refine ⟨?_,?_,e⟩
  · rw [show (lists w i t).length = _ from m]
    exact Nat.succ_pos _
  · have r := p.edit
    rw [Interval.length,Nat.sub_add_cancel b,← m,← d,← g] at r
    exact r

theorem correct {w : Word} {t u : Index} {z : Merged} (b : 0 < minority w)
    (m : z.Perm (mix w t u)) :
    (ledger w t u z).Correct (minority w) (rows (tilings w) false t) (rows (tilings w) true u) := by
  obtain ⟨l,a,x⟩ := summary_row w false t b
  obtain ⟨r,c,y⟩ := summary_row w true u b
  unfold mix at m
  refine ⟨l,r,parts m false,parts m true,?_,?_,merged_max m x y⟩
  · have d := combined m Slot.cost false
    have g := combined m Slot.bonus false
    simp only [Bool.false_eq_true,↓reduceIte] at d g
    rw [← d,← g] at a
    exact a
  · have d := combined m Slot.cost true
    have g := combined m Slot.bonus true
    simp only [↓reduceIte] at d g
    rw [← d,← g] at c
    exact c

def Construction : Prop :=
  ∃ c : Solver, Cost.Program c ∧ ∀ w, cutoff ≤ minority w → ∀ t u,
    ∃ z : Merged, z.Perm (mix w t u) ∧
    ∀ j < (ledger w t u z).size, (ledger w t u z).Paid j (c w).score

theorem Construction.build (e : Construction) : Opt.Construction := by
  obtain ⟨c,p,g⟩ := e
  refine ⟨c,p,fun w h => ⟨tilings w,fun l k i j => (prices w l k i j).ge,fun t u => ?_⟩⟩
  obtain ⟨z,m,a⟩ := g w h t u
  exact ⟨_,correct (lt_of_lt_of_le (by decide : 0 < cutoff) h) m,a⟩

end
end Frontier.Interval.Edit

theorem edits_suffice (h : Frontier.Interval.Edit.Construction) : Target := plans_suffice h.build

end CubicHP.Ratio
