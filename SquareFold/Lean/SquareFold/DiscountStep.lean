module

public import SquareFold.PairedPlan

/-! An adjacent column increases the rank by one or starts a
new piece at zero. In the latter case a previous marked column
forces a nonempty run record. -/
@[expose] public section
namespace SquareFold.Alignment

def Progress (x y : Tab) :=
  y.slot.rank = x.slot.rank+1 ∨
  (y.slot.rank = 0 ∧ ∀ a, y = .plain a none → x.slot.partner = none)

variable {R : Reading ℤ ℤ} {p q : Block} {x : Tab}

theorem internal_progress (R : Reading ℤ ℤ) (p q : Block) :
    (R.part p q).IsChain Progress := by
  have e : (columns p).IsChain (fun x y => y.rank = x.rank+1) := by
    apply List.isChain_iff_getElem.mpr
    intro i a
    rw [column_rank,column_rank]
  rw [← R.part_slot p q,List.isChain_map] at e
  exact e.imp fun _ _ r => Or.inl r

theorem no_ending (b : R.ending p = none) (m : x ∈ (R.part p q).getLast?) :
    x.slot.partner = none := by
  have z : (columns p).getLast? = some x.slot := by
    rw [← R.part_slot p q,List.getLast?_map,Option.mem_def.mp m]
    rfl
  unfold Reading.ending at b
  split at b
  · contradiction
  rename_i h
  have t : marks p.run = [] := by
    rw [← List.length_eq_zero_iff]
    simp only [marks,sizes,List.length_map,List.length_zipIdx] at h ⊢
    omega
  rw [columns,t] at z
  have a : (⟨p.plain,none,0⟩ : Column) = x.slot := Option.some.inj z
  rw [← a]

theorem block_progress (L : List (Block × Block)) (b : L.IsChain (fun x y => x.1 = y.2)) :
    (L.flatMap fun z => R.part z.1 z.2).IsChain Progress := by
  induction L with
  | nil => exact .nil
  | cons z L ih =>
    rw [List.flatMap_cons]
    apply (internal_progress _ _ _).append (ih b.tail)
    intro x i y j
    cases L with
    | nil => contradiction
    | cons w L =>
      have g : Cell.plain w.1.plain (R.ending w.2) = y := Option.some.inj (Option.mem_def.mp j)
      subst y
      refine Or.inr ⟨rfl,fun a e => ?_⟩
      have h := (Cell.plain.inj e).2
      rw [← (List.isChain_cons_cons.mp b).1] at h
      exact no_ending h i

theorem closed_progress (R : Reading ℤ ℤ) : Closed Progress R.cells := by
  have t := block_progress (R := R) _ (closed_prev_pairs (pieces R.order))
  rw [List.flatMap_append] at t
  exact t

end SquareFold.Alignment
