module

public import SquareFold.PriorChain

/-! The preceding row cell of a plain with a recorded run is
the marked cell carrying that run's last tip and final rank. -/
@[expose] public section
namespace SquareFold.Alignment

abbrev Tab := Cell ℤ ℤ
abbrev Block := Piece ℤ ℤ

def Precedes (x y : Tab) :=
  ∀ a e, y = .plain a (some e) →
    x.slot.partner = some e.tip ∧ x.slot.rank = e.run.singles.length

variable {R : Reading ℤ ℤ} {p q : Block} {e : Ending ℤ} {x : Tab}

theorem part_chain_internal (R : Reading ℤ ℤ) (p q : Block) :
    (R.part p q).IsChain Precedes := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b U V h z t f
  have i : b ∈ (R.part p q).tail := by
    rw [h]
    cases U <;> simp
  change b ∈ (marks p.run).map Cell.lift at i
  obtain ⟨v,j,rfl⟩ := List.mem_map.mp i
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp j
  contradiction

theorem ending_cell (a : Balanced p.run) (b : R.ending p = some e)
    (m : x ∈ (R.part p q).getLast?) :
    x.slot.partner = some e.tip ∧ x.slot.rank = e.run.singles.length := by
  have eq : (sizes R.single p).length = (ys p.run).length := by
    simp [sizes,a.eq]
  have z : (columns p).getLast? = some x.slot := by
    rw [← R.part_slot p q,List.getLast?_map,Option.mem_def.mp m]
    rfl
  unfold Reading.ending at b
  split at b
  · rename_i h
    cases b
    rw [eq] at h
    have w := marks_length a
    have g : marks p.run ≠ [] := List.length_pos_iff.mp (by omega)
    have u : (marks p.run).getLast? = some x.slot := by
      change ([_] ++ marks p.run).getLast? = _ at z
      rwa [List.getLast?_append_of_ne_nil _ g] at z
    have v : (marks p.run).length - 1 < (marks p.run).length := by omega
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem v] at u
    obtain ⟨l,_,r,_⟩ := mark_at v
    rw [Option.some.inj u] at l r
    refine ⟨?_,?_⟩
    · rw [← r,w,← List.getLast?_eq_getElem?,List.getLast?_eq_some_getLast (List.length_pos_iff.mp h)]
    change x.slot.rank = (sizes R.single p).length
    omega
  contradiction

theorem block_chain {L : List (Block × Block)} (a : ∀ z ∈ L, Balanced z.1.run)
    (b : L.IsChain (fun x y => x.1 = y.2)) :
    (L.flatMap fun z => R.part z.1 z.2).IsChain Precedes := by
  induction L with
  | nil => exact .nil
  | cons z L ih =>
    rw [List.flatMap_cons]
    apply (part_chain_internal _ _ _).append
      (ih (fun m i => a m (List.mem_cons_of_mem _ i)) b.tail)
    intro x i y j r t f
    cases L with
    | nil => contradiction
    | cons w L =>
      have g : Cell.plain w.1.plain (R.ending w.2) = y := Option.some.inj (Option.mem_def.mp j)
      have h := (Cell.plain.inj (g.trans f)).2
      rw [← (List.isChain_cons_cons.mp b).1] at h
      exact ending_cell (a z List.mem_cons_self) h i

theorem closed_cells (R : Reading ℤ ℤ) : Closed Precedes R.cells := by
  let L := pieces R.order
  have h := closed_prev_pairs L
  have q : ∀ z ∈ L.zip (prevs L) ++ L.zip (prevs L), Balanced z.1.run := by
    intro z i
    have g := (List.mem_append.mp i).elim id id
    exact (pieces_ok R.positive).1 z.1 (List.of_mem_zip g).1
  have t := block_chain (R := R) q h
  rw [List.flatMap_append] at t
  exact t

end SquareFold.Alignment
