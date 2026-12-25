module

public import SquareHP.Comparison

/-! Trim the path of full visits to a run of nineteen sites starting with B.
    No orientation has yet been chosen. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program

structure Segment {w : Word} (g : Fold w) (a : HPos w → Fin 21)
    (c : g.graph.ConnectedComponent) (v : ℕ → HPos w) : Prop where
  full : ∀ t, t ≤ 18 → g.Full (v t)
  comp : ∀ t, t ≤ 18 → g.graph.connectedComponentMk (v t) = c
  step : ∀ t, t < 18 → g.graph.Adj (v t) (v (t+1))
  inj : ∀ t u, t ≤ 18 → u ≤ 18 → a (v t) = a (v u) → t = u
  starts : 11 ≤ (a (v 0)).val

variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  {c : f.graph.ConnectedComponent}

theorem startOfWalk {V : Type} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    p.support.head? = some x := by cases p <;> rfl

namespace Strand
variable (C : B.Strand f c)

theorem length_if_A (h : (B.arm C.first).val < 11) : 19 ≤ C.walk.length := by
  let L := C.walk.support.map B.arm
  have e : L = B.arm C.first :: L.tail := by
    have top : L.head? = some (B.arm C.first) := by unfold L; rw [List.head?_map,startOfWalk]; rfl
    cases g : L with
    | nil => simp [g] at top
    | cons a l =>
      rw [g] at top
      simp at top
      simp [top]
  let Q := L.tail.filter (fun a => decide (11 ≤ a.val))
  have sub : bArms ⊆ Q.toFinset := by
    intro a ha
    have b := (Finset.mem_filter.mp ha).2
    have m : a ∈ L := C.covers a ha
    rw [e,List.mem_cons] at m
    have ne : a ≠ B.arm C.first := fun eq => not_lt.mpr b (eq.symm ▸ h)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨m.resolve_left ne,decide_eq_true b⟩)
  have hq : 10 ≤ Q.length := ten ▸ (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  have alt : List.IsChain opposite L := C.alternating
  rw [e] at alt
  have bound : 2*Q.length ≤ L.tail.length + 1 := minority_length _ (List.isChain_cons.mp alt).2
  unfold L at bound
  rw [List.length_tail,List.length_map,SimpleGraph.Walk.length_support] at bound
  omega

theorem trim (d : ℕ) (len : d+18 ≤ C.walk.length)
    (h : 11 ≤ (B.arm (C.walk.getVert d)).val) :
    Segment f B.arm c (fun t => C.walk.getVert (d+t)) := by
  have mem (t : ℕ) := (C.support _).mp (C.walk.getVert_mem_support (d+t))
  refine ⟨fun t _ => (mem t).1,fun t _ => (mem t).2,?_,?_,h⟩
  · intro t ht
    exact C.walk.adj_getVert_succ (i := d+t) (by omega)
  · intro t u ht hu eq
    have e := B.only_visit f (mem t).1 (mem u).1 eq ((mem t).2.trans (mem u).2.symm)
    have m := C.simple.getVert_injOn (show d+t ≤ C.walk.length by omega)
      (show d+u ≤ C.walk.length by omega) e
    omega

include C in
theorem segment : ∃ v, Segment f B.arm c v := by
  by_cases h : (B.arm C.first).val < 11
  · have a := C.length_if_A h
    have edge := C.walk.adj_getVert_succ (show 0 < C.walk.length by omega)
    rw [SimpleGraph.Walk.getVert_zero] at edge
    exact ⟨_, C.trim 1 a ((B.opposite_adj f _ _ edge).mp h)⟩
  · exact ⟨_,C.trim 0 C.lower (by simpa using le_of_not_gt h)⟩

end Strand
end SquareHP.Rails.Size.Program
