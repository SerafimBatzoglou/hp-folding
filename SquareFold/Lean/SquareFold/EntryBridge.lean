module

public import SquareFold.DiscountPlan

/-! All local labels of both computed directed lists are now
proved for the actual physical rows. Only drawing and score
comparison are left inside the directed estimate. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Alignment
variable {w : Word} {A B : Finset (Idx w)} (s : Sides A B) (d : Disjoint A B)
  (h : units B < units A) (u : Bool) (k : ℕ)

include s in
theorem plan_entries : onCircle (Entry (Sites.period w)) (plan d h u k) := by
  intro L r
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro x y P Q g
  have i := r.mem_iff.mpr (show x ∈ L by rw [g]; simp)
  have j := r.mem_iff.mpr (show y ∈ L by rw [g]; simp)
  have v := List.isChain_iff_forall_rel_of_append_cons_cons.mp (paired_plan d h u k L r) g
  exact entry_of_prices s i j (plan_discount i j) v

include s in
theorem physical_geometry : Geometry (Sites.period w) (plan d h u k) := by
  obtain ⟨a,b⟩ := physical_turns s d h u k
  exact plan_geometry s a b (part_chain (plan_entries s d h u k))

def drawnList (i : Bool) := trimmedPart (Sites.period w) (plan d h u k) i

include s in
theorem drawnList_ok (i : Bool) :
    Drawable (Sites.period w) (drawnList d h u k i) ∧
      ∀ m ∈ drawnList d h u k i, Origin A B m :=
  ⟨(physical_geometry s d h u k).ready i,
    fun _ j => plan_origin s (part_mem ((trim_prefix _ _).subset j))⟩

theorem drawn_arms (w : Word) (c : ℕ) (h : units (arms w c).2 < units (arms w c).1)
    (u : Bool) (k : ℕ) (i : Bool) :
    let L := drawnList (arms_disjoint w c) h u k i
    Drawable (Sites.period w) L ∧ ∀ m ∈ L, Origin (arms w c).1 (arms w c).2 m :=
  drawnList_ok (arm_sides w c) _ _ _ _ _

end Alignment

namespace Plans
open Alignment

def DirectedScores (p : Plans) : Prop :=
  ∀ {w : Word} {c : ℕ} {f : Fold w} {e : Bool}, p.Request c f e →
    let r := arms w c
    ∀ h : HardCenter r.1 r.2 (score c f), ∃ u, ∀ k < units r.1, ∀ i,
      let t := bill (Sites.period w) (drawnList (arms_disjoint w c) h.1 u k i)
      5 < t → t ≤ 2*score c f+1

theorem drawings_of_scores {p : Plans} (g : p.DirectedScores) : p.DirectedDrawings := by
  intro w c f e q r h
  obtain ⟨u,a⟩ := g q h
  exact ⟨u,fun k b => ⟨(physical_geometry (arm_sides w c) _ h.1 u k).entries,
    fun i _ _ => a k b i⟩⟩

end Plans
end SquareFold
