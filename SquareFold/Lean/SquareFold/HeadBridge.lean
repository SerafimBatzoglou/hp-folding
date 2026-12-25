module

public import SquareFold.HeadPlan

/-! The two computed chains are nested for the actual rows.
Only the transition conditions and the score of the drawn
trimmed chains remain on the directed list side. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Alignment
open Match

variable {w : Word} {A B : Finset (Idx w)} (s : Sides A B) (d : Disjoint A B)
  (h : units B < units A) (u : Bool) (k : ℕ)

include s in
theorem physical_turns :
    oneTurn left (plan d h u k) ∧ oneTurn right (plan d h u k) := by
  have a : headAt false = left := by
    funext m
    cases e : m.centerLeft <;> simp [headAt,left,e]
  have b : headAt true = right := by
    funext m
    cases e : m.centerLeft <;> simp [headAt,right,e]
  rw [← a,← b]
  exact ⟨plan_turn s d h u false k,plan_turn s d h u true k⟩

include s in
theorem physical_parts (i : Bool) :
    (arcPart (plan d h u k) i).IsChain (nested (Sites.period w)) :=
  part_nested _ (physical_turns s d h u k).1 (physical_turns s d h u k).2 _

def DirectedLists (v : ℤ) :=
  let L := plan d h u k
  let n := Sites.period w
  (∀ i, (arcPart L i).IsChain (Entry n)) ∧
    ∀ i, let P := trimmedPart n L i
         Drawable n P → (∀ m ∈ P, Origin A B m) → 5 < bill n P → bill n P ≤ 2*v+1

include s in
theorem priced_lists {v : ℤ} (p : DirectedLists d h u k v) (lo : 2 ≤ v) :
    PricedParts (Sites.period w) v (plan d h u k) := by
  obtain ⟨a,b⟩ := physical_turns s d h u k
  have g := plan_geometry s a b p.1
  apply Geometry.priced g
  intro i P r
  by_cases t : 5 < bill (Sites.period w) P
  · exact p.2 i r (fun _ e => plan_origin s (part_mem ((trim_prefix _ _).subset e))) t
  omega

end Alignment

namespace Plans
open Alignment

def DirectedDrawings (p : Plans) : Prop :=
  ∀ {w : Word} {c : ℕ} {f : Fold w} {e : Bool}, p.Request c f e →
    let r := arms w c
    ∀ h : HardCenter r.1 r.2 (score c f), ∃ u, ∀ k < units r.1,
      DirectedLists (arms_disjoint w c) h.1 u k (score c f)

theorem arcs_of_drawings {p : Plans} (g : p.DirectedDrawings) : p.ArcBounds := by
  intro w c f e q r h
  obtain ⟨u,a⟩ := g q h
  exact ⟨u,fun k b => priced_lists (arm_sides w c) _ _ _ _ (a k b) (le_max_left _ _)⟩

end Plans
end SquareFold
