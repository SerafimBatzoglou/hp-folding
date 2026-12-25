module

public import FccHP.TorusPhase

/-! Determine the surviving down faces with an unmatched side.
The side indexed zero is diagonal, one vertical and two horizontal. -/
@[expose] public section
namespace FccHP.Torus

abbrev Side := Fin 3
def across (p : Point) (s : Side) :=
  if s = 0 then p else if s = 1 then east p else north p

def opposite (p : Point) (s : Side) :=
  if s = 0 then p else if s = 1 then west p else south p

theorem across_opposite (p : Point) (s : Side) : across (opposite p s) s = p := by
  unfold across opposite
  split <;> simp_all [east,west,north,south,succ_pred]

theorem opposite_across (p : Point) (s : Side) : opposite (across p s) s = p := by
  unfold opposite across
  split <;> simp_all [east,west,north,south,pred_succ]

theorem opposite_alive {p : Point} (a : up p) (s : Side) : down (opposite p s) := by
  obtain ⟨x,y,z⟩ := adj_alive a
  unfold opposite
  split
  · exact x
  split
  · exact y
  · exact z

def rim (p : Point) (s : Side) := down p ∧ ¬ up (across p s)

theorem rim_diagonal (p : Point) : rim p 0 ↔
    (p.1.val%6 = 1 ∧ p.2.val = 0) ∨ (p.1.val%6 = 0 ∧ p.2.val = 1) := by
  simp only [rim,down,up,across,ite_true]
  omega

theorem rim_vertical (p : Point) : rim p 1 ↔ p.1.val%6 = 5 ∧ p.2.val ≤ 1 := by
  simp only [rim,down,up,across,show (1 : Side) ≠ 0 by decide,ite_false,ite_true,east,succ]
  omega

theorem rim_horizontal (p : Point) : rim p 2 ↔ p.1.val%6 ≤ 1 ∧ p.2.val = 17 := by
  simp only [rim,down,up,across,show (2 : Side) ≠ 0 by decide,show (2 : Side) ≠ 1 by decide,
    ite_false,north,succ]
  omega

end FccHP.Torus
