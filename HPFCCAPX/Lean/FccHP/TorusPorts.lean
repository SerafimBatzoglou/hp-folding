module

public import FccHP.TorusCycles

/-! Each of the six lattice points of a side-two triangular hole
belongs to its hexagonal rim. Detection uses one residue and one row. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}

def shared (x : Point) := x.1.val%6+x.2.val ≤ 2
instance decShared (x : Point) : Decidable (shared x) := by unfold shared; infer_instance

def part (x : Point) : Side := ⟨x.1.val/6,by omega⟩

theorem shared_iff (m : down p) (s : Side) :
    shared (dart p s).1 ∧ shared (dart p s).2 ↔ rim p s := by
  fin_cases s
  · change shared (east p) ∧ shared (north p) ↔ rim p 0
    rw [rim_diagonal]
    simp only [shared,east,north,succ,down] at *
    omega
  · change shared (east (north p)) ∧ shared (east p) ↔ rim p 1
    rw [rim_vertical]
    simp only [shared,east,north,succ,down] at *
    omega
  · change shared (north p) ∧ shared (east (north p)) ↔ rim p 2
    rw [rim_horizontal]
    simp only [shared,east,north,succ,down] at *
    omega

theorem part_eq (a : shared (dart p s).1) (b : shared (dart p s).2) :
    part (dart p s).1 = part (dart p s).2 := by
  apply Fin.ext
  fin_cases s <;> simp [shared,dart,part,east,north,succ] at a b ⊢ <;> omega

theorem not_all_shared (h : down p) :
    ¬(shared (east p) ∧ shared (north p) ∧ shared (east (north p))) := by
  simp only [shared,east,north,succ,down] at *
  omega

theorem private_up (a : up p) : ¬(shared (east p) ∧ shared (north p)) := by
  intro h
  have e := (shared_iff (adj_alive a).1 0).mp h
  exact e.2 a

end FccHP.Torus
