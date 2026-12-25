module

public import FccHP.BoundaryCost

/-! FINITE. Any packing missing j triangles gives a fold of the
same single binary word with the required boundary error. -/
@[expose] public section
namespace FccHP.Tripartite
open Stack Seven Alphabet
variable {bits p g : ℕ} {V : Type} {G : Tripartite V g} {c : Selection g}

theorem realization (hg : 0 < g) (pos : 0 < bits) (hp : 0 < p)
    (code : V → Fin p → Bits bits) (h : G.Packing c) :
    ∃ f : Fold ((G.family code).word pos),
      f.deficit ≤ 200000 * (((g-c.size)+Nat.sqrt g)*(period bits*p)*cap bits + g*cap bits) := by
  obtain ⟨L,R,D,schedule⟩ := make_array pos hp code h
  obtain ⟨I,good,bad⟩ := schedule.box.boundary
  have missing := hole_count hg c.bound _ schedule.volume
  have loss := (schedule.plan hg hp).loss hp good
  rw [entry_exact] at loss
  obtain ⟨f,b⟩ := loss
  have cp : 0 < cap bits := by unfold cap base; omega
  exact ⟨f,b.trans (cost_total cp (bad.trans (Nat.mul_le_mul_right 27 missing))
    schedule.spare_count)⟩

end FccHP.Tripartite
