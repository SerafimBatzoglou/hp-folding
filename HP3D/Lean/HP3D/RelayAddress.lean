module

public import HP3D.Assemble

/-! Read the gap marks and the old jobs at geometric addresses, with the same inward coordinates on both faces. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

def At (z : Scene) (i : ℕ) := i < z.s.size z.i.1 ∧ (z.s.frame z.i.1).port i = z.i.2
def addr (z : Scene) : Pos :=
  (axis (color z.i.1) z.i.2,axis (color z.i.1) (level z.i.1))
def tag (z : Scene) := ink z.s z.a z.r (color z.i.1)
def marked (z : Scene) := tag z (addr z)
def fits (q : Event) (z : Scene) (w : Role) :=
  ∀ i, At z i → Permit z.s (jobs q z) (ink z.s z.a z.r) z.i.1 i w

variable {z : Scene} {i j : ℕ}

theorem here : ∀ᶠ z in bulk, ∃ i, At z i := by
  filter_upwards [interior] with z h
  exact z.s.frame_has (index_ok h).1 (inner_ok h).1

theorem At.place (h : At z i) : pathAt z.s z.i.1 i = addr z := by
  simp only [pathAt,addr,h.2]

theorem At.unique (h : At z i) (g : At z j) : i = j :=
  (Swap.inject rfl (h.place.trans g.place.symm)).2

theorem right_step : ∀ᶠ z in bulk, ∀ i, At z i → At (next z) (i+1) := by
  filter_upwards [interior,ahead_eq] with z v e i g
  simp only [At,next,Move.go,e.1,e.2,z.s.next_port,g.2]
  exact ⟨internal (index_ok v).1 (inner_ok v) g.2,rfl⟩

theorem right_addr : ∀ᶠ z in bulk, (next z).i.1 = z.i.1 ∧ addr (next z) = addr z+(1,0) := by
  filter_upwards [here,right_step,ahead_eq] with z h u a
  obtain ⟨i,v⟩ := h
  have e := (u i v).place
  have d : (next z).i.1 = z.i.1 := a.1
  change pathAt z.s (next z).i.1 (i+1) = _ at e
  rw [d,path_linear z.s z.i.1 i,v.place] at e
  exact ⟨d,e.symm⟩

theorem low_addr : ∀ᶠ z in bulk,
    color (low z).i.1 = color z.i.1 ∧ addr (low z) = addr z+(0,1) := by
  filter_upwards [here,below.via here,below_eq,interior] with z a b c d
  obtain ⟨i,h⟩ := a
  obtain ⟨j,t⟩ := b
  have g := t.2
  have e := t.place
  simp only [Move.go,c,nextZ] at g e
  have u := Exchange.align (active_ok d) (h.2.trans g.symm)
  have v := u.2
  rw [h.place,e] at v
  exact ⟨by simp only [low,Move.go,c,nextZ]; exact u.1.symm,by
    simp only [low,Move.go,c]; exact v.symm⟩

theorem read (z : Scene) : marked z =
    if D z then .demand else if Exchange.Single z then .single else .other := by
  have u := Move.index_eq (face z.i.1) (show 0 ≤ level z.i.1 by unfold level; omega)
  have v := Slide.unique u.1 u.2
  by_cases a : D z <;> by_cases b : Exchange.Single z <;>
    simp only [D,Exchange.Single,sees] at a b <;>
    simp [marked,tag,ink,addr,v,D,Exchange.Single,sees,a,b]

theorem red (d : D z) : marked z = .demand := by rw [read,ite_eq_left d]
theorem blue (d : Exchange.Single z) : marked z = .single := by
  rw [read,ite_eq_right (Exchange.single_info d).2.1,ite_eq_left d]
theorem blank (d : ¬M z) : marked z = .other := by
  have t : ¬Exchange.Single z := fun a => d (Exchange.single_info a).1
  rw [read,ite_eq_right (mt reserve d),ite_eq_right t]

end Assembly
end Scene
end
end HP3D.Profile
