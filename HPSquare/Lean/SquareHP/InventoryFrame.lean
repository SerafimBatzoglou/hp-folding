module

public import SquareHP.InventorySmall

/-! The global frame estimates and correspondence between the physical
    order of slots and the three original token indices. -/
@[expose] public section
namespace SquareHP.Strip.Inventory.Ordered
variable {ι : Type} [LinearOrder ι] {B : Inventory ι} {e : ℤ} {i : ι}
  {D : Finset ι} {p : ι → ℕ → Site} {v : ι → Site}
  (O : B.Ordered e) (G : Packing B.I D B.len B.rad p v B.Q B.Z e)
  (m : i ∈ B.F) (u : i ∉ D)
include O G

include m u in
theorem drawn : (B.track p v i).Drawn B.Q e := by
  have c := O.scale
  have t := G.tangent (frame_mem m) u
  obtain ⟨a,b,d⟩ := O.labels m
  simp only [len,rad,ite_eq_left m] at t
  refine ⟨c.pos,?_,a,b,d,t⟩
  change 7*e < 2*B.Z
  obtain ⟨_,_,_,_,_,_,_⟩ := c
  omega

theorem frames : Frames B.F B.I D (B.span p v) B.width B.len B.rad p B.Q B.Z e := by
  refine ⟨fun _ h => frame_mem h,rfl,fun _ h => (O.widths h).2.1,?_,?_,?_,?_⟩
  all_goals
    intro k h a
    have d := O.drawn G h a
    simp only [span,len,rad,ite_eq_left h]
  · exact d.full.2.length
  · exact d.full.2.within
  · exact d.tall
  · exact d.full.2.used

include m u

theorem indexed : ∀ j ∈ B.triple i,
    j ∈ B.T ∧ (B.track p v i).SlotInfo (B.well p v i j) (B.code j) := by
  obtain ⟨a,b,c⟩ := O.separate i m
  obtain ⟨x,y,z⟩ := O.members i m
  obtain ⟨l,t,r⟩ := (O.drawn G m u).slots
  intro j h
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · rw [well,ite_eq_left rfl]
    exact ⟨x,l⟩
  · rw [well,ite_eq_right a.symm,ite_eq_left rfl]
    exact ⟨y,t⟩
  · rw [well,ite_eq_right b.symm,ite_eq_right c.symm]
    exact ⟨z,r⟩

theorem order : ∃ x y z, B.triple i = {x,y,z} ∧
    Section.Partition (B.track p v i).core (B.well p v i x) ((B.track p v i).divider false)
      (B.well p v i y) ((B.track p v i).divider true) (B.well p v i z) B.a := by
  obtain ⟨a,b,c⟩ := O.separate i m
  have w : B.a ≤ (B.track p v i).Z := by
    change B.a ≤ B.Z
    have := O.scale
    obtain ⟨_,_,_,_,_,_,_⟩ := this
    omega
  rcases (O.drawn G m u).order w with h|h
  · refine ⟨B.x i,B.y i,B.z i,rfl,?_⟩
    simpa only [well,ite_eq_right a.symm,ite_eq_right b.symm,ite_eq_right c.symm,↓reduceIte]
  · refine ⟨B.z i,B.y i,B.x i,?_,?_⟩
    · ext j
      simp only [triple,Finset.mem_insert,Finset.mem_singleton]
      tauto
    simpa only [well,ite_eq_right a.symm,ite_eq_right b.symm,ite_eq_right c.symm,↓reduceIte]

end SquareHP.Strip.Inventory.Ordered
