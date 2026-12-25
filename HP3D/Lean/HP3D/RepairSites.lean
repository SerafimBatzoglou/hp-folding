module

public import HP3D.SecondEdge

/-! Site identities for the refund in SLIDE. An index is a row
number and a nominal station abscissa on the reference wall. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset

abbrev Ix := ℕ × ℕ

def grid (s : Slide) := range (2*s.N) ×ˢ range s.w

def old (i : Ix) := station i.1 i.2
def moved (i : Ix) := displaced i.1 i.2
def retained (i : Ix) := station i.1 (later i.1 i.2)
def upper (i : Ix) :=
  site (pt (later i.1 i.2) (color i.1) (level i.1+side (color i.1)))

theorem old_inj : Function.Injective old := by
  rintro ⟨k,x⟩ ⟨l,y⟩ h
  have e := site_injective h
  have b : color k = color l := congrFun e 1
  have c : level k = level l := congrFun e 2
  have q : (x:ℤ) = y := congrFun e 0
  rw [unique b c,show x=y by omega]

theorem moved_inj : Function.Injective moved := by
  rintro ⟨k,x⟩ ⟨l,y⟩ h
  have e := site_injective h
  have b : 3*color k-1 = 3*color l-1 := congrFun e 1
  have c : level k = level l := congrFun e 2
  have q : (x:ℤ)-side (color k) = y-side (color l) := congrFun e 0
  have f := unique (by omega : color k = color l) c
  subst l
  rw [show x=y by omega]

theorem no_reverse (i j : Ix) (p : old i = upper j) (q : upper i = old j) : False := by
  have h : color i.1 = color j.1 := congrFun (site_injective p) 1
  have a : level i.1 = level j.1+side (color j.1) := congrFun (site_injective p) 2
  have b : level i.1+side (color i.1) = level j.1 := congrFun (site_injective q) 2
  rw [h] at b
  have := side_ne (face j.1)
  omega

theorem regular (i : Ix) : Adj (moved i) (retained i) :=
  (same_entry _ _ (face i.1)).symm

theorem recovered (i : Ix) : Adj (moved i) (upper i) := by
  have e := (shifted_entry (later i.1 i.2) (level i.1+side (color i.1)) (face i.1)).symm
  rwa [add_sub_cancel_right] at e

theorem refund (i : Ix) : Adj (old i) (upper i) := by
  change Step (pt i.2 (color i.1) (level i.1))
    (pt (later i.1 i.2) (color i.1) (level i.1+side (color i.1)))
  unfold later
  rcases face i.1 with e|e <;> rw [e] <;> simp [step_delta,side] <;> decide

theorem different (i : Ix) : retained i ≠ upper i := by
  intro h
  have u : level i.1 = level i.1+side (color i.1) := congrFun (site_injective h) 2
  have := side_ne (face i.1); omega

variable {s : Slide} {i : Ix} {k : ℕ} {x : ℤ}

theorem moved_not (s : Slide) (i : Ix) : moved i ∉ s.plane := by
  intro h
  have b : 3*color i.1-1 = 0 ∨ 3*color i.1-1 = 1 := (wall_mem.mp h).2.2.1
  have := face i.1
  omega

theorem grid_mem : i ∈ s.grid ↔ i.1 ≤ s.last ∧ i.2 < s.w := by
  have := s.pos
  simp only [grid,mem_product,mem_range,last]
  omega

theorem plane_mem {p : Cell} :
    site p ∈ s.plane ↔ 0 ≤ p 0 ∧ p 0 < s.w ∧ (p 1 = 0 ∨ p 1 = 1) ∧
      0 ≤ p 2 ∧ p 2 < s.N := by
  have := s.pos
  have := s.wide
  rw [plane,wall_mem]; omega

theorem plane_eq (s : Slide) : s.plane = s.grid.image old := by
  ext a
  constructor
  · intro h
    obtain ⟨p,rfl,y⟩ := wall_site h
    obtain ⟨l,r,_,c,d⟩ := plane_mem.mp h
    obtain ⟨k,f,u,v⟩ := s.exists_row c d y
    refine mem_image.mpr ⟨(k,(p 0).toNat),grid_mem.mpr ⟨f,?_⟩,?_⟩
    · dsimp; omega
    exact congrArg site (extCell (Int.toNat_of_nonneg l) v u)
  intro h
  obtain ⟨j,e,rfl⟩ := mem_image.mp h
  obtain ⟨b,c⟩ := grid_mem.mp e
  exact plane_mem.mpr ⟨Nat.cast_nonneg _,by change (j.2:ℤ) < s.w; omega,face _,s.good_level b⟩

def interior (s : Slide) (i : Ix) :=
  2 ≤ i.1 ∧ i.1+2 < 2*s.N ∧ s.t+2 ≤ i.2 ∧ i.2+(s.t+2) < s.w

theorem inner_ok (e : s.interior i) : s.inner i.1 i.2 := by
  unfold interior at e
  have := face i.1
  unfold inner band later side; omega

theorem active_ok (e : s.interior i) : s.active i.1 := by
  unfold interior at e
  have := face i.1
  unfold active targetZ level side; omega

theorem upper_in (e : s.interior i) : upper i ∈ s.plane := by
  unfold interior at e
  have f := face i.1
  rw [upper,plane_mem]
  simp only [px,py,pz,later,level,side]
  omega

theorem retained_in (e : s.interior i) : retained i ∈ s.plane := by
  unfold interior at e
  have f := face i.1
  rw [retained,station,plane_mem]
  simp only [px,py,pz,later,level,side]
  omega

end HP3D.Lower.Slide
