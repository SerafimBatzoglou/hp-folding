module

public import CubicHP.Levels

/-! The edges of one cube give a common connected route. Only edge
points with one free tangent are needed, so it suffices to connect
them all to the positive corner. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

def Extreme (r t : ℤ) := t = r ∨ t = -r
def Rim (r : ℤ) : Set Cell := {x | Inside r x ∧ ∃ i j, i ≠ j ∧ Extreme r (x i) ∧ Extreme r (x j)}

variable {x : Cell} {r t : ℤ} {f : Face}

theorem Rim.unique (a : x ∈ Rim r) (b : x ∈ Rim t) : r = t := by
  obtain ⟨p,i,_,_,d,_⟩ := a
  obtain ⟨q,j,_,_,e,_⟩ := b
  have := p j
  have := q i
  unfold Extreme at *
  omega

theorem Rim.outside (a : x ∈ Rim r) (lt : t < r) : ¬Inside t x := by
  obtain ⟨_,i,_,_,d,_⟩ := a
  intro h
  have := h i
  unfold Extreme at *
  omega

theorem Face.Dominant.not_rim (p : f.Dominant x) (r : ℤ) : x ∉ Rim r := by
  rintro ⟨a,i,j,ne,h,k⟩
  have t := a f.axis
  have b : f.height x ≤ r := by unfold height sign; split <;> omega
  have same (d : Axis) (e : Extreme r (x d)) : d = f.axis := by
    by_contra n
    have := p.2 d n
    unfold Extreme at e
    omega
  exact ne ((same i h).trans (same j k).symm)

namespace Face

theorem edge_b (f : Face) {r u : ℤ} (h : -r ≤ u ∧ u ≤ r) :
    f.atLevel r u r ∈ Rim r := by
  refine ⟨f.level_inside (by omega) h (by omega),f.axis,f.c,f.ac,?_,?_⟩
  · simp only [at_a,sign,Extreme]
    split <;> simp
  · exact Or.inl (f.at_c ..)

theorem edge_a (f : Face) {r t : ℤ} (h : -r ≤ t ∧ t ≤ r) :
    f.atLevel t r r ∈ Rim r :=
  ⟨f.level_inside h (by omega) (by omega),f.b,f.c,f.bc,Or.inl (f.at_b ..),Or.inl (f.at_c ..)⟩

theorem corner (f : Face) {r u : ℤ} (h : -r ≤ u ∧ u ≤ r) :
    Reach (Rim r) (f.atLevel r u r) (fun _ => r) := by
  have lane := Reach.line (fun k => f.atLevel r k r) (fun _ => f.step_lane ..)
    h.2 (fun k a b => f.edge_b (by omega : -r ≤ k ∧ k ≤ r))
  have goal : f.atLevel (f.sign r) r r = fun _ => r := by
    funext i
    rcases f.axes i with rfl|rfl|rfl <;> simp
  rw [← goal]
  have e : f.sign r ≤ r := by unfold sign; split <;> omega
  have t : -r ≤ f.sign r := by unfold sign; split <;> omega
  exact lane.trans (Reach.line (fun k => f.atLevel k r r) (fun _ => f.step_level ..)
    e (fun k _ _ => f.edge_a (by omega : -r ≤ k ∧ k ≤ r))).symm

end Face
end CubicHP.Ratio.Grid
