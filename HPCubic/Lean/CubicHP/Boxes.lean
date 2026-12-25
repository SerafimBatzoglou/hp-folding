module

public import CubicHP.Exterior

/-! A family of translated boxes whose projections on each coordinate
axis are disjoint. One exit per boundary site, including edges and corners. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

theorem Face.height_sub (f : Face) (x y : Cell) :
    f.height (x-y) = f.height x - f.height y := by
  simp only [height,Pi.sub_apply,sign]
  split <;> omega

theorem Inside.face {r : ℤ} {x : Cell} (a : Inside r x) (f : Face) :
    -r ≤ f.height x ∧ f.height x ≤ r := by
  have := a f.axis
  unfold Face.height Face.sign
  split <;> omega

theorem boundary_face {r : ℤ} {x : Cell} (h : Inside r x) (e : ¬Inside (r-1) x) :
    ∃ f : Face, f.height x = r := by
  obtain ⟨i,t⟩ := not_forall.mp e
  have := h i
  by_cases eq : x i = r
  · exact ⟨⟨i,true⟩,eq⟩
  exact ⟨⟨i,false⟩,show -x i = r by omega⟩

structure Bank (I : Type) (r B : ℤ) where
  center : I → Cell
  bounds : ∀ i x, Inside r (x - center i) → Inside (B-2) x
  separate : ∀ i j (d : Axis) (t : ℤ),
    (-r ≤ t - center i d ∧ t - center i d ≤ r) →
    (-r ≤ t - center j d ∧ t - center j d ≤ r) → i = j

namespace Bank

variable {I : Type} {r B : ℤ} (A : Bank I r B)

def protectedSet : Set Cell := {x | ∃ i, Inside r (x - A.center i)}

def border : Set Cell := {x | ∃ i, Inside r (x - A.center i) ∧ ¬Inside (r-1) (x - A.center i)}

abbrev Gate := {x // x ∈ A.border}

theorem protected_inside : A.protectedSet ⊆ cube B := by
  rintro x ⟨i,h⟩
  exact mem_cube.mpr ((A.bounds i x h).mono (by omega))

theorem index_eq {i j : I} {x : Cell}
    (a : Inside r (x - A.center i)) (b : Inside r (x - A.center j)) : i = j :=
  A.separate i j 0 (x 0) (a 0) (b 0)

variable {A} (g : A.Gate)

noncomputable def index : I := g.property.choose

theorem box : Inside r (g.val - A.center (index g)) := g.property.choose_spec.1

theorem edge : ¬Inside (r-1) (g.val - A.center (index g)) := g.property.choose_spec.2

noncomputable def face := (boundary_face (box g) (edge g)).choose

theorem height_eq : (face g).height (g.val - A.center (index g)) = r :=
  (boundary_face (box g) (edge g)).choose_spec

theorem bound : Inside (B-2) g.val := A.bounds _ _ (box g)

noncomputable def port : Outlet B where
  f := face g
  u := g.val (face g).b
  v := g.val (face g).c
  lane := by have := bound g (face g).b; omega
  tail := by have := bound g (face g).c; omega

def arm : Set Cell := {x | (face g).height g.val ≤ (face g).height x ∧
  (face g).height x ≤ B ∧ ∀ d, d ≠ (face g).axis → x d = g.val d}

theorem arm_open {x : Cell} (h : x ∈ arm g) :
    r ≤ (face g).height (x - A.center (index g)) := by
  have a := height_eq g
  rw [Face.height_sub] at a ⊢
  have := h.1
  omega

theorem arm_fixed {x : Cell} (h : x ∈ arm g) {d : Axis} (e : d ≠ (face g).axis) :
    -r ≤ x d - A.center (index g) d ∧ x d - A.center (index g) d ≤ r := by
  rw [h.2.2 d e]
  exact box g d

theorem arm_inside {x : Cell} (h : x ∈ arm g) : Inside B x := by
  have a := (bound g).face (face g)
  obtain ⟨p,q,t⟩ := h
  intro i
  by_cases e : i = (face g).axis
  · subst i
    simp only [Face.height,Face.sign] at a p q
    split at a <;> rename_i he <;> simp [he] at p q <;> omega
  rw [t _ e]
  have := bound g i
  omega

theorem arm_port : (port g).tip ∈ arm g := by
  have h := (bound g).face (face g)
  unfold arm port Outlet.tip
  simp only [Set.mem_ofPred_eq,Face.at_h]
  refine ⟨by omega,le_rfl,fun d e => ?_⟩
  rcases (face g).axes d with l|rfl|rfl
  · contradiction
  · simp
  · simp

theorem arm_path : Reach (arm g) g.val (port g).tip := by
  have h := (bound g).face (face g)
  have p := Reach.line (s := arm g)
    (fun t => (face g).atLevel t (g.val (face g).b) (g.val (face g).c))
    (fun _ => (face g).step_level ..) (by omega : (face g).height g.val ≤ B)
  rw [Face.restore] at p
  apply p
  intro i lo hi
  refine ⟨by simpa,by simpa,fun d e => ?_⟩
  rcases (face g).axes d with l|rfl|rfl
  · contradiction
  · simp
  · simp

end Bank
end CubicHP.Ratio.Grid
