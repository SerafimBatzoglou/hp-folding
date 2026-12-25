module

public import HP3D.SkewJoint

/-! Express a row as a disjoint concatenation of one- and two-site columns, with the exact sites used in the volume bound. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def top (b : Bool) : ℤ := if b then 0 else 1
def height (b : Bool) : ℕ := if b then 1 else 2

def column (z X : ℤ) (b : Bool) : Set Cell :=
  {v | v=foot z X 0 ∨ b=false ∧ v=foot z X 1}

def area (l : List Bool) (z X : ℤ) : Set Cell := {v | site v ∈ used l z X}

variable {v : Cell} {z X Y : ℤ} {l : List Bool} {a b : Bool}

theorem distinct_foot (h : foot z X 0=foot z Y 0) : X=Y := (inject (congrArg site h)).1

@[simp] theorem same_foot {x y : ℤ} :
    foot z X x=foot z Y y ↔ X=Y ∧ x=y := by
  exact ⟨fun e => inject (congrArg site e),by rintro ⟨rfl,rfl⟩; rfl⟩

theorem apart (e : X ≠ Y) : Disjoint (column z X a) (column z Y b) := by
  apply Set.disjoint_left.mpr
  rintro _ (rfl|⟨_,rfl⟩) <;> simp [column,e]

theorem area_mem : v ∈ area l z X ↔
    ∃ i : ℕ, i < l.length ∧ (v=foot z (X+i) 0 ∨ l[i]?=some false ∧ v=foot z (X+i) 1) := by
  simp only [area,Set.mem_ofPred_eq,mem_used,site_injective.eq_iff,eq_comm (a:=v)]

@[simp] theorem empty_area (z X : ℤ) : area [] z X=∅ := by ext; simp [area_mem]

theorem area_cons (a : Bool) (l : List Bool) (z X : ℤ) :
    area (a::l) z X = column z X a ∪ area l z (X+1) := by
  ext v
  rw [area_mem,Set.mem_union,area_mem,List.length_cons]
  constructor
  · rintro ⟨_|i,h,y⟩
    · left; simpa [column] using y
    right
    exact ⟨i,by omega,by rwa [show X+1+i=X+((i+1:ℕ):ℤ) by omega]⟩
  rintro (b|⟨i,h,y⟩)
  · exact ⟨0,by omega,by simpa [column] using b⟩
  exact ⟨i+1,by omega,by rwa [show X+((i+1:ℕ):ℤ)=X+1+i by omega]⟩

theorem area_append (l u : List Bool) (z X : ℤ) :
    area (l++u) z X = area l z X ∪ area u z (X+l.length) := by
  induction l generalizing X with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append,area_cons,ih,area_cons,Set.union_assoc,List.length_cons,
      show X+1+l.length=X+((l.length+1:ℕ):ℤ) by omega]

theorem area_apart {u : List Bool} (g : X+l.length ≤ Y) :
    Disjoint (area l z X) (area u z Y) := by
  apply Set.disjoint_left.mpr
  intro v x y
  obtain ⟨i,h,rfl|⟨_,rfl⟩⟩ := area_mem.mp x <;>
    obtain ⟨j,b,e|⟨_,e⟩⟩ := area_mem.mp y <;> rw [same_foot] at e <;> omega

end HP3D.Profile.Runs.Skew
