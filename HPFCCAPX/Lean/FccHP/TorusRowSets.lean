module

public import FccHP.TorusDegree

/-! Relate the directed edge sets of triangles to the three
coordinates used by the graph decoder. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}
variable {k' l' r' : Index n m} {c₀ : Selection (count n m)}
  {L : Finset (Fin m)} {A : Finset (Face n m)}

def readAt (M : Scheme n m) (x : Side × Index n m) := row M x.1 x.2

theorem readAt_inj (h : Full M) : Function.Injective (readAt M) := by
  rintro ⟨d,k⟩ ⟨u,l⟩ e
  change row M d k = row M u l at e
  have t := (row_link h d k).2
  rw [e,(row_link h u l).2] at t
  subst d
  obtain rfl := row_inj h u e
  rfl

theorem row_same {d u : Side} (h : Full M) :
    row M d k = row M u l ↔ d = u ∧ k = l := by
  change readAt M (d,k) = readAt M (u,l) ↔ _
  rw [(readAt_inj h).eq_iff,Prod.mk.injEq]

theorem row_in_face (h : Full M) (d : Side) :
    row M d k' ∈ face M k l r ↔
      (d = 0 ∧ k' = l) ∨ (d = 1 ∧ k' = r) ∨ (d = 2 ∧ k' = k) := by
  simp only [face,Finset.mem_insert,Finset.mem_singleton,row_same h]

theorem same_face (h : Full M) (e : face M k l r = face M k' l' r') :
    k = k' ∧ l = l' ∧ r = r' := by
  have a : row M 0 l ∈ face M k' l' r' := by rw [← e]; simp [face]
  have b : row M 1 r ∈ face M k' l' r' := by rw [← e]; simp [face]
  have c : row M 2 k ∈ face M k' l' r' := by rw [← e]; simp [face]
  simp [row_in_face h] at a b c
  exact ⟨c,a,b⟩

theorem collide (h : Full M) (x : e ∈ face M k l r) (y : e ∈ face M k' l' r') :
    k = k' ∨ l = l' ∨ r = r' := by
  simp only [face,Finset.mem_insert,Finset.mem_singleton] at x
  rcases x with rfl|rfl|rfl <;> simp [row_in_face h] at y <;> simp [y]

theorem face_card (h : Full M) (k l r : Index n m) :
    (face M k l r).card = 3 := by
  have a : row M 0 l ∉ ({row M 1 r,row M 2 k} : Face n m) := by simp [row_same h]
  have b : row M 1 r ∉ ({row M 2 k} : Face n m) := by simp [row_same h]
  rw [face,Finset.card_insert_of_notMem a,Finset.card_insert_of_notMem b,Finset.card_singleton]

end FccHP.Torus
