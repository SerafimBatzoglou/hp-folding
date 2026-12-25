module

public import FccHP.TorusRowSets

/-! A packing by edge IDs gives a disjoint family of actual vertex
triangles, with one member per selected center. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}
variable {k' l' r' : Index n m} {c₀ : Selection (count n m)}
  {L : Finset (Fin m)} {A : Finset (Face n m)}

def centers (c : Selection (count n m)) := Finset.univ.filter (fun k => (c k).isSome)

def atCenter (M : Scheme n m) (c : Selection (count n m)) (k : Index n m) :=
  match c k with
  | none => ∅
  | some (l,r) => face M k l r

def chosen (M : Scheme n m) (c : Selection (count n m)) :=
  (centers c).image (atCenter M c)

theorem selected (a : k ∈ centers (n := n) (m := m) c₀) : ∃ l r, c₀ k = some (l,r) := by
  obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp a).2
  exact ⟨_,_,e⟩

theorem chosen_iff : F ∈ chosen M c₀ ↔ ∃ k l r, c₀ k = some (l,r) ∧ F = face M k l r := by
  rw [chosen,Finset.mem_image]
  constructor
  · rintro ⟨k,a,rfl⟩
    obtain ⟨l,r,h⟩ := selected a
    exact ⟨k,l,r,h,by simp [atCenter,h]⟩
  · rintro ⟨k,l,r,h,rfl⟩
    exact ⟨k,by simp [centers,h],by simp [atCenter,h]⟩

theorem chosen_card (h : Full M) (c₀ : Selection (count n m)) :
    (chosen M c₀).card = c₀.size := by
  apply Finset.card_image_of_injOn
  intro k a l b e
  obtain ⟨x,y,d⟩ := selected a
  obtain ⟨u,v,z⟩ := selected b
  simp only [atCenter,d,z] at e
  exact (same_face h e).1

structure Packed (M : Scheme n m) (A : Finset (Face n m)) : Prop where
  legal : ∀ F ∈ A, Triangle M F
  unique : ∀ {F H e}, F ∈ A → H ∈ A → e ∈ F → e ∈ H → F = H

theorem packed (h : Full M) (ok : (graph M).Packing c₀) : Packed M (chosen M c₀) := by
  constructor
  · intro F t
    obtain ⟨k,l,r,a,rfl⟩ := chosen_iff.mp t
    exact forms_tri h (ok.forms _ _ _ a)
  · intro F H e x y v w
    obtain ⟨k,l,r,a,rfl⟩ := chosen_iff.mp x
    obtain ⟨k',l',r',b,rfl⟩ := chosen_iff.mp y
    by_cases same : k = k'
    · subst k'
      rw [a] at b
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj b)
      rfl
    obtain ⟨u,t⟩ := ok.separate _ _ same _ _ _ _ a b
    exact ((collide h v w).elim same (fun l => l.elim u t)).elim

end FccHP.Torus
