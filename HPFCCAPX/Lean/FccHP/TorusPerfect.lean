module

public import FccHP.TorusCover

/-! Reindex the exact cover by AC edges in the decoder's format. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}
variable {k' l' r' : Index n m} {c₀ : Selection (count n m)}
  {L : Finset (Fin m)} {A : Finset (Face n m)}

theorem perfect_packing (full : Full M) (h : Matching M L) (perfect : L.card = n) :
    ∃ c, (graph M).Packing c ∧ c.size = count n m := by
  have ex (k : Index n m) : ∃ l r, (graph M).Forms k l r ∧ Use M L (face M k l r) := by
    obtain ⟨F,⟨u,m⟩,_⟩ := cover_all h perfect (e := row M 2 k) (row_link full 2 k).1
    obtain ⟨k',l,r,f,rfl⟩ := u.real.indices
    have e : k = k' := by simpa [row_in_face full] using m
    subst k'
    exact ⟨l,r,f,u⟩
  choose left right ok using ex
  let c : Selection (count n m) := fun k => some (left k,right k)
  have sep (k j : Index n m) (ne : k ≠ j) {e : Arc n m}
      (a : e ∈ face M k (left k) (right k))
      (b : e ∈ face M j (left j) (right j)) : False := by
    have l := (ok k).2
    have u := (ok j).2
    have t := cover_all h perfect (e := e) (l.real.link a)
    exact ne (same_face full (t.unique ⟨l,a⟩ ⟨u,b⟩)).1
  refine ⟨c,⟨?_,?_⟩,by simp [Selection.size,c]⟩
  · intro k l r a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj a)
    exact (ok k).1
  · intro k j ne l r l' r' a b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj a)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj b)
    constructor
    · intro e
      exact sep k j ne (e := row M 0 (left k)) (by simp [face]) (by simp [face,e])
    · intro e
      exact sep k j ne (e := row M 1 (right k)) (by simp [face]) (by simp [face,e])

end FccHP.Torus
