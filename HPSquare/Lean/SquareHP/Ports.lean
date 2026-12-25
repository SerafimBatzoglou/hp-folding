module

public import SquareHP.Transport

/-! Vertices of the incidence graph are the page components. For every arm
    r a height on these vertices changes by one along r and is constant on
    all other arms. This separates the endpoints even after contraction. -/
@[expose] public section
namespace SquareHP
variable {w : Word} {n : ℕ}

def Fold.page (f : Fold w) (i j : Idx w) := decide (f.onLeft i j)

theorem Fold.page_swap (f : Fold w) (tail : Tailed w) {i j : Idx w}
    (hi : i ∈ hs w) (m : j ∈ f.mates i) : f.page i j = f.page j i := by
  simp only [page, f.page_symm tail hi m]

namespace Arms
variable (A : Arms w n) (f : Fold w)

def Link (u v : Fin n × Bool) : Prop :=
  ∃ i ∈ hs w, ∃ j ∈ f.mates i, u = (A.label i, f.page i j) ∧ v = (A.label j, f.page i j)

def Node := Quot (A.Link f)

def port (a : Fin n) (p : Bool) : A.Node f := Quot.mk (A.Link f) (a,p)

theorem contact {i j : Idx w} (hi : i ∈ hs w) (m : j ∈ f.mates i) :
    A.port f (A.label i) (f.page i j) = A.port f (A.label j) (f.page i j) :=
  Quot.sound (show A.Link f _ _ from ⟨i,hi,j,m,rfl,rfl⟩)

noncomputable def potential (r a : Fin n) : ℤ := by
  classical
  exact if h : ∃ d, A.Transport f r r a d then h.choose else 0

theorem potential_diff {r a b : Fin n} {d : ℤ} (h : A.Transport f r a b d)
    (off : a ≠ r → b ≠ r → d = 0) :
    A.potential f r b = A.potential f r a + d := by
  classical
  by_cases ha : ∃ k, A.Transport f r r a k
  · have hb : ∃ k, A.Transport f r r b k := ⟨_,ha.choose_spec.trans h⟩
    rw [potential,potential,dite_eq_left hb,dite_eq_left ha]
    exact hb.choose_spec.unique (ha.choose_spec.trans h)
  · have hb : ¬∃ k, A.Transport f r r b k := by
      rintro ⟨k,g⟩
      exact ha ⟨_,g.trans h.symm⟩
    have na : a ≠ r := by rintro rfl; exact ha ⟨_,Transport.refl _ _⟩
    have nb : b ≠ r := by rintro rfl; exact hb ⟨_,Transport.refl _ _⟩
    rw [potential,potential,dite_eq_right ha,dite_eq_right hb,off na nb,add_zero]

noncomputable def level (r : Fin n) (u : Fin n × Bool) : ℤ :=
  A.potential f r u.1 + point u.1 r (if u.2 then 1 else 0)

theorem equal_level (tail : Tailed w) (r : Fin n) (u v : Fin n × Bool)
    (h : A.Link f u v) : A.level f r u = A.level f r v := by
  obtain ⟨i,hi,j,m,rfl,rfl⟩ := h
  have t := A.potential_diff f (A.move f tail hi m r) (by
    intro a b
    simp [point,a,b])
  have e : (if f.page i j then (1 : ℤ) else 0) = f.mark i j := by
    simp [Fold.page,Fold.mark]
  simp only [level,e]
  omega

noncomputable def height (tail : Tailed w) (r : Fin n) : A.Node f → ℤ :=
  Quot.lift (A.level f r) (A.equal_level f tail r)

theorem height_port (tail : Tailed w) (r a : Fin n) (p : Bool) :
    A.height f tail r (A.port f a p) =
    A.potential f r a + point a r (if p then 1 else 0) := rfl

theorem rise (tail : Tailed w) (r : Fin n) :
    A.height f tail r (A.port f r true) = A.height f tail r (A.port f r false) + 1 := by
  simp [height_port,point]

theorem flat (tail : Tailed w) {a r : Fin n} (ne : a ≠ r) :
    A.height f tail r (A.port f a true) = A.height f tail r (A.port f a false) := by
  simp [height_port,point,ne]

theorem distinct (tail : Tailed w) (r : Fin n) : A.port f r false ≠ A.port f r true := by
  intro e
  have h := A.rise f tail r
  rw [e] at h
  omega

end Arms
end SquareHP
