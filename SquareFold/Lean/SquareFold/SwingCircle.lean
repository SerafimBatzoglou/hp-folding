module

public import SquareFold.SwingList

/-! Rotate four consecutive blocks of alternating types. Both
orders at a change of orientation and either single outside block
are then available to the drawing theorem. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {i : Bool} {n : ℤ} {T A B C D : Finset ℤ}

def shift (n : ℤ) (A : Finset ℤ) := A.image (· + n)

theorem shift_card (n : ℤ) (A : Finset ℤ) : (shift n A).card = A.card :=
  Finset.card_image_of_injective _ (by intro x y e; dsimp at e; omega)

theorem Before.disjoint (h : Before A B) : Disjoint A B :=
  Finset.disjoint_left.mpr fun x p q => (lt_irrefl x) (h x p x q)

theorem Before.rotate (t : Tight n T) (a : A ⊆ T) (d : D ⊆ T) (h : Before A D) :
    Before D (shift n A) := by
  intro y j z e
  obtain ⟨x,k,rfl⟩ := Finset.mem_image.mp e
  have := (t _ (a k) _ (d j) (h x k y j)).2
  omega

theorem Tight.rotate (t : Tight n T) (ev : n%2 = 0)
    (a : A ⊆ T) (u : B ⊆ T) (h : Before A B) : Tight n (B ∪ shift n A) := by
  intro x hx y hy lt
  rcases Finset.mem_union.mp hx with p|p <;> rcases Finset.mem_union.mp hy with q|q
  · exact t x (u p) y (u q) lt
  · obtain ⟨z,e,rfl⟩ := Finset.mem_image.mp q
    obtain ⟨⟨l,k⟩,r⟩ := t _ (a e) _ (u p) (h z e x p)
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  · exact (not_lt.mpr (Before.rotate t a u h y q x p).le lt).elim
  obtain ⟨z,e,rfl⟩ := Finset.mem_image.mp p
  obtain ⟨v,k,rfl⟩ := Finset.mem_image.mp q
  obtain ⟨⟨l,g⟩,r⟩ := t z (a e) v (a k) (by omega)
  exact ⟨⟨by omega,by omega⟩,by omega⟩

structure Four (b : Board w) (i : Bool) (T A B C D : Finset ℤ) : Prop where
  tight : Tight b.n T
  a : Group b T i A
  u : Group b T (!i) B
  c : Group b T i C
  d : Group b T (!i) D
  ab : Before A B
  ac : Before A C
  ad : Before A D
  bc : Before B C
  bd : Before B D
  cd : Before C D

namespace Four
variable (h : Four b i T A B C D)
include h

theorem rotate : Four b (!i) (B ∪ C ∪ D ∪ shift b.n A) B C D (shift b.n A) := by
  have sub : B ∪ C ∪ D ⊆ T := Finset.union_subset (Finset.union_subset h.u.1 h.c.1) h.d.1
  have sep : Before A (B ∪ C ∪ D) := by
    intro x hx y hy
    simp only [Finset.mem_union] at hy
    rcases hy with (p|p)|p
    · exact h.ab _ hx _ p
    · exact h.ac _ hx _ p
    exact h.ad _ hx _ p
  refine ⟨h.tight.rotate b.even h.a.1 sub sep,
    ⟨by intro x hx; simp [hx],h.u.2⟩,⟨by intro x hx; simp [hx],?_⟩,
    ⟨by intro x hx; simp [hx],h.d.2⟩,⟨Finset.subset_union_right,?_⟩,
    h.bc,h.bd,Before.rotate h.tight h.a.1 h.u.1 h.ab,
    h.cd,Before.rotate h.tight h.a.1 h.c.1 h.ac,Before.rotate h.tight h.a.1 h.d.1 h.ad⟩
  · simpa using h.c.2
  intro x hx
  obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp hx
  simpa using (h.a.2 _ j).plus

theorem mixed :
    ∃ f : Fold w, 2*((min A.card D.card:ℕ)+(min B.card C.card:ℕ):ℤ) ≤ paid f b.sites :=
  together h.tight h.a h.d h.u h.c h.ab h.cd h.ad h.bc

theorem single :
    ∃ f : Fold w, 2*(min A.card (B.card+D.card):ℤ) ≤ paid f b.sites := by
  have group : Group b T (!i) (B ∪ D) := by
    refine ⟨Finset.union_subset h.u.1 h.d.1,fun x p => ?_⟩
    exact (Finset.mem_union.mp p).elim (h.u.2 x) (h.d.2 x)
  have sep : Before A (B ∪ D) :=
    fun x p y q => (Finset.mem_union.mp q).elim (h.ab x p y) (h.ad x p y)
  obtain ⟨f,k⟩ := pay (fun _ j => valid h.tight h.a group sep j) (ordered h.tight h.a group)
  rw [size,Finset.card_union_of_disjoint h.bd.disjoint] at k
  exact ⟨f,by omega⟩

end Four
end SquareFold.Swing
