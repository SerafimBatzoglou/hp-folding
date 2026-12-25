module

public import SquareFold.SiteTravel

/-! A head of the other color certifies the available distance.
An isolated site and its representative differ by at most two. -/
@[expose] public section
namespace SquareFold.Sites
open SquareFold.Units

structure Span (n a c g : ℤ) : Prop where
  pos : 0 < g
  far : g < n
  hop : g = gap a c ∨ g = gap a c + n

variable {s t : Finset ℤ} {n a c g z u v r x y : ℤ} {P : ℤ → Prop}

theorem Span.symm (h : Span n a c g) : Span n c a g :=
  ⟨h.pos,h.far,by have := h.hop; unfold gap at *; omega⟩

theorem Span.unique (h : Span n a c g) (j : Span n a r g) (f : Frame s t n P)
    (i : c ∈ heads t) (k : r ∈ heads t) : r=c := by
  have := f.swap.width (head_mem i) (head_mem k)
  have := f.swap.width (head_mem k) (head_mem i)
  have := h.hop
  have := j.hop
  unfold gap at *
  omega

theorem Owned.witness (o : Owned s t a z) (f : Frame s t n P) (i : a ∈ heads s) :
    ∃ r ∈ heads t, ∃ u, Span n a r u ∧
      (u = travel n a z ∨ (u = travel n a z+2 ∧ r ∈ pairs t)) := by
  let r := rep t (-1-z)
  have j : r ∈ heads t := rep_mem o.mem
  have e := (rep_eq j).mp (rfl : rep t (-1-z) = r)
  have d := o.distance f i
  have hop : travel n a z = z-a ∨ travel n a z = z-a+n := by
    unfold travel
    split <;> simp
  refine ⟨r,j,?_⟩
  rcases e with h|⟨b,h⟩
  · exact ⟨_,⟨by omega,by omega,by unfold gap; omega⟩,Or.inl rfl⟩
  exact ⟨_,⟨by omega,by omega,by unfold gap; omega⟩,Or.inr ⟨rfl,b⟩⟩

theorem Span.certify (h : Span n a c g) (j : Span n a r u)
    (f : Frame s t n P) (i : c ∈ heads t) (k : r ∈ heads t)
    (o : Owned t s c v) (len : x = g ∨ x = g+n) (pos : 0 < x-u) (ub : x-u ≤ n) :
    3 ≤ x-u-travel n c v := by
  apply (o.before f.swap i k pos _).1
  have := f.swap.width (head_mem i) (head_mem k)
  have := f.swap.width (head_mem k) (head_mem i)
  have := h.hop
  have := j.hop
  unfold gap at *
  omega

theorem Span.interior (h : Span n a c g) (f : Frame s t n P)
    (i : a ∈ heads s) (j : c ∈ heads t)
    (l : Owned s t a z) (w : Owned t s c v) (room : travel n a z+2 < g) :
    3 ≤ g-travel n a z-travel n c v := by
  obtain ⟨r,k,u,m,e⟩ := l.witness f i
  have := h.far
  have := m.pos
  have := h.certify m f j k w (Or.inl rfl) (by omega) (by omega)
  omega

theorem Span.exterior (h : Span n a c g) (f : Frame s t n P)
    (i : a ∈ heads s) (j : c ∈ heads t)
    (l : Owned s t a z) (w : Owned t s c v)
    (adj : ∀ r ∈ heads t, ∀ u, Span n a r u → g ≤ u) :
    3 ≤ g+n-travel n a z-travel n c v ∧ 3 ≤ travel n a z+travel n c v-g := by
  obtain ⟨r,k,u,m,e⟩ := l.witness f i
  have lo := adj r k u m
  have := h.pos
  have := m.far
  have := h.certify m f j k w (Or.inr rfl) (by omega) (by omega)
  refine ⟨by omega,?_⟩
  have := (w.distance f.swap j).1
  have parity := (l.distance f i).2.2
  have odd := f.opposite (head_mem i) (head_mem j)
  have := h.hop
  have := f.even
  by_cases same : g = u
  · subst u
    have eq := h.unique m f j k
    subst r
    have := w.leave f.swap j
    rcases e with e|⟨e,b⟩
    · omega
    have eq : extra t c=2 := ite_eq_left b
    omega
  omega

end SquareFold.Sites
