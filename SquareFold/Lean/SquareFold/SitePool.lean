module

public import SquareFold.SiteSeparation

/-! Lift each owner's entire list without duplicating or dropping
a site. The origin for an incoming transfer is one lap earlier in
each inward coordinate. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units

def Anchor (P : ℤ → Prop) (a x : ℤ) := ∀ i, P (a+i) → P (x+i)

def lifted (s t : Finset ℤ) (n a x : ℤ) :=
  (pool s t a).image fun z => x+travel n a z

variable {s t : Finset ℤ} {k n a c u v z x y : ℤ} {P : ℤ → Prop} {p : ℤ × ℤ}
  {w : Word} {b : Board w}

theorem Anchor.earlier (h : Anchor P a x) (f : Frame s t n P) : Anchor P a (x-n) := by
  intro i g
  rw [show x-n+i=x+i-n by omega,f.back]
  exact h i g

theorem Frame.anchors (f : Frame s t n P) (k : ℤ) (p : ℤ × ℤ) :
    Anchor P p.1 (lx s t n k p) ∧ Anchor (fun i => P (-1-i)) (-1-p.2) (ly s t n k p) := by
  constructor
  · unfold lx left axis
    split
    · intro j h
      rw [show p.1+n+j=p.1+j+n by omega,f.shift]
      exact h
    exact fun _ h => h
  unfold ly right axis
  split
  · intro j h
    rw [show -1-(-1-(-1-p.2)+n) = -1-p.2-n by omega]
    exact Anchor.earlier (P := fun i => P (-1-i)) (a := -1-p.2) (fun _ h => h) f.swap j h
  rw [sub_sub_cancel]
  exact fun _ h => h

theorem mem_lifted : u ∈ lifted s t n a x ↔ ∃ z, Owned s t a z ∧ x+travel n a z=u := by
  simp only [lifted,Finset.mem_image,in_pool]

theorem Frame.count (f : Frame s t n P) (a x : ℤ) :
    (lifted s t n a x).card = (pool s t a).card := by
  apply Finset.card_image_of_injOn
  intro z hz v hv e
  have i := (in_pool.mp hz).carrier_mem
  have j := (in_pool.mp hv).carrier_mem
  have := f.spread _ i _ j
  have := f.spread _ j _ i
  change x+travel n a z=x+travel n a v at e
  unfold travel at e
  split_ifs at e <;> omega

theorem Owned.hit (o : Owned s t a z) (f : Frame s t n P) (h : Anchor P a x) :
    P (x+travel n a z) := by
  apply h
  have := f.hit z o.carrier_mem
  unfold travel
  split
  · simpa
  rw [show a+(z-a+n)=z+n by omega,f.shift]
  exact this

theorem leave (f : Frame s t n P) (i : a ∈ heads s) (h : u ∈ lifted s t n a x) :
    Turn (x+extra s a) u := by
  obtain ⟨z,o,rfl⟩ := mem_lifted.mp h
  have := o.leave f i
  have := (o.distance f i).2.2
  have := extra_cases s a
  unfold Turn
  omega

theorem arrive (f : Frame s t n P) (i : a ∈ heads s) (j : c ∈ heads s)
    (h : u ∈ lifted s t n a x) (l : Forward n a c (y-x)) : Turn u y := by
  obtain ⟨z,o,rfl⟩ := mem_lifted.mp h
  have := o.before f i j l.pos l.jump
  unfold Turn
  omega

theorem Frame.volume_eq (f : Frame s t n P) (p : ℤ × ℤ) (x y : ℤ) :
    volume s t p = Rectangle.size (lifted s t n p.1 x) (lifted t s n (-1-p.2) y) := by
  rw [Rectangle.size,f.count,f.swap.count,volume]

theorem rectangle (f : Frame s t b.n b.hit) (hi : 0 < volume s t p)
    (i : Anchor b.hit p.1 x) (j : Anchor b.right (-1-p.2) y)
    (all : ∀ z v, Owned s t p.1 z → Owned t s (-1-p.2) v →
      Safe b.n (x+travel b.n p.1 z) (y+travel b.n (-1-p.2) v)) :
    Rectangle b (lifted s t b.n p.1 x) (lifted t s b.n (-1-p.2) y) := by
  rw [f.volume_eq p x y,Rectangle.size] at hi
  refine ⟨Finset.card_pos.mp (by omega),Finset.card_pos.mp (by omega),?_⟩
  intro u hu v hv
  obtain ⟨a,l,rfl⟩ := mem_lifted.mp hu
  obtain ⟨c,r,rfl⟩ := mem_lifted.mp hv
  obtain ⟨m,n,o⟩ := all a c l r
  exact ⟨l.hit f i,r.hit f.swap j,m,n,o⟩

end SquareFold.Sites
