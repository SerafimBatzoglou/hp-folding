module

public import SquareFold.Transfer

/-! Interpret a successful local test as a segment with its specified
advances, output rays and price. -/
@[expose] public section
namespace SquareFold.Circle
open Rung

structure Marked (R : ℤ) (M : ℤ → Prop) (z : Data) : Prop where
  left : M 0
  right : M R
  x : M z.d
  y : M (R-z.e)
  u : M z.a
  v : M (R-z.c)

structure Built (n R : ℤ) (M : ℤ → Prop) (i o : Mask) (z : Data) (k : ℕ) where
  seg : Segment n R M i.rays k
  left : seg.d = z.d
  right : seg.e = z.e
  output : seg.output = o.rays

variable {n R : ℤ} {M : ℤ → Prop} {i o : Mask} {z t : Data} {k l : ℕ}

def Built.ofPrice (p : Segment n R M i.rays k)
    (a : p.d = z.d) (b : p.e = z.e) (r : p.output = o.rays)
    (price : k = l) : Built n R M i o z l := by
  subst l
  exact ⟨p,a,b,r⟩

def build (q : Rule) (ok : Rule.valid i z q) (m : Marked R M z)
    (room : z.d+z.e < R) (outer : R < n) :
    Built n R M i (Rule.out i z q) z (Rule.bonus z q + Layer.point (R-z.d-z.e)) := by
  have ab : z.a+z.b=z.d := by unfold Data.b; omega
  have cf : z.c+z.f=z.e := by unfold Data.f; omega
  have dx : z.d-2+2=z.d := by omega
  have ey : z.e-2+2=z.e := by omega
  cases q <;> simp only [Rule.valid,Rule.oddArm,Rule.evenPair,Rule.plus] at ok
  · obtain ⟨a,b,c,d⟩ := ok
    exact .ofPrice (Segment.evenLink i.rays a b c d room outer m.x m.y)
      rfl rfl rfl (Nat.zero_add _).symm
  · obtain ⟨a,b,c,d⟩ := ok
    exact .ofPrice (Segment.longLink (h := 3) i.rays (by decide) a b c d room outer m.x m.y)
      rfl rfl rfl (Nat.zero_add _).symm
  · obtain ⟨a,b,c,d⟩ := ok
    exact .ofPrice (Segment.longLink (h := 4) i.rays (by decide) a b c d room outer m.x m.y)
      rfl rfl rfl (Nat.zero_add _).symm
  · obtain ⟨a,b,c,d,f,g⟩ := ok
    exact ⟨Segment.switched i.rays a b c d f g room outer m.left m.right m.x m.y,rfl,rfl,rfl⟩
  · obtain ⟨⟨a,b,c,d⟩,f,g⟩ := ok
    exact ⟨Segment.rightward i.rays a b c d f g room outer m.right m.x m.y,rfl,rfl,rfl⟩
  · obtain ⟨⟨a,b,c,d⟩,f,g⟩ := ok
    exact ⟨Segment.leftward i.rays a b c d f g room outer m.left m.x m.y,rfl,rfl,rfl⟩
  · obtain ⟨f,⟨a,b,c,d⟩,g,h⟩ := ok
    exact .ofPrice (Segment.hookLeft i.rays f a b c d g h (by omega) outer m.left m.u
      (ab.symm ▸ m.x) m.y) ab rfl rfl (by rw [ab]; rfl)
  · obtain ⟨f,⟨a,b,c,d⟩,g,h⟩ := ok
    exact .ofPrice (Segment.hookRight i.rays f a b c d g h (by omega) outer m.right m.v
      (cf.symm ▸ m.y) m.x) rfl cf rfl (by rw [cf]; rfl)
  · obtain ⟨f,g,⟨a,b,c,d⟩,a',b',c',d'⟩ := ok
    exact .ofPrice (Segment.hooks i.rays f g a b c d a' b' c' d' (by omega) outer
      m.left m.right m.u m.v (ab.symm ▸ m.x) (cf.symm ▸ m.y))
      ab cf rfl (by rw [ab,cf]; rfl)
  · obtain ⟨a,b,c,d,g,h⟩ := ok
    exact .ofPrice (Segment.extraRight (d := z.d-2) i.rays (by omega) b (by omega)
      (by rcases d with e|e|e|e; exact .inl e; exact .inr (.inl e)
          exact .inr (.inr (.inl e)); exact .inr (.inr (.inr (by omega))))
      g h (by omega) outer (dx.symm ▸ m.x) m.v (cf.symm ▸ m.y))
      dx cf rfl (by rw [dx,cf]; rfl)
  · obtain ⟨a,b,c,d,g,h⟩ := ok
    exact .ofPrice (Segment.extraLeft (d := z.e-2) i.rays (by omega) b (by omega)
      (by rcases d with e|e|e|e; exact .inl e; exact .inr (.inl e)
          exact .inr (.inr (.inl e)); exact .inr (.inr (.inr (by omega))))
      g h (by omega) outer m.u (ab.symm ▸ m.x) (ey.symm ▸ m.y))
      ab ey rfl (by rw [ab,ey]; rfl)

def Built.restrict {u : Mask} (p : Built n R M i o t k)
    (r : (u.rays.left → o.rays.left) ∧ (u.rays.right → o.rays.right)) :
    Built n R M i u t k :=
  ⟨Segment.pack p.seg.layer i.rays u.rays id id (by rw [p.output]; exact r.1)
    (by rw [p.output]; exact r.2) p.seg.room p.seg.parity p.seg.price,
    p.left,p.right,rfl⟩

/-- The checker fixes the output state and price using only the
short lengths. The geometry uses only the original physical lengths. -/
def expand {S : ℤ} (q : Rule) (ok : Rule.valid i z q) (m : Marked R M t)
    (st : Extends z t) (inner : Stretch S (R-t.d-t.e))
    (room : t.d+t.e < R) (outer : R < n) :
    Built n R M i (Rule.out i z q) t (Rule.bonus z q + Layer.point S) := by
  rw [st.price,inner.price]
  exact (build q (st.guards ok) m room outer).restrict (st.rays i q)

end SquareFold.Circle
