module

public import HP3D.SixColumns

/-! A six-layer run chunk, including the size-three special run with no mark. In increasing x the unmarked hole is at the bottom of the first post. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

namespace Chunk
variable (c : Chunk)

def area (x z : ℤ) : Set Cell := {p |
  p ∈ bar x z c.n c.l 3 c.r ∧ (c.hole = true → p 0 = x → p 1 ≠ 0)}

theorem fill (x z : ℤ) :
    Filled (c.area x z) (pt x c.first z) (pt (x+c.n-1) c.last z) c.m := by
  have g := c.count
  have a := c.depths
  cases t : c.hole with
  | true =>
    have u : c.m=3 ∧ c.mark=none := of_decide_eq_true t
    have w : c.n=2 := by rw [size,u.1]; rfl
    have l : c.l=2 := by simp [l,cutL,markL,w,u]
    have r : c.r=2 := by simp [r,cutR,markR,w,u]
    have shape : c.area x z = post x z 1 1 ∪ post (x+1) z 0 2 := by
      ext p; simp [area,w,l,r,bar,post,t]; omega
    rw [shape,first,last,w,l,r,u.1,show x+((2:ℕ):ℤ)-1=x+1 by omega]
    exact pair x z 1 0 (by decide : 0 < 1) (by decide : 0 < 2) (.inr rfl)
  | false =>
    rw [t,Bool.toNat_false,Nat.add_zero] at g
    have shape : c.area x z = bar x z c.n c.l 3 c.r := by ext p; simp [area,t]
    rw [shape,first,last,← g]
    by_cases e : c.n=2
    · rw [e,show bar x z 2 c.l 3 c.r = post x z 0 c.l ∪ post (x+1) z 0 c.r by
        ext p; simp only [bar,post,Set.mem_ofPred,Set.mem_union]; omega,
        show x+((2:ℕ):ℤ)-1=x+1 by omega]
      simpa using pair x z 0 0 a.1 a.2.2.1 (.inl rfl)
    have := c.wide
    exact bar_fill x z c.wide a.1 (by decide) a.2.2.1 (by have := c.high (by omega); omega)

theorem bounds {x z : ℤ} {p : Cell} (e : p ∈ c.area x z) :
    p 2=z ∧ x ≤ p 0 ∧ p 0 < x+c.n ∧ 0 ≤ p 1 ∧ p 1 ≤ 2 ∧
    (p 0=x → p 1 ≤ c.first) ∧ (p 0=x+c.n-1 → p 1 ≤ c.last) := by
  have h := c.depths
  obtain ⟨a,b,d,f,g,l,m⟩ := e.1
  unfold first last
  omega

theorem interior (x z u v : ℤ) (h : x < u ∧ u+1 < x+c.n) (e : 0 ≤ v ∧ v ≤ 2) :
    pt u v z ∈ c.area x z := by
  simp [area,bar]
  omega

noncomputable def sites (x z : ℤ) := (c.fill x z).2.choose

theorem placed (x z : ℤ) : Lower.Placed (solid c.m) (c.area x z)
    (pt x c.first z) (pt (x+c.n-1) c.last z) (c.m-1) (c.sites x z) :=
  (c.fill x z).2.choose_spec.1

theorem member {x z : ℤ} {p : Cell} : site p ∈ c.sites x z ↔ p ∈ c.area x z := by
  constructor
  · intro w
    have h := (Returns.Tube.witness (c.placed x z) w).1
    rwa [cell_site] at h
  exact (c.fill x z).2.choose_spec.2 p

theorem donor (x z u v : ℤ) (h : x < u ∧ u+1 < x+c.n) (e : 0 ≤ v ∧ v ≤ 2) :
    site (pt u v z) ∈ c.sites x z :=
  c.member.mpr (c.interior x z u v h e)

end Chunk

end Tiles

end HP3D.Profile.Runs
