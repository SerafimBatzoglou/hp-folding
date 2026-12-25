module

public import HP3D.StripBare

/-! A local signed credit condition for the original catalogue. Every certified cut leaves at least three flags, so a terminating chain reads the exact remaining word. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library

namespace Dense

theorem Stock.join {M Z i j k r s : ℕ} {u t : Flags}
    (a : Stock M Z i j u r) (b : Stock M Z j k t s) :
    Stock M Z i k (u++t) (r+s) := by
  induction a with
  | one g => exact .cons g b
  | cons g _ ih =>
    rw [List.append_assoc,add_assoc]
    exact .cons g (ih b)

end Dense

namespace Train
open Detour.Library.Dense

def Fund (M Z : ℕ) (a b : Credit) (u : Flags) (z : ℤ) :=
  ∀ j r, b j r → ∃ i s w, a i s ∧ Stock M Z i j u w ∧ z+r ≤ 200*(w:ℤ)+s

def Full (M Z : ℕ) (f : Flags) (a : Credit) (z : ℤ) :=
  ∃ i j r w, a i r ∧ Stock M Z i j f w ∧ z ≤ 200*(w:ℤ)+r

variable {M Z C : ℕ} {u t : Flags} {a b : Credit} {z v : ℤ}

theorem Fund.add (h : Fund M Z a b u z) (g : Full M Z t b v) :
    Full M Z (u++t) a (z+v) := by
  obtain ⟨j,k,r,w,e,p,d⟩ := g
  obtain ⟨i,s,x,y,l,m⟩ := h j r e
  exact ⟨i,k,s,x+w,y,l.join p,by omega⟩

theorem Fund.join {g : Credit} (h : Fund M Z a b u z) (k : Fund M Z b g t v) :
    Fund M Z a g (u++t) (z+v) := by
  intro j r e
  obtain ⟨i,s,w,b1,p,m⟩ := k j r e
  obtain ⟨l,x,y,d,q,h⟩ := h i s b1
  exact ⟨l,x,y+w,d,q.join p,by omega⟩

theorem Fund.one
    (h : ∀ j r, b j r → ∃ (c : Call) (s : ℤ), a c.i s ∧ Ordinary M Z c j ∧ c.word=u ∧
      z+r ≤ 200*(c.amount:ℤ)+s) : Fund M Z a b u z := by
  intro j r e
  obtain ⟨c,s,f,q,rfl,m⟩ := h j r e
  exact ⟨c.i,s,c.amount,f,.one q,m⟩

def Balanced (M Z C : ℕ) (P : Claims) :=
  ∀ f a z, 3 ≤ f.length → P f a z →
    (f.length ≤ Z+3 ∧ ∃ p r, a (Bare.index p) r ∧ z ≤ 2200+r+C) ∨
    ∃ u t b v, f=u++t ∧ u≠[] ∧ 3 ≤ t.length ∧ P t b v ∧ Fund M Z a b u (z-v)

variable {P : Claims} {F : Flags → ℤ} {B : ℕ}

theorem Balanced.induct (p : Balanced M Z C P) (m : 11 ≤ M)
    (f : Flags) (a : Credit) (z : ℤ) (d : 3 ≤ f.length) (h : P f a z) :
    Full M Z f a (z-C) := by
  rcases p f a z d h with ⟨k,g,r,v,y⟩ | ⟨u,t,b,v,rfl,n,y,k,q⟩
  · exact ⟨_,_,_,11,v,Bare.finish g d k m,by omega⟩
  have x := Balanced.induct p m t b v y k
  rw [show z-C=z-v+(v-C) by ring]
  exact q.add x
termination_by f.length
decreasing_by
  have eq : f=u++t := by assumption
  rw [eq,List.length_append]
  have := List.length_pos_iff.mpr n
  omega

def Initial (B : ℕ) (P : Claims) (F : Flags → ℤ) :=
  ∀ f, 3 ≤ List.length f → ∃ a z, P f a z ∧ (∀ i r, a i r → r ≤ B) ∧ F f ≤ z+B

theorem Balanced.complete (p : Balanced M Z C P) (m : 11 ≤ M)
    (g : Initial B P F) (f : Flags) (d : 3 ≤ f.length) :
    ∃ i j w, Stock M Z i j f w ∧ F f ≤ 200*(w:ℤ)+(C+2*B : ℕ) := by
  obtain ⟨a,z,h,s,y⟩ := g f d
  obtain ⟨i,j,r,w,v,k,q⟩ := p.induct m f a z d h
  have := s i r v
  exact ⟨i,j,w,k,by omega⟩

theorem Balanced.plain (p : Balanced M Z C P) (m : 11 ≤ M) (g : Initial B P basic) :
    Coverage .plain := by
  apply BasicCoverage.coverage
  exact ⟨M,Z,C+2*B,fun f h => p.complete m g f (by omega)⟩

end Train
end Detour.Library

end HP3D.Profile.Runs.Strip
