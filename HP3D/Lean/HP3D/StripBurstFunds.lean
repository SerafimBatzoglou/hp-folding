module

public import HP3D.StripBurstSeed

/-! The larger offered payment at a fresh start has a physical witness from one of the two sets of deposits. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

structure Bid where
  seed : ℕ
  pay : ℕ

namespace Bid

def empty : Bid := ⟨0,fill 20 350 524287⟩
def add (a b : Bid) : Bid := ⟨stack a.seed b.seed,merge 20 350 a.pay b.pay⟩

def Backed (t : Bool → List Shape) (h : Flags) (x y z : Bool) (b : Bid) :=
  Safe 20 350 b.pay ∧ Funds t h (due b.seed) (due b.pay) x y z

variable {t : Bool → List Shape} {h : Flags} {x y z : Bool}
  {a b : Bid} {u v w : ℕ}

theorem vacant (t : Bool → List Shape) (h : Flags) (x y z : Bool) :
    Backed t h x y z empty := by
  refine ⟨filled _ (by decide),?_⟩
  rintro p j r s ⟨_,l,f⟩ _
  have := f.1
  rw [empty,start,filling (column p l) (by decide)] at this
  omega

theorem lift (f : Funds t h (due u) (due v) x y z)
    (g : Contains w u) : Funds t h (due w) (due v) x y z := by
  intro p j r s d e
  obtain ⟨l,k,q,i,c,m,b,o,n⟩ := f p j r s d e
  exact ⟨l,k,q,i,c,m,b,g _ _ _ _ o,n⟩

theorem join (f : Backed t h x y z a) (g : Backed t h x y z b) :
    Backed t h x y z (add a b) := by
  refine ⟨merged f.1 g.1,?_⟩
  rintro p j r s ⟨l,m,c⟩ e
  change Claims (digit 20 (merge 20 350 a.pay b.pay) (slot 0 p j)) 0 r at c
  rw [start,bigger f.1 g.1 (column p m)] at c
  rcases le_total (digit 20 a.pay (col p j)) (digit 20 b.pay (col p j)) with d|d
  · rw [max_eq_right d,← start] at c
    exact lift g.2 (stacked a.seed b.seed).2 p j r s ⟨l,m,c⟩ e
  rw [max_eq_left d,← start] at c
  exact lift f.2 (stacked a.seed b.seed).1 p j r s ⟨l,m,c⟩ e

def meets (a : Bid) (v : ℕ) := covers 20 350 a.pay (low 20 350 v)

theorem meets_ok (f : Backed t h x y z a) (l : Valid v)
    (c : a.meets v) (d : Contains v w) (e : Contains u a.seed) :
    Funds t h (due u) (due w) x y z := by
  intro p j r s o t'
  obtain ⟨q,m,g⟩ := d _ _ _ _ o
  apply lift f.2 e p j r s _ t'
  refine ⟨q,m,g.weaken ?_⟩
  rw [start]
  have z' := cover f.1 (lowered l (by decide : 350 ≤ 8400)) c (column p m)
  rwa [below _ _ (column p m)] at z'

end Bid

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
