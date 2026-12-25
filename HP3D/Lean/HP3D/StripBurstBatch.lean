module

public import HP3D.StripBurstMatch

/-! Read a stream of 25-bit deposits. Each accepted record supplies the exact witnesses for a backed bid. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

def fee (u : ℕ) : ℤ := (↑((u >>> 9)%65536) : ℤ) - 32768
def key (u : ℕ) := u%512

def single (f : ℕ → Sheet) (x : Bool) (d : ℤ) (u : ℕ) :=
  let i := key u
  let s := f i
  Bid.one (sideOf i) (rowOf i) s.n (s.get x) (fee u) d

def ready (f : ℕ → Sheet) (h : Tape) (u : ℕ) :=
  decide (key u < 350) && (f (key u)).recognize h

def batch (f : ℕ → Sheet) (h : Tape) (x : Bool) (d : ℤ) : ℕ → ℕ → Option Bid
  | 0, _ => some Bid.empty
  | n+1, u =>
    if ready f h u then
      (batch f h x d n (u >>> 25)).map (Bid.add (single f x d u))
    else none

variable {f : ℕ → Sheet} {t : Bool → List Shape} {x y z : Bool}
  {u n : ℕ} {h : Tape} {b : Bid}

theorem fee_range (u : ℕ) : Range (fee u) := by
  unfold fee Range
  omega

theorem selected (a : Book t) (e : Verified t f) (r : ready f h u) (x y z : Bool) :
    Bid.Backed t h.flags x y z (single f x (bill10 x y z) u) := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨s,g,l,m,p,v⟩ := e.read r.1 x
  obtain ⟨w,q,c⟩ := Sheet.matching l m p r.2
  simp only [single,l]
  exact Bid.deposit a g v (fee_range u) q c y z

theorem batched (a : Book t) (e : Verified t f)
    (r : batch f h x (bill10 x y z) n u = some b) :
    Bid.Backed t h.flags x y z b := by
  induction n generalizing u b with
  | zero =>
    simp only [batch,Option.some.injEq] at r
    subst b
    exact Bid.vacant ..
  | succ n ih =>
    rw [batch] at r
    split at r
    · rename_i p
      obtain ⟨b,g,rfl⟩ := Option.map_eq_some_iff.mp r
      exact Bid.join (selected a e p x y z) (ih g)
    contradiction

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
