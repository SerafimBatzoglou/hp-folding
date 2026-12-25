module

public import HP3D.ReturnSelection

/-! Short paths count only edges to donor sites. In particular an intervening covalent HH edge earns no credit. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

def positiveBank (extra : Bool) : Finset Site :=
  {site (pt 0 1 1), site (pt 1 1 1), donor 0 1, donor 1 1} ∪
    (if extra then {donor (-1) 1} else ∅)

def pool (plus extra : Bool) := if plus then positiveBank extra else donors false extra

def corridor (p q : ℤ) (plus : Bool) := Allowed p q (if plus then 0 else 1) 0

def Inside (w : Gaps) (i : ℕ) :=
  2 ≤ i ∧ i+2 ≤ Lower.span w ∧ (core w)[i]? = some .H

def Earn (w : Gaps) (p q : ℤ) (plus extra : Bool) (n : ℕ) :=
  ∃ v, Trace (corridor p q plus) (pt 0 p 0) (pt 1 q 0) (Lower.span w) v ∧
    Simple v (Lower.span w) ∧ Short 23 (steps v (Lower.span w)) ∧
    ∃ B : Finset Site, n ≤ links B (pool plus extra) ∧
      ∀ b ∈ B, ∃ i, Inside w i ∧ site (v i) = b

theorem Earn.mono {w : Gaps} {p q : ℤ} {plus extra : Bool} {n m : ℕ}
    (e : Earn w p q plus extra n) (l : m ≤ n) : Earn w p q plus extra m := by
  obtain ⟨v,t,u,s,B,h,b⟩ := e
  exact ⟨v,t,u,s,B,l.trans h,b⟩

theorem short_counts (b : Bool) :
    links {site (head 0 false)} (pool false b) = 2 ∧
    1 ≤ links {site (head 1 false)} (pool false b) ∧
    links (selectedSites false) (pool false b) = 3+b.toNat ∧
    2+b.toNat ≤ links {site (pt 0 2 0)} (pool true b) ∧
    2+b.toNat ≤ links {site (pt 1 2 0)} (pool true b) ∧
    1 ≤ links {site (pt 0 3 0)} (pool true b) := by
  cases b <;> decide +kernel

def Through (w : Gaps) (p q : ℤ) (plus : Bool) (i j : ℕ) (x y : Cell) :=
  ∃ v, Trace (corridor p q plus) (pt 0 p 0) (pt 1 q 0) (Lower.span w) v ∧
    Simple v (Lower.span w) ∧ Short 23 (steps v (Lower.span w)) ∧ v i = x ∧ v j = y

theorem Through.first {w : Gaps} {p q : ℤ} {plus extra : Bool} {i j n : ℕ} {x y : Cell}
    (h : Through w p q plus i j x y) (e : Inside w i)
    (d : n ≤ links {site x} (pool plus extra)) : Earn w p q plus extra n := by
  obtain ⟨v,t,u,s,r,_⟩ := h
  refine ⟨v,t,u,s,_,d,?_⟩
  intro a b
  rw [mem_singleton] at b
  exact ⟨i,e,by rw [b,r]⟩

theorem Through.second {w : Gaps} {p q : ℤ} {plus extra : Bool} {i j n : ℕ} {x y : Cell}
    (h : Through w p q plus i j x y) (e : Inside w j)
    (d : n ≤ links {site y} (pool plus extra)) : Earn w p q plus extra n := by
  obtain ⟨v,t,u,s,_,r⟩ := h
  refine ⟨v,t,u,s,_,d,?_⟩
  intro a b
  rw [mem_singleton] at b
  exact ⟨j,e,by rw [b,r]⟩

end Face

end HP3D.Profile.Runs.Returns
