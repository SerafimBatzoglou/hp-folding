module

public import CubicHP.Stitch

/-! Join two arms, reversing the second, and close through a different
layer. All lengths are numbers of edges. -/
@[expose] public section
namespace CubicHP.Ratio.Weave
open Arm
noncomputable section

structure Circuit (f : Line) (p : ℕ) : Prop where
  simple : ∀ i < p, ∀ j < p, f i = f j → i = j
  step : ∀ i < p, Adj (f i) (f (i+1))
  loop : f p = f 0

structure Belt where
  n : ℕ
  front : Rail
  back : Rail
  high : ℕ
  low : ℕ

namespace Belt

def a (c : Belt) := c.front.span c.n
def d (c : Belt) := c.a + c.high
def e (c : Belt) := c.d + c.back.span c.n
def length (c : Belt) := c.e + c.low

def path (c : Belt) (i : ℕ) : Site :=
  if i ≤ c.a then c.front.path c.n false i
  else if i < c.d then link 1 c.high (i-c.a)
  else if i ≤ c.e then c.back.path c.n true (c.e-i)
  else link 0 c.low (i-c.e)

structure OK (c : Belt) (xs ys : Tags) : Prop where
  front : c.front.OK c.n false xs ys
  back : c.back.OK c.n true ys xs
  high : c.high%2 = 1
  low : c.low%2 = 1

variable {c : Belt} {xs ys : Tags} {i j : ℕ}

theorem first (u : i ≤ c.a) : c.path i = c.front.path c.n false i := by
  rw [path,ite_eq_left u]

namespace OK
variable (h : c.OK xs ys)
include h

theorem sizes : c.a < c.d ∧ c.d ≤ c.e ∧ c.e < c.length := by
  have := h.high
  have := h.low
  unfold length e d
  omega

theorem third (u : c.d ≤ i) (v : i ≤ c.e) : c.path i = c.back.path c.n true (c.e-i) := by
  have := h.sizes
  rw [path,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left v]

theorem reverse (v : i ≤ c.back.span c.n) :
    c.path (c.e-i) = c.back.path c.n true i := by
  rw [h.third (by unfold e; omega) (by omega),Nat.sub_sub_self (by unfold e; omega)]

theorem second (u : c.a ≤ i) (v : i ≤ c.d) : c.path i = link 1 c.high (i-c.a) := by
  have := h.front.size
  have := h.sizes
  rcases u.eq_or_lt with rfl|l
  · rw [first le_rfl,Nat.sub_self,link_first]
    unfold a Rail.span
    rw [h.front.at_mark (by omega),center_last _ h.front.size]
    rfl
  rcases v.eq_or_lt with rfl|r
  · rw [h.third le_rfl (by omega),show c.d-c.a = c.high by unfold d; omega,link_last _ h.high,
      show c.e-c.d = c.back.mark (c.n-1) by unfold e Rail.span; omega,
      h.back.at_mark (by omega),center_last _ h.back.size]
    rfl
  rw [path,ite_eq_right (by omega),ite_eq_left r]

theorem fourth (u : c.e ≤ i) : c.path i = link 0 c.low (i-c.e) := by
  have := h.front.size
  have := h.sizes
  rcases u.eq_or_lt with rfl|l
  · rw [h.third (by omega) le_rfl,Nat.sub_self,link_first]
    have f := h.back.at_mark (show 0 < c.n by omega)
    rw [h.back.zero,center_first] at f
    exact f
  rw [path,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem closed : c.path c.length = c.path 0 := by
  have := h.front.size
  have := h.sizes
  have f := h.front.at_mark (show 0 < c.n by omega)
  rw [h.front.zero,center_first] at f
  rw [h.fourth (by omega),show c.length-c.e = c.low by unfold length; omega,
    link_last 0 h.low,first (by omega),f]
  rfl

theorem step (u : i < c.length) : Adj (c.path i) (c.path (i+1)) := by
  have := h.sizes
  by_cases f : i < c.a
  · rw [first f.le,first f]
    exact h.front.run.step _ f
  by_cases t : i < c.d
  · rw [h.second (by omega) t.le,h.second (by omega) t,show i+1-c.a = i-c.a+1 by omega]
    exact (link_run 1 h.high).step _ (by unfold d at t; omega)
  by_cases b : i < c.e
  · rw [h.third (by omega) b.le,h.third (by omega) b]
    apply adj_symm
    have w := h.back.run.step (c.e-(i+1)) (by unfold e at *; omega)
    rwa [show c.e-(i+1)+1 = c.e-i by omega] at w
  rw [h.fourth (by omega),h.fourth (by omega),show i+1-c.e = i-c.e+1 by omega]
  exact (link_run 0 h.low).step _ (by unfold length at u; omega)

theorem simple (u : i < c.length) (v : j < c.length) (q : c.path i = c.path j) : i = j := by
  have l1 (k : ℕ) (m : c.a < k) (r : k < c.d) :
      Lower (link 1 c.high (k-c.a)) ∧ Z (link 1 c.high (k-c.a)) = 1 :=
    link_mem _ (by omega) (by unfold d at r; omega)
  have l0 (k : ℕ) (m : c.e < k) (r : k < c.length) :
      Lower (link 0 c.low (k-c.e)) ∧ Z (link 0 c.low (k-c.e)) = 0 :=
    link_mem _ (by omega) (by unfold length at r; omega)
  have sep := h.front.disjoint h.back
  unfold path at q
  split_ifs at q
  · exact h.front.run.simple i (by assumption) j (by assumption) q
  · exact False.elim (h.front.avoids i (q.symm ▸ (l1 j (by omega) (by omega)).1))
  · exact False.elim (sep _ _ q)
  · exact False.elim (h.front.avoids i (q.symm ▸ (l0 j (by omega) v).1))
  · exact False.elim (h.front.avoids j (q ▸ (l1 i (by omega) (by omega)).1))
  · have := (link_run 1 h.high).simple (i-c.a) (by unfold d at *; omega)
      (j-c.a) (by unfold d at *; omega) q
    omega
  · exact False.elim (h.back.avoids _ (q ▸ (l1 i (by omega) (by omega)).1))
  · have z := (l1 i (by omega) (by omega)).2
    rw [q,(l0 j (by omega) v).2] at z
    omega
  · exact False.elim (sep _ _ q.symm)
  · exact False.elim (h.back.avoids _ (q.symm ▸ (l1 j (by omega) (by omega)).1))
  · have := h.back.run.simple (c.e-i) (by unfold e; omega)
      (c.e-j) (by unfold e; omega) q
    omega
  · exact False.elim (h.back.avoids _ (q.symm ▸ (l0 j (by omega) v).1))
  · exact False.elim (h.front.avoids j (q ▸ (l0 i (by omega) u).1))
  · have z := (l1 j (by omega) (by omega)).2
    rw [← q,(l0 i (by omega) u).2] at z
    omega
  · exact False.elim (h.back.avoids _ (q ▸ (l0 i (by omega) u).1))
  have := (link_run 0 h.low).simple (i-c.e) (by unfold length at u; omega)
    (j-c.e) (by unfold length at v; omega) q
  omega

theorem circuit : Circuit c.path c.length :=
  ⟨fun _ u _ v => h.simple u v,fun _ => h.step,h.closed⟩

end OK
end Belt
end
end CubicHP.Ratio.Weave
