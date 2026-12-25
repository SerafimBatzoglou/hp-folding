module
public import TriAPX.HubEntry

/-! Extend the three-unit core to both quadratic P runs of the
literal word, retaining all time indices on the core. -/
@[expose] public section
namespace TriAPX.Hub

def rays (H : Hub) (P : Route) (i : ℤ) : Site :=
  if i < 0 then (H.K-i,1)
  else if i ≤ P.len then P.atTime i
  else (H.e,P.finish.2-(i-P.len))

namespace Open
variable {H : Hub} {P : Route} (h : H.Open P)
include h

theorem step (i : ℤ) : Adj (H.rays P i) (H.rays P (i+1)) := by
  have a : P.atTime 0 = (H.K,1) := h.start
  have b : P.atTime P.len = (H.e,P.finish.2) := Prod.ext h.exit rfl
  have := P.nonneg
  by_cases l : i < -1
  · simp [rays,show i < 0 by omega,show i+1 < 0 by omega,Adj,dirs]
  by_cases g : i = -1
  · subst i
    simp [rays,a,P.nonneg,Adj,dirs]
  by_cases c : i < P.len
  · rw [rays,rays,ite_eq_right (by omega),ite_eq_left c.le,ite_eq_right (by omega),
      ite_eq_left (by omega)]
    exact P.step i (by omega) c
  by_cases e : i = P.len
  · subst i
    rw [rays,rays,ite_eq_right (by omega),ite_eq_left le_rfl,ite_eq_right (by omega),
      ite_eq_right (by omega),b]
    simp [Adj,dirs]
  rw [rays,rays,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega)]
  simp [Adj,dirs]

theorem simple : Function.Injective (H.rays P) := by
  have top (i : ℤ) (a : 0 ≤ i) (b : i ≤ P.len) (u : ℤ) (e : P.atTime i = (u,1)) :
      u ≤ H.K := h.high _ ⟨i,a,b,e⟩ rfl
  have low (i : ℤ) (a : 0 ≤ i) (b : i ≤ P.len) (u : ℤ) (e : P.atTime i = (H.e,u)) :
      P.finish.2 ≤ u := h.low _ ⟨i,a,b,e⟩ rfl
  have := P.nonneg
  have := H.gap
  intro i j eq
  unfold rays at eq
  split_ifs at eq
  · simp at eq; omega
  · have := top j (by omega) (by omega) _ eq.symm; omega
  · simp at eq; omega
  · have := top i (by omega) (by omega) _ eq; omega
  · exact P.simple i (by omega) (by omega) j (by omega) (by omega) eq
  · have := low i (by omega) (by omega) _ eq; omega
  · simp at eq; omega
  · have := low j (by omega) (by omega) _ eq.symm; omega
  simp at eq
  omega

variable {α : Type} [Fintype α] (B : Triples (α × Bool))

def fold : Fold B.word where
  pos i := H.rays P ((i.val : ℤ)-B.spelling.pad)
  avoid := by
    intro i j eq
    have := h.simple eq
    exact Fin.ext (by omega)
  step i j e := by
    rw [show (j.val : ℤ)-B.spelling.pad = (i.val : ℤ)-B.spelling.pad+1 by omega]
    exact h.step _

theorem agrees (length : (B.s : ℤ) = P.len) : B.Agrees P (h.fold B) := by
  intro i a b
  change H.rays P _ = _
  rw [rays,ite_eq_right (by omega),ite_eq_left (by omega)]

end Open
end TriAPX.Hub
