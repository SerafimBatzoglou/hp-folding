module

public import SquareFold.CutSpans
public import SquareFold.Close

/-! Two narrow arms and the two closing arches cost at most 2K+4 columns. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Rung

variable {d e h x d' e' h' x' a c : ℤ} {F I G J M N : Prop} {K : ℕ}
    {p : Layer d e h x F I G J} {q : Layer d' e' h' x' G J M N}

def Bounded (p : Layer d e h x F I G J) (K : ℕ) :=
  Narrow p.left.path d K ∧ Narrow p.right.path e K

theorem Bounded.stack (l : Bounded p K) (r : Bounded q K) : Bounded (p.stack q) K := by
  refine ⟨narrow_stack l.1 r.1,?_⟩
  simp only [Layer.stack,Lane.rename_path]
  exact narrow_stack l.2 r.2

theorem Bounded.closed (b : Bounded p K) (ha : 0 < a) (hc : 0 < c) :
    Narrow (p.closedPath a c) (d+c+e+a) (K+K+4) := by
  intro y
  obtain ⟨s,u,t⟩ := b.1 y
  obtain ⟨r,v,z⟩ := b.2.mirror y
  let ends : Finset ℤ := {x,x+1,0,1}
  have bound : ends.card ≤ 4 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact (Finset.card_insert_le _ _).trans (by simp)
  refine ⟨s ∪ r ∪ ends,(Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add u v)) bound),?_⟩
  intro i il ir cross
  by_cases outside : d+c+e ≤ i
  · rw [p.closed_outside ha hc outside]
    apply Finset.mem_union_right
    simp only [ends,down,arch,Finset.mem_insert,Finset.mem_singleton]
    split <;> simp
  rw [p.closed_inside a (by omega),p.closed_inside a (by omega)] at cross
  rw [p.closed_inside a (by omega)]
  by_cases low : i < d
  · rw [p.arch_left c low.le,p.arch_left c (by omega)] at cross
    rw [p.arch_left c low.le]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (t i il low cross))
  by_cases high : d+c ≤ i
  · rw [p.arch_right hc high,p.arch_right hc (by omega)] at cross
    rw [p.arch_right hc high]
    have step := p.right_step (d+c+e-(i+1)) (by omega) (by omega)
    have j : d+c+e-(i+1)+1=d+c+e-i := by omega
    rw [j] at step
    rw [(cross.swap.step step).1.symm]
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply z (d+c+e-(i+1)) (by omega) (by omega)
    rw [j]
    exact cross.swap
  rw [p.arch_middle hc (by omega) (by omega)]
  apply Finset.mem_union_right
  simp only [ends,offset,arch,Finset.mem_insert,Finset.mem_singleton]
  split <;> simp

theorem Bounded.toFold (b : Bounded p K) (w : Word) (s : ℤ) (ha : 0 < a) (hc : 0 < c)
    (oa : a%2=1) (oc : c%2=1) (room : (w.length:ℤ) ≤ d+c+e+a)
    (start : 0 ≤ s) (stop : s < d+c+e+a) :
    Thin (p.toFold w s ha hc oa oc room start stop).pos ((K+K+4)*2) :=
  Narrow.restrict (c := p.close ha hc oa oc) (b.closed ha hc) w room start stop

end SquareFold.Sweep
