module

public import FccHP.PacketGroup

/-! Use the very first middle as the reference, including when
the first test begins with a three-pass excursion. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}
variable {A : EdgeGroup bits g p} {u v : Fin g × Fin p}

def firstMiddle (pos : 0 < bits) (o : ℕ) :=
  o+2*(seven bits pos).half (calendar bits pos 0).flip

theorem first_row {act : Actions bits} (h : Enclosed w o (printed pos act)) :
    ∃ i : Idx w, i.val = firstMiddle pos o ∧ Row pos w o (o+(printed pos act).length) 0 i := by
  have start := (packet_span (pos := pos) act).block.first
  rw [clock_even] at start
  unfold printed at h ⊢
  cases he : packet pos act with
  | nil => rw [he] at start; contradiction
  | cons t xs =>
    rw [he,List.head?_cons,Option.some.injEq] at start
    subst t
    rw [he] at h
    have vis := h.at_head
    have bound := vis.mid_between
    obtain ⟨_,_,_,leg,_,_⟩ := vis.legs
    refine ⟨vis.mid,rfl,bound.1,?_,vis.center,_,leg⟩
    rw [strand_cons,List.length_append]
    omega

abbrev Placed (pos : 0 < bits) (w : Word) (o e d : ℕ) (A : EdgeGroup bits g p) :=
  Divide w o e (A.piece pos) (A.address pos o d)

def EdgeGroup.rows (A : EdgeGroup bits g p) (pos : 0 < bits) (w : Word) (o d : ℕ)
    (u : Fin g × Fin p) :=
  Row pos w (A.address pos o d u) (A.address pos o d u + (A.piece pos u).length)

namespace Placed
variable (h : Placed pos w o e d A)
include h

theorem start (u : Fin g × Fin p) :
    ∃ i : Idx w, i.val = firstMiddle pos (A.address pos o d u) ∧ A.rows pos w o d u 0 i :=
  first_row (h.enclosed u)

def ref (h : Placed pos w o e d A) (u : Fin g × Fin p) : Idx w :=
  ⟨firstMiddle pos (A.address pos o d u),by
    obtain ⟨i,eq,_⟩ := h.start u
    exact eq ▸ i.isLt⟩

theorem at_ref (u : Fin g × Fin p) : A.rows pos w o d u 0 (h.ref u) := by
  obtain ⟨i,eq,m⟩ := h.start u
  exact (show i = h.ref u from Fin.ext eq) ▸ m

theorem interval (m : A.rows pos w o d u s x) : o ≤ x.val ∧ x.val < e :=
  ⟨(h.low u).trans m.1,m.2.1.trans_le (h.high u)⟩

theorem apart (ne : u ≠ v) : Fold.Apart (108*bits)
    (A.rows pos w o d u) (A.rows pos w o d v) := by
  intro t _ i m m'
  rcases h.sep u v ne with lo|hi
  · exact (Nat.not_lt_of_le (lo.trans m'.1)) m.2.1
  · exact (Nat.not_lt_of_le (hi.trans m.1)) m'.2.1

theorem injective : Function.Injective h.ref := by
  intro u v eq
  by_contra ne
  exact h.apart ne 0 (by omega) _ (h.at_ref u) (eq.symm ▸ h.at_ref v)

end Placed
end FccHP.Seven
