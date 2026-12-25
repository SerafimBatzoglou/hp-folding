module
public import TriAPX.ReadCenter

/-! Size requirements on all possible A and B endpoints are purely
word conditions. The cycle proof handles either spelling direction. -/
@[expose] public section
namespace TriAPX.LocalUnit
open Finset
variable {w : Word} {f : Fold w} (U : LocalUnit w)

structure Sized (E R : ℤ) : Prop where
  minimum : 10 ≤ E
  large : 10^18*E ≤ R
  terminals : ∀ a ∈ block w U.A.u, ∀ b ∈ block w U.A.v,
    U.lo ≤ a ∧ b ≤ U.hi ∧ (a.val : ℤ)-U.lo.val+1+(U.hi.val-b.val : ℤ) ≤ E
  perimeter : ∀ a ∈ block w U.A.u, ∀ b ∈ block w U.A.v,
    ∀ c ∈ block w U.B.u, ∀ e ∈ block w U.B.v,
    (c.val : ℤ)-a.val + (b.val-e.val : ℤ) + 2 ≤ 6*R+E
  volume : ∀ c ∈ block w U.B.u, ∀ e ∈ block w U.B.v,
    3*R^2-E*R ≤ (e.val : ℤ)-c.val-1

namespace Captured
variable {U : LocalUnit w} {E R : ℤ} {P : ContactPair f} (h : U.Captured P)
include h

theorem limits (sz : U.Sized E R) : U.lo ≤ P.a.1 ∧ P.a.2 ≤ U.hi ∧
    (P.a.1.val : ℤ)-U.lo.val+1+(U.hi.val-P.a.2.val : ℤ) ≤ E :=
  sz.terminals _ (U.A.in_blocks h.first).2.2.1 _ (U.A.in_blocks h.first).2.2.2

theorem right (cap : Isolated w) : P.last = P.a.2 :=
  max_eq_left (Fin.le_def.mpr (U.nest cap h.first h.second).2.2.le)

theorem perimeter (cap : Isolated w) (sz : U.Sized E R) :
    (P.circuit.len : ℤ) ≤ 6*R+E := by
  obtain ⟨_,_,a,b⟩ := U.A.in_blocks h.first
  obtain ⟨_,_,c,e⟩ := U.B.in_blocks h.second
  have := sz.perimeter _ a _ b _ c _ e
  have := U.nest cap h.first h.second
  change (P.length : ℤ) ≤ _
  unfold ContactPair.length ContactPair.first ContactPair.second
  omega

theorem mass (cap : Isolated w) (sz : U.Sized E R) :
    3*R^2-E*R ≤ (P.circuit.disk.card : ℤ) := by
  obtain ⟨_,_,c,e⟩ := U.B.in_blocks h.second
  have l := sz.volume _ c _ e
  have t := U.nest cap h.first h.second
  have m : P.middle.card ≤ P.circuit.disk.card :=
    (P.mass h.pages).trans (card_le_card sdiff_subset)
  rw [ContactPair.middle,Fin.card_Ioo,Fin.val_min] at m
  omega

theorem shape (cap : Isolated w) (sz : U.Sized E R) :
    ball (P.circuit.readCenter R) (R-10000*ceilRoot (E*R)) ⊆ P.circuit.openSites ∧
    P.circuit.disk ⊆ ball (P.circuit.readCenter R) (R+16*ceilRoot (E*R)) :=
  P.circuit.read_shape (Scale.of_size sz.minimum sz.large)
    (h.perimeter cap sz) (h.mass cap sz)

theorem apart (cap : Isolated w) (sz : U.Sized E R)
    {V : LocalUnit w} {Q : ContactPair f} (g : V.Captured Q) {E' R' : ℤ}
    (vz : V.Sized E' R') {s : ℕ} (tail : Tailed w s) (order : U.hi.val < V.lo.val) :
    Disjoint P.circuit.disk Q.circuit.disk := by
  apply P.separate Q tail
  rw [h.right cap]
  exact lt_of_le_of_lt (h.limits sz).2.1 (lt_of_lt_of_le (Fin.lt_def.mpr order) (g.limits vz).1)

end Captured
end TriAPX.LocalUnit
