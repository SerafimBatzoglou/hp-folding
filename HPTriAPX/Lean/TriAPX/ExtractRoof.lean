module
public import TriAPX.RoofHeight

/-! The complete registration conclusion for a fold with small
deficit. Finite sets of possible links will also let us extract
the data without reference to the geometric proof. -/
@[expose] public section
namespace TriAPX.Roof
variable {w : Word} {k s : ℕ} {f : Fold w} {E R : ℤ} (U : Roof w k)

theorem extract (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (small : 22 * deficit f < k) (sz : U.Sized E R) :
    ∃ (P : Fin 3 → ContactPair f) (a : Edge w),
      (∀ i, (U.unit i).Captured (P i)) ∧ U.patch.Link f a ∧
      (P 2).onReturn a.2 ∧ (U.unit 2).payload.image f.pos ⊆ (P 2).circuit.openSites ∧
      (P 2).circuit.Registered ((P 2).returnTime a.2) E R := by
  choose P h using fun i => (U.unit i).capture cap odd tail small
  obtain ⟨a,link⟩ := U.patch.force cap odd tail small
  exact ⟨P,a,h,link,U.lower_patch (h 2) link,(h 2).holds,U.registered sz tail h link⟩

end TriAPX.Roof
