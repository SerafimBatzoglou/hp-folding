module
public import TriAPX.PerfectScan

/-! The positive and adversarial unit results now apply to the same
binary word. In a larger host word, four successful links suffice. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {T E : ℤ} (A : Outer 1 T)
local notation "R" => A.S.R
local notation "d₀" => ceilRoot (E*R)

theorem disk_of_links {α : Type} [Fintype α] {B : Triples α}
    (I : A.slideText.Insert B) (tol : 8*A.S.K ≤ E) (large : 10^18*E ≤ R)
    {f : Fold B.word} (ok : (A.item I).good f) :
    ∃ P : ContactPair f, (A.item I).decode B.spelling.isolated f = some P ∧
      (P.circuit.len : ℤ) ≤ 6*R+E ∧ 3*R^2-E*R ≤ (P.circuit.disk.card : ℤ) ∧
      ball (P.circuit.readCenter R) (R-10000*d₀) ⊆ P.circuit.openSites ∧
      P.circuit.disk ⊆ ball (P.circuit.readCenter R) (R+16*d₀) := by
  obtain ⟨P,h⟩ := ((A.item I).decode_iff B.spelling.isolated).mp ok
  have hit := (A.item I).decoded B.spelling.isolated B.spelling.tailed h
  have size := A.sized I tol large
  exact ⟨P,h,hit.perimeter B.spelling.isolated size,hit.mass B.spelling.isolated size,
    hit.shape B.spelling.isolated size⟩

theorem forced_unit (labels : Function.Injective A.rack.markSize)
    (tol : 8*A.S.K ≤ E) (large : 10^18*E ≤ R)
    (f : Fold A.slideText.word) (best : f.score = optimum A.slideText.word) :
    ∃ P : ContactPair f, A.standalone.decode A.slideText.spelling.isolated f = some P ∧
      (P.circuit.len : ℤ) ≤ 6*R+E ∧ 3*R^2-E*R ≤ (P.circuit.disk.card : ℤ) ∧
      ball (P.circuit.readCenter R) (R-10000*d₀) ⊆ P.circuit.openSites ∧
      P.circuit.disk ⊆ ball (P.circuit.readCenter R) (R+16*d₀) :=
  A.disk_of_links A.slideText.selfInsert tol large (A.perfect_links labels best)

end TriAPX.Slots.Outer
