module

public import SquareHP.BerthSpace

/-! Exact horizontal coordinates for every top object. A cover has
    the full residual width split equally between its two sides. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Strip
variable {A : Instance} (P : A.Assignment) {i j : ℕ}

def inset (i : ℕ) := if i ∈ A.stock.T then 2*A.s.lambdaZ
  else (A.stock.width (P.host i)-686*A.s.unitZ)/2
def leftX (i : ℕ) := P.berthL i + P.inset i
def rightX (i : ℕ) := P.berthR i - P.inset i

theorem cover_label (m : i ∈ A.stock.C) : P.label i = i := by
  rw [label,place,dite_eq_right (A.fixed.not_token m)]

theorem label_obj (m : i ∈ A.objects) : P.label i ∈ A.objects := by
  rcases Finset.mem_union.mp m with u|u
  · exact Finset.mem_union_left _ (P.destination u)
  rw [P.cover_label u]
  exact Finset.mem_union_right _ u

theorem token_data (m : i ∈ A.stock.T) :
    A.stock.len i = 5 ∧ A.stock.rad (P.label i) =
      tokenRad A.s.unitZ A.s.lambdaZ (A.stock.code (P.label i)) := by
  have u : P.label i ∈ A.stock.T := P.destination m
  rw [A.token_len m,Inventory.rad,ite_eq_right (A.fixed.outside (Finset.mem_union_left _ u)),
    ite_eq_left u]
  exact ⟨rfl,rfl⟩

theorem cover_data (m : i ∈ A.stock.C) :
    A.stock.len i = 30 ∧ A.stock.rad (P.label i) = coverRad A.s.unitZ := by
  have a := A.fixed.outside (Finset.mem_union_right _ m)
  have b := A.fixed.not_token m
  simp only [P.cover_label m,Inventory.len,Inventory.rad,ite_eq_right a,ite_eq_right b]
  exact ⟨trivial,rfl⟩

theorem inset_ok (m : i ∈ A.objects) :
    2*A.s.lambdaZ ≤ P.inset i ∧ P.inset i%2 = 0 := by
  unfold inset
  split
  · omega
  have a : 688*A.s.unitZ ≤ A.stock.width (P.host i) :=
    (A.fixed.widths (P.host_frame m)).1
  have b := (A.fixed.widths (P.host_frame m)).2.2
  have u := A.s.unit_even
  have v : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  have p := A.s.eta_pos
  unfold Size.lambdaZ at *
  omega

theorem top_width (m : i ∈ A.objects) :
    P.rightX i = P.leftX i + extent (A.stock.rad (P.label i)) (A.stock.len i) := by
  unfold rightX leftX inset
  rcases Finset.mem_union.mp m with h|h
  · obtain ⟨a,b⟩ := P.token_data h
    have lab : Label A.s.unitZ (A.stock.code (P.label i)) := A.numeric (P.destination h)
    rw [P.token_berth h,a,b,token_width lab,ite_eq_left h]
    omega
  obtain ⟨a,b⟩ := P.cover_data h
  have z : extent (coverRad A.s.unitZ) 30 = 510*A.s.unitZ := cover_width A.fixed.scale
  have w := (A.fixed.widths (P.cover_host h).1).2.2
  rw [P.cover_berth h,a,b,z,ite_eq_right (A.fixed.not_token h)]
  omega

theorem top_x_even (m : i ∈ A.objects) : P.leftX i%2 = 0 ∧ P.rightX i%2 = 0 := by
  have := A.edge_even (P.host i) (P.fromBar i)
  have := A.edge_even (P.host i) (P.toBar i)
  have := (P.inset_ok m).2
  unfold leftX rightX berthL berthR
  omega

end SquareHP.Rails.Instance.Assignment
