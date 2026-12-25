module

public import TriAPX.Model

/-! Double counting in the ambient 6-regular graph. This identity applies
to all words including empty ones and does not assume a target shape. -/
@[expose] public section

namespace TriAPX

/-- Oriented mixed edges recorded by their black endpoint and outgoing step. -/
def boundary (X : Finset Site) : Finset (Site × Site) :=
  (X ×ˢ dirs).filter (fun e => e.1 + e.2 ∉ X)

def inside (X : Finset Site) : Finset (Site × Site) :=
  (X ×ˢ dirs).filter (fun e => e.1 + e.2 ∈ X)

theorem degree_count (X : Finset Site) :
    (inside X).card + (boundary X).card = X.card * 6 := by
  unfold inside boundary
  rw [Finset.card_filter_add_card_filter_not, Finset.card_product, card_dirs]

/-- Number of covalent H-H edges, computed from the input alone. -/
def bonds (w : Word) : Finset (Idx w × Idx w) :=
  ((hs w) ×ˢ (hs w)).filter (fun ij => ij.1.val + 1 = ij.2.val)

namespace Fold
variable {w : Word} (f : Fold w)

theorem ordered_geometric : f.neighbors.card = (inside f.black).card := by
  refine Finset.card_bij (fun ij _ => (f.pos ij.1, f.pos ij.2 - f.pos ij.1)) ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    obtain ⟨hh, adj⟩ := Finset.mem_filter.mp h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨f.pos_black.mpr hi, adj⟩, ?_⟩
    simp only [add_sub_cancel, pos_black]
    exact hj
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain rfl := f.avoid h.1
    obtain rfl := f.avoid (sub_left_inj.mp h.2)
    rfl
  · rintro ⟨x,v⟩ h
    obtain ⟨xp, hv⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hd⟩ := Finset.mem_product.mp xp
    change x ∈ f.black at hx
    change x + v ∈ f.black at hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp hv
    have diff : f.pos j - f.pos i = v := by rw [eq, add_sub_cancel_left]
    refine ⟨(i,j), ?_, Prod.ext rfl diff⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,
      show f.pos j - f.pos i ∈ dirs by rw [diff]; exact hd⟩

def forward : Finset (Idx w × Idx w) :=
  f.neighbors.filter (fun ij => ij.1.val < ij.2.val)

theorem ordered_twice : f.neighbors.card = 2 * f.forward.card := by
  have rev : f.forward.card =
      (f.neighbors.filter (fun ij => ¬ ij.1.val < ij.2.val)).card := by
    refine Finset.card_bijective _ (Equiv.prodComm (Idx w) (Idx w)).bijective ?_
    rintro ⟨i,j⟩
    simp only [forward, neighbors, Finset.mem_filter, Finset.mem_product,
      Equiv.prodComm_apply, Prod.swap_prod_mk]
    constructor
    · rintro ⟨⟨⟨hi,hj⟩,ha⟩,lt⟩
      exact ⟨⟨⟨hj,hi⟩,ha.symm⟩, by omega⟩
    · rintro ⟨⟨⟨hj,hi⟩,ha⟩,lt⟩
      have ne : j.val ≠ i.val := fun e => ha.ne (congrArg f.pos (Fin.ext e))
      exact ⟨⟨⟨hi,hj⟩,ha.symm⟩, by omega⟩
  have split := Finset.card_filter_add_card_filter_not (s := f.neighbors)
    (fun ij => ij.1.val < ij.2.val)
  change f.forward.card + _ = _ at split
  omega

theorem forward_count : f.forward.card = f.score + (bonds w).card := by
  have yes : f.forward.filter (fun ij => ij.1.val + 1 < ij.2.val) = f.contacts := by
    ext ⟨i,j⟩
    simp only [forward, contacts, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  have no : f.forward.filter (fun ij => ¬ ij.1.val + 1 < ij.2.val) = bonds w := by
    ext ⟨i,j⟩
    simp only [forward, neighbors, bonds, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hh,_⟩,lt⟩,le⟩
      exact ⟨hh, by omega⟩
    · rintro ⟨hh,h⟩
      exact ⟨⟨⟨hh, f.step i j h⟩, by omega⟩, by omega⟩
  unfold score
  rw [← yes, ← no, Finset.card_filter_add_card_filter_not]

/-- Exactly twice the geometric H adjacency count plus the edge boundary. -/
theorem score_identity :
    2 * (f.score + (bonds w).card) + (boundary f.black).card = (hs w).card * 6 := by
  rw [← f.forward_count, ← f.ordered_twice, f.ordered_geometric,
      degree_count, f.card_black]

end Fold
end TriAPX
