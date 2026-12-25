module

public import SquareFold.Opening

/-! A base pair on either side of the division of the two arcs
sends its outgoing block to the cut beginning at its Y. This
includes cuts which have no base pair of their own. -/
@[expose] public section
namespace SquareFold.Cuts

variable (A B : Finset ℤ)

def boundary (p : ℤ × ℤ) : Prop :=
  let c := label A B p
  pos A B c p.1 + 1 = B.card ∧ pos A B c p.2 = B.card

instance (p : ℤ × ℤ) : Decidable (boundary A B p) := by
  unfold boundary
  dsimp
  infer_instance

def destination (p : ℤ × ℤ) :=
  if boundary A B p then rank A B p.2 else label A B p

variable {A B} {c x y : ℤ}

theorem destination_mem (d : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) :
    destination A B (x,y) ∈ cuts A B := by
  unfold destination
  split
  · exact Finset.mem_Ico.mpr (rank_bounds (Finset.mem_union_right A hy))
  exact (fits d hx hy).valid

/-- This is precisely the X-to-Y opening test in the insertion loop. -/
theorem transfer (d : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) (hc : c ∈ cuts A B) :
    boundary A B (x,y) ∧ destination A B (x,y) = c ↔
    pos A B c x + 1 = size A B ∧ pos A B c y = 0 := by
  have h := fits d hx hy
  have := Finset.mem_Ico.mp hc
  have := Finset.mem_Ico.mp h.valid
  have := rank_bounds (Finset.mem_union_left B hx)
  have := rank_bounds (Finset.mem_union_right A hy)
  have := h.left
  have := h.right
  suffices aux : boundary A B (x,y) ∧ rank A B y = c ↔
      pos A B c x + 1 = size A B ∧ pos A B c y = 0 by
    rw [← aux]
    exact and_congr_right fun e => by rw [destination,ite_eq_left e]
  simp only [boundary,pos] at *
  omega

theorem transfer_inj {u v : ℤ} (d : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B)
    (hu : u ∈ A) (hv : v ∈ B) (a : boundary A B (x,y)) (b : boundary A B (u,v))
    (e : destination A B (x,y) = destination A B (u,v)) : (x,y) = (u,v) := by
  have c := destination_mem d hu hv
  obtain ⟨l,r⟩ := (transfer d hx hy c).mp ⟨a,e⟩
  obtain ⟨l',r'⟩ := (transfer d hu hv c).mp ⟨b,rfl⟩
  exact Prod.ext
    (pos_inj (Finset.mem_union_left B hx) (Finset.mem_union_left B hu)
      (add_right_cancel (l.trans l'.symm)))
    (pos_inj (Finset.mem_union_right A hy) (Finset.mem_union_right A hv)
      (r.trans r'.symm))

/-- Either label partitions exactly the same product. -/
theorem aggregate {M : Type} [AddCommMonoid M] (d : Disjoint A B) (F : ℤ × ℤ → M) :
    (∑ c ∈ cuts A B, ∑ p ∈ A ×ˢ B with label A B p = c, F p) = ∑ p ∈ A ×ˢ B, F p ∧
    (∑ c ∈ cuts A B, ∑ p ∈ A ×ˢ B with destination A B p = c, F p) =
      ∑ p ∈ A ×ˢ B, F p := by
  constructor <;> apply Finset.sum_fiberwise_of_maps_to _ F <;> rintro ⟨x,y⟩ hp <;>
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  · exact (fits d hx hy).valid
  exact destination_mem d hx hy

end SquareFold.Cuts
