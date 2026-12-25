module

public import CubicHP.Lift

/-! Incidence counting over all translates of a box. Each occurrence
    has the same number of centers at any given radius. -/
@[expose] public section
namespace CubicHP.Code
variable {P : Type} {s : Finset P} {z : P → Site} {r : ℕ}

def localList (s : Finset P) (z : P → Site) (r : ℕ) (y : Site) :=
  s.filter fun x => z x ∈ box r y

theorem localList_sub (s : Finset P) (z : P → Site) (r : ℕ) (y : Site) :
    localList s z r y ⊆ s := Finset.filter_subset ..

theorem Limited.local_card (lim : Limited s z 2) (r : ℕ) (y : Site) :
    (localList s z r y).card ≤ 2*(2*r+1)^3 := by
  rw [← box_card r y]
  have small := lim.subset (localList_sub s z r y)
  exact Finset.card_le_mul_card_image_of_maps_to (fun _ h => (Finset.mem_filter.mp h).2)
    2 (fun x _ => small x)

theorem sum_lists (centers : Finset Site) (h : ∀ x ∈ s, box r (z x) ⊆ centers) :
    ∑ y ∈ centers, (localList s z r y).card = s.card * (2*r+1)^3 := by
  have eq (y : Site) : (localList s z r y).card =
      ∑ x ∈ s, if y ∈ box r (z x) then 1 else 0 := by
    have same : localList s z r y = s.filter fun x => y ∈ box r (z x) := by
      ext x
      simp only [localList,Finset.mem_filter]
      exact and_congr_right fun _ => ⟨box_symm,box_symm⟩
    rw [same,Finset.card_eq_sum_ones,Finset.sum_filter]
  have num (x : P) (hx : x ∈ s) :
      ∑ y ∈ centers, (if y ∈ box r (z x) then 1 else 0) = (2*r+1)^3 := by
    have same : centers.filter (· ∈ box r (z x)) = box r (z x) := by
      ext y
      rw [Finset.mem_filter]
      exact ⟨And.right,fun hy => ⟨h x hx hy,hy⟩⟩
    rw [← Finset.sum_filter,same,← Finset.card_eq_sum_ones,box_card]
  simp_rw [eq]
  rw [Finset.sum_comm,Finset.sum_congr rfl num,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]

theorem box_factor (r : ℕ) : (2*(2*r)+1)^3 ≤ 8*(2*r+1)^3 := by
  have h := Nat.pow_le_pow_left (show 2*(2*r)+1 ≤ 2*(2*r+1) by omega) 3
  rw [Nat.mul_pow] at h
  exact h

/-- A radius-r box about an affected parent is covered by centers
    whose radius-2r lists see its nearby competitor. -/
theorem double_count {Q : Type} (t : Finset Q) (parent : Q → P) (sub : ∀ a ∈ t, parent a ∈ s)
    (D C : ℕ)
    (localBound : ∀ y, D * (localList t (z ∘ parent) r y).card ≤
      C * (localList s z (2*r) y).card) :
    D * t.card ≤ 8 * C * s.card := by
  let centers := s.biUnion fun x => box (2*r) (z x)
  have all (x : P) (hx : x ∈ s) : box (2*r) (z x) ⊆ centers :=
    fun _ h => Finset.mem_biUnion.mpr ⟨x,hx,h⟩
  have inner (a : Q) (ha : a ∈ t) : box r ((z ∘ parent) a) ⊆ centers :=
    fun _ h => all _ (sub a ha) (box_mono h (by omega))
  have u := Finset.sum_le_sum (s := centers) fun y _ => localBound y
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_lists centers inner,sum_lists centers all] at u
  have factor := Nat.mul_le_mul_left C (Nat.mul_le_mul_left s.card (box_factor r))
  have pos : 0 < (2*r+1)^3 := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc D]
  exact (u.trans factor).trans (le_of_eq (by ac_rfl))

end CubicHP.Code
