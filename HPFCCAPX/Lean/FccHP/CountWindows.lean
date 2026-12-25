module

public import FccHP.StreamGeometry

/-! Double counting with translated integer boxes. A window of
radius 2S has diameter at most 4S. Every pair at distance at most
S belongs to all these windows centered within S of either point. -/
@[expose] public section
namespace FccHP.Coding
variable {α β γ δ : Type} {X : Finset α} {Z : Finset Site} {S R n m K : ℕ}
  {loc : α → Site} {c : Site}

def window (X : Finset α) (loc : α → Site) (r : ℕ) (c : Site) :=
  X.filter (fun i => loc i ∈ box r c)

theorem mem_window {i : α} :
    i ∈ window X loc S c ↔ i ∈ X ∧ loc i ∈ box S c := Finset.mem_filter

theorem diameter {i j : α}
    (hi : i ∈ window X loc (2*S) c) (hj : j ∈ window X loc (2*S) c) :
    loc j ∈ box (4*S) (loc i) :=
  box_mono (box_add (box_symm (mem_window.mp hi).2) (mem_window.mp hj).2) (by omega)

theorem count_windows (X : Finset α) (loc : α → Site) (r : ℕ) (Z : Finset Site) :
    ∑ c ∈ Z, (window X loc r c).card = ∑ i ∈ X, (Z ∩ box r (loc i)).card := by
  simp only [window,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Z ∩ box r (loc i) = Z.filter (fun c => c ∈ box r (loc i)) by
      ext; simp,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro z _
  simp only [show loc i ∈ box r z ↔ z ∈ box r (loc i) from ⟨box_symm,box_symm⟩]

theorem count_upper (X : Finset α) (loc : α → Site) (r : ℕ) (Z : Finset Site) :
    ∑ c ∈ Z, (window X loc r c).card ≤ X.card * (2*r+1)^3 := by
  rw [count_windows]
  have h : ∀ i ∈ X, (Z ∩ box r (loc i)).card ≤ (2*r+1)^3 :=
    fun i _ => (Finset.card_le_card Finset.inter_subset_right).trans_eq (box_card r (loc i))
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum h

theorem count_exact (X : Finset α) (loc : α → Site) (r : ℕ) :
    let Z := X.biUnion (fun i => box r (loc i))
    ∑ c ∈ Z, (window X loc r c).card = X.card * (2*r+1)^3 := by
  intro Z
  rw [count_windows]
  have h : ∀ i ∈ X, (Z ∩ box r (loc i)).card = (2*r+1)^3 := by
    intro i hi
    have sub : box r (loc i) ⊆ Z := fun x m => Finset.mem_biUnion.mpr ⟨i,hi,m⟩
    rw [Finset.inter_eq_right.mpr sub,box_card]
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]

end FccHP.Coding
