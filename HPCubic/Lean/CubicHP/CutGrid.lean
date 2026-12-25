module

public import CubicHP.CutClock

/-! The center graph is a disjoint union of three matchings.
Two potential vertical links at the ends are excluded because they
could be backbone edges. Deleting a dummy costs at most three. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Grid
open Finset

abbrev Pair := ℕ × ℕ

def parallel (n : ℕ) := (range (2*n)).image (fun i => (i,i))
def slant (n : ℕ) := (((range (2*n)).erase 0).erase n).image (fun i => (i,i-1))
def vertical (n : ℕ) :=
  (((range (2*n)).erase 0).erase (2*n-1)).image (fun i => (i,2*n-1-i))
def links (n : ℕ) := parallel n ∪ slant n ∪ vertical n

variable {i j n : ℕ}

theorem para : (i,j) ∈ parallel n ↔ i < 2*n ∧ j = i := by
  simp [parallel,eq_comm]; omega

theorem diag : (i,j) ∈ slant n ↔ i < 2*n ∧ 0 < i ∧ i ≠ n ∧ j = i-1 := by
  simp only [slant,mem_image,mem_erase,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨a,h,rfl,rfl⟩; omega
  · intro h; exact ⟨i,by omega,rfl,h.2.2.2.symm⟩

theorem vert : (i,j) ∈ vertical n ↔ i+1 < 2*n ∧ 0 < i ∧ j = 2*n-1-i := by
  simp only [vertical,mem_image,mem_erase,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨a,h,rfl,rfl⟩; omega
  · intro h; exact ⟨i,by omega,rfl,h.2.2.symm⟩

theorem separate (n : ℕ) : Disjoint (parallel n) (slant n) ∧
    Disjoint (parallel n ∪ slant n) (vertical n) := by
  constructor
  · rw [disjoint_left]
    rintro ⟨i,j⟩ x y
    have := para.mp x
    have := diag.mp y
    omega
  · rw [disjoint_left]
    rintro ⟨i,j⟩ x y
    rw [mem_union,para,diag] at x
    have := vert.mp y
    omega

theorem count (h : 0 < n) : (links n).card + 4 = 6*n := by
  have a : 0 ∈ range (2*n) := mem_range.mpr (by omega)
  have b : n ∈ (range (2*n)).erase 0 := by simp; omega
  have c : 2*n-1 ∈ (range (2*n)).erase 0 := by simp; omega
  rw [links,card_union_of_disjoint (separate n).2,card_union_of_disjoint (separate n).1,
    parallel,slant,vertical,card_image_iff.mpr,card_image_iff.mpr,card_image_iff.mpr,
    card_erase_of_mem b,card_erase_of_mem c,card_erase_of_mem a,card_range]
  · omega
  all_goals exact fun _ _ _ _ e => congrArg Prod.fst e

theorem span (p : (i,j) ∈ links n) :
    i < 2*n ∧ j < 2*n ∧ (i+1 < 2*n ∨ 0 < j) ∧ (0 < i ∨ j+1 < 2*n) := by
  rw [links,mem_union,mem_union,para,diag,vert] at p
  omega

set_option maxHeartbeats 600000 in
theorem adjacent (p : (i,j) ∈ links n) :
    Adj (Weave.center (2*n) false i) (Weave.center (2*n) true j) := by
  rw [links,mem_union,mem_union,para,diag,vert] at p
  unfold Weave.center Weave.flip Weave.row Weave.top
  split_ifs <;> simp [Weave.exchange,Weave.X,Weave.Y,Weave.Z,Adj,dirs,Prod.mk_sub_mk]
  all_goals omega

def Both (n : ℕ) (s : Finset Pair) :=
  (∀ p ∈ s, p.1 < 2*n ∧ p.2 < 2*n) ∧ Set.InjOn (@Prod.fst ℕ ℕ) (s : Set Pair) ∧ Set.InjOn (@Prod.snd ℕ ℕ) (s : Set Pair)

theorem matchings (n : ℕ) :
    Both n (parallel n) ∧ Both n (slant n) ∧ Both n (vertical n) := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals first
    | (rintro ⟨a,b⟩ p ⟨c,d⟩ q e
       simp only [Finset.mem_coe,para,diag,vert,Prod.mk.injEq] at *
       omega)
    | (rintro ⟨a,b⟩ p
       simp only [para,diag,vert] at *
       omega)

theorem matching_sum {s : Finset Pair} (h : Both n s) (f g : ℕ → ℕ) :
    (∑ p ∈ s, (f p.1 + g p.2)) ≤ (∑ i ∈ range (2*n), f i) + ∑ i ∈ range (2*n), g i := by
  rw [sum_add_distrib,← sum_image h.2.1,← sum_image h.2.2]
  apply Nat.add_le_add <;> apply sum_le_sum_of_subset
  · intro i m
    obtain ⟨p,b,rfl⟩ := mem_image.mp m
    exact mem_range.mpr (h.1 _ b).1
  · intro i m
    obtain ⟨p,b,rfl⟩ := mem_image.mp m
    exact mem_range.mpr (h.1 _ b).2

def intact (n : ℕ) (f g : ℕ → ℕ) :=
  (links n).filter fun p => f p.1 = 0 ∧ g p.2 = 0

theorem surviving (h : 0 < n) (f g : ℕ → ℕ) :
    6*n ≤ (intact n f g).card + 4 +
      3*((∑ i ∈ range (2*n), f i) + ∑ i ∈ range (2*n), g i) := by
  have r : (links n).card ≤ (intact n f g).card + ∑ p ∈ links n, (f p.1 + g p.2) := by
    rw [intact,card_filter,← sum_add_distrib]
    apply le_trans (show (links n).card ≤ ∑ _ ∈ links n, (1:ℕ) by simp)
    apply sum_le_sum
    intro p _
    split <;> omega
  rw [links,sum_union (separate n).2,sum_union (separate n).1] at r
  obtain ⟨a,b,c⟩ := matchings n
  have x := Nat.add_le_add (Nat.add_le_add (matching_sum a f g) (matching_sum b f g))
    (matching_sum c f g)
  have t := r.trans (Nat.add_le_add_left x _)
  have z := count h
  unfold links at z
  omega

end CubicHP.Ratio.Slide.Grid
