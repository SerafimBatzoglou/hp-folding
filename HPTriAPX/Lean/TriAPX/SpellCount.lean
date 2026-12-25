module
public import TriAPX.BlockIndex

/-! Exact sizes, positive labels and count of H sites in the generated list. -/
@[expose] public section
namespace TriAPX.Spelling
open Finset
variable {α : Type} [Fintype α] (B : Spelling α)

theorem block_size (a : α) : (block B.word (B.first a)).card = 2*B.label a+1 := by
  symm
  rw [← card_range (2*B.label a+1)]
  refine card_bij (fun k h => B.point a k (Nat.le_of_lt_succ (mem_range.mp h))) ?_ ?_ ?_
  · intro k h
    exact B.block_iff.mpr ⟨k,_,rfl⟩
  · intro i hi j hj eq
    have := congrArg Fin.val eq
    simp only [point] at this
    omega
  intro i hi
  obtain ⟨k,le,rfl⟩ := B.block_iff.mp hi
  exact ⟨k,mem_range.mpr (Nat.lt_succ_of_le le),rfl⟩

theorem odd : OddBlocks B.word := by
  intro i hi
  obtain ⟨a,rfl⟩ := B.starts_iff.mp hi
  exact ⟨_,B.block_size a⟩

theorem marker_iff {i : Idx B.word} :
    i ∈ markers B.word ↔ ∃ a, i = B.first a ∧ 0 < B.label a := by
  rw [markers,mem_filter,B.starts_iff]
  constructor
  · rintro ⟨⟨a,rfl⟩,h⟩
    rw [B.block_size] at h
    exact ⟨a,rfl,by omega⟩
  rintro ⟨a,rfl,h⟩
  exact ⟨⟨a,rfl⟩,by rw [B.block_size]; omega⟩

theorem labels {a b : α} :
    (block B.word (B.first a)).card = (block B.word (B.first b)).card ↔ B.label a = B.label b := by
  rw [B.block_size,B.block_size]
  omega

theorem start_count : (starts B.word).card = Fintype.card α := by
  have eq : starts B.word = univ.image B.first := by
    ext i
    simp only [B.starts_iff,mem_image,mem_univ,true_and]
    exact exists_congr fun _ => eq_comm
  rw [eq,card_image_of_injective _ B.first_inj,card_univ]

theorem cover : hs B.word = univ.biUnion fun a => block B.word (B.first a) := by
  ext i
  rw [mem_biUnion]
  constructor
  · intro m
    obtain ⟨a,k,le,rfl⟩ := B.points m
    exact ⟨a,mem_univ _,B.block_iff.mpr ⟨k,le,rfl⟩⟩
  rintro ⟨_,_,h⟩
  exact (mem_filter.mp h).1

theorem hydrophobic : (hs B.word).card = ∑ a, (2*B.label a+1) := by
  rw [B.cover,card_biUnion]
  · exact sum_congr rfl fun a _ => B.block_size a
  intro a _ b _ ne
  exact disjoint_left.mpr fun _ i j =>
    ne (B.first_inj ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2))

end TriAPX.Spelling
