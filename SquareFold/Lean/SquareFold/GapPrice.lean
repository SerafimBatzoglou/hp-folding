module

public import SquareFold.GapCut
public import SquareFold.Subselection

/-! Each pair in a cut without backbone incidences pays for all
the sites of either unit in half-contact prices. -/
@[expose] public section
namespace SquareFold.Cuts

theorem sum_covered {R : Finset ℤ} {S : Finset (ℤ × ℤ)}
    (key : ℤ × ℤ → ℤ) (f : ℤ → ℕ) (g : ℤ × ℤ → ℕ)
    (sub : ∀ p ∈ S, key p ∈ R) (paid : ∀ x ∈ R, ∃ p ∈ S, key p = x ∧ 2*f x ≤ g p) :
    2 * ∑ x ∈ R, f x ≤ ∑ p ∈ S, g p := by
  rw [Finset.mul_sum,← Finset.sum_fiberwise_of_maps_to sub g]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨p,hp,e,b⟩ := paid x hx
  exact b.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hp,e⟩))

variable {A B : Finset ℤ}

theorem Split.price (h : Split A B) (d : Disjoint A B)
    (a b : ℤ → ℕ) (price : ℤ × ℤ → ℕ)
    (hx : ∀ x y, 2*a x ≤ price (x,y)) (hy : ∀ x y, 2*b y ≤ price (x,y)) :
    ∃ k ∈ cuts A B, 2 * min (∑ x ∈ A, a x) (∑ y ∈ B, b y) ≤
      ∑ p ∈ A ×ˢ B with label A B p = k, price p := by
  obtain ⟨k,mem,u|v⟩ := h
  · refine ⟨k,mem,(Nat.mul_le_mul_left _ (min_le_left _ _)).trans
      (sum_covered Prod.fst a price (fun p hp =>
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) ?_)⟩
    intro x i
    obtain ⟨y,j,e⟩ := coversX d mem i (u x i)
    exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨i,j⟩,e⟩,rfl,hx _ _⟩
  refine ⟨k,mem,(Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    (sum_covered Prod.snd b price (fun p hp =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2) ?_)⟩
  intro y j
  obtain ⟨x,i,e⟩ := coversY d mem j (v y j)
  exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨i,j⟩,e⟩,rfl,hy _ _⟩

end SquareFold.Cuts

namespace SquareFold.Units
open SquareHP Cuts
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v : ℤ}

theorem pair_pays (rev : Bool) (A B : Finset (Idx w)) (x y : ℤ) :
    2*massA rev A x ≤ price rev A B (x,y) ∧ 2*massB rev B y ≤ price rev A B (x,y) := by
  simp only [price,massA,massB,mass]
  split_ifs <;> decide

theorem gap_price (d : Disjoint A B) (sep : Split (armA rev A) (armB rev B))
    (free : edges A B = ∅) (h : runPrice rev A B v false) :
    (min A.card B.card:ℤ) ≤ v := by
  obtain ⟨k,mem,e⟩ := sep.price (apart_arms _ _ _ d) (massA rev A) (massB rev B)
    (price rev A B) (fun x y => (pair_pays rev A B x y).1) (fun x y => (pair_pays rev A B x y).2)
  rw [sumA,sumB] at e
  have p : perCut rev A B v 2 (fun _ => 0) := cut_le _ _ _ false h
  have bound := p k mem
  have pos : 0 ≤ ∑ p ∈ armA rev A ×ˢ armB rev B with
      destination (armA rev A) (armB rev B) p = k, insertion rev A B 2 p := by
    apply Finset.sum_nonneg
    intro q _
    simp only [insertion]
    positivity
  simp only [bill,net,touches,free,Finset.filter_empty,Finset.card_empty,Nat.cast_zero,
    mul_zero,sub_zero,add_zero,← Nat.cast_sum] at bound
  omega

end SquareFold.Units
