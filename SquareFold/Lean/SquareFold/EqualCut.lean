module

public import SquareFold.KeepUnits

/-! When the two arms have the same number of units in separate
arcs, the cut covering one side is a perfect matching. -/
@[expose] public section
namespace SquareFold.Cuts
open SquareFold.Units

variable {A B : Finset ℤ}

theorem project {S : Finset (ℤ × ℤ)} {U : Finset ℤ} (f : ℤ × ℤ → ℤ)
    (sub : ∀ p ∈ S, f p ∈ U) (inj : Set.InjOn f ↑S) :
    S.card ≤ U.card ∧ (U.card ≤ S.card → ∀ g : ℤ → ℕ, ∑ p ∈ S, g (f p) = ∑ x ∈ U, g x) := by
  refine ⟨Finset.card_le_card_of_injOn f sub inj,fun h g => ?_⟩
  have e : S.image f = U := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr sub)
    (by rwa [Finset.card_image_of_injOn inj])
  rw [← Finset.sum_image inj,e]

theorem Split.full (h : Split A B) (d : Disjoint A B) (eq : A.card = B.card) (a b : ℤ → ℕ) :
    ∃ k ∈ cuts A B, let S := (A ×ˢ B).filter fun p => label A B p = k
                    S.card = A.card ∧ (∑ p ∈ S, a p.1) = ∑ x ∈ A, a x ∧
                    (∑ p ∈ S, b p.2) = ∑ y ∈ B, b y := by
  obtain ⟨k,mem,r⟩ := h
  let S := (A ×ˢ B).filter fun p => label A B p = k
  have onS (p) (i : p ∈ S) : p.1 ∈ A ∧ p.2 ∈ B ∧ Fits A B k p.1 p.2 := by
    obtain ⟨m,e⟩ := Finset.mem_filter.mp i
    obtain ⟨l,v⟩ := Finset.mem_product.mp m
    exact ⟨l,v,by rw [← e]; exact fits d l v⟩
  obtain ⟨l,u⟩ := project (S := S) (U := A) Prod.fst (fun p i => (onS p i).1)
    (fun p i q j e => Prod.ext e (uniqueY (onS p i).2.1 (onS q j).2.1
      (onS p i).2.2 (by rw [e]; exact (onS q j).2.2)))
  obtain ⟨_,v⟩ := project (S := S) (U := B) Prod.snd (fun p i => (onS p i).2.1)
    (fun p i q j e => Prod.ext (uniqueX (onS p i).1 (onS q j).1 (onS p i).2.2
      (by rw [e]; exact (onS q j).2.2)) e)
  have g : A.card ≤ S.card := by
    rcases r with r|r
    · have sub : A ⊆ S.image Prod.fst := by
        intro x i
        obtain ⟨y,j,e⟩ := coversX d mem i (r _ i)
        exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨i,j⟩,e⟩,rfl⟩
      exact (Finset.card_le_card sub).trans Finset.card_image_le
    have sub : B ⊆ S.image Prod.snd := by
      intro y j
      obtain ⟨x,i,e⟩ := coversY d mem j (r _ j)
      exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨i,j⟩,e⟩,rfl⟩
    exact eq.trans_le ((Finset.card_le_card sub).trans Finset.card_image_le)
  exact ⟨k,mem,le_antisymm l g,u g a,v (eq.symm.trans_le g) b⟩

end SquareFold.Cuts

namespace SquareFold.Units
open SquareHP Cuts

theorem full_price {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v : ℤ}
    (d : Disjoint A B) (sep : Split (armA rev A) (armB rev B))
    (free : edges A B = ∅) (h : runPrice rev A B v false) (eq : units A = units B) :
    (A.card:ℤ) + B.card ≤ v + units A := by
  obtain ⟨k,mem,sz,l,r⟩ := sep.full (apart_arms _ _ _ d)
    (by rw [cardA,cardB,eq]) (massA rev A) (massB rev B)
  let S := (armA rev A ×ˢ armB rev B).filter fun p =>
    label (armA rev A) (armB rev B) p = k
  have e : ∑ p ∈ S, (2*massA rev A p.1 + 2*massB rev B p.2) ≤
      ∑ p ∈ S, (price rev A B p + 2) := by
    apply Finset.sum_le_sum
    intro p _
    simp only [price,massA,massB,mass]
    split_ifs <;> decide
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,l,r,sumA,sumB,
    Finset.sum_add_distrib,Finset.sum_const,sz,cardA,nsmul_eq_mul,Nat.cast_id] at e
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
  unfold S at e
  omega

end SquareFold.Units
