module

public import SquareFold.ShiftCut

/-! Keep the extra half contact on a singleton against a singleton.
The resulting block threshold is RETAIN §4, equation (4). -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Cuts Middle

theorem half_price {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v : ℤ}
    (d : Disjoint A B) (sep : Split (armA rev A) (armB rev B))
    (free : edges A B = ∅) (h : runPrice rev A B v false) (eq : units A = units B) :
    (A.card:ℤ) + B.card + units A ≤ 2*v+1 := by
  obtain ⟨k,mem,sz,l,r⟩ := sep.full (apart_arms _ _ _ d)
    (by rw [cardA,cardB,eq]) (massA rev A) (massB rev B)
  let S := (armA rev A ×ˢ armB rev B).filter fun p =>
    label (armA rev A) (armB rev B) p = k
  have e : ∑ p ∈ S, (massA rev A p.1 + massB rev B p.2 + 1) ≤
      ∑ p ∈ S, price rev A B p := by
    apply Finset.sum_le_sum
    intro p _
    simp only [price,massA,massB,mass]
    split_ifs <;> decide
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,l,r,sumA,sumB,
    Finset.sum_const,sz,cardA,nsmul_eq_mul,Nat.cast_id] at e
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

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {c : ℕ}

def halfValue (A B : Finset (Idx w)) : ℤ :=
  let n := min (units A:ℤ) (units B:ℤ)
  3*n + min n (A.card-units A) + min n (B.card-units B)

theorem half_witness (l : A ⊆ (arms w c).1) (r : B ⊆ (arms w c).2)
    (s : ArcSeparated rev A B) (free : ∀ i ∈ A, ∀ j ∈ B, ¬ Along i j) :
    ∃ f : Fold w, blockValue A B ≤ score c f ∧ halfValue A B ≤ 2*score c f+1 := by
  let n := min (units A) (units B)
  obtain ⟨U,u,_,eu,ku⟩ := chooseA rev n (min_le_left _ _)
  obtain ⟨T,t,_,et,kt⟩ := chooseB rev n (min_le_right _ _)
  obtain ⟨f,e⟩ := Sites.subset_witness (w := w) (c := c) rev (u.trans l) (t.trans r)
  refine ⟨f,?_⟩
  have := limits A
  have := limits B
  have d := (arms_disjoint w c).mono (u.trans l) (t.trans r)
  have no : edges U T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p m
    obtain ⟨i,b⟩ := Finset.mem_filter.mp m
    obtain ⟨a,h⟩ := Finset.mem_product.mp i
    exact free _ (u a) _ (t h) b
  unfold halfValue blockValue
  dsimp only
  by_cases ne : (armA rev U).Nonempty
  · have := half_price d ((s.mono u t).split ne) no (e false) (eu.trans et.symm)
    have := full_price d ((s.mono u t).split ne) no (e false) (eu.trans et.symm)
    unfold n at *
    omega
  rw [← Finset.card_pos,cardA] at ne
  unfold n at *
  unfold score
  omega

namespace Arc
variable {s t : Finset ℤ}

theorem Safe.six_limit (ok : Safe s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Fold w, ∀ W k : ℤ, score c f < W → 3*((s.card:ℤ)-count s) ≤ W →
      3*W+k+1 ≤ 5*(count s:ℤ)+s.card →
      2*(count t:ℤ)-t.card ≤ k+2 → (t.card:ℤ)+(s.card-count s) ≤ W-1 := by
  obtain ⟨A,a,rfl⟩ := indices l
  obtain ⟨B,b,rfl⟩ := indices r
  have no : ∀ i ∈ A, ∀ j ∈ B, ¬ Along i j := by
    intro i m j n edge
    have := ok.free _ (Finset.mem_image_of_mem _ m) _ (Finset.mem_image_of_mem _ n)
    have := signed_bond rev edge
    omega
  obtain ⟨f,earned⟩ := half_witness a b (rev := rev) ok.ordered no
  refine ⟨f,?_⟩
  simp only [X_card,X_count]
  intro W k low few enough singles
  obtain ⟨base,half⟩ := earned
  unfold blockValue at base
  unfold halfValue at half
  dsimp only at base half
  have := limits A
  have := limits B
  omega

end Arc
end SquareFold.Units
