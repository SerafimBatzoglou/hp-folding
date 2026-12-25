module

public import SquareFold.KeepCredit

/-! Price the concrete ordered pairs. Return the Y coordinate
to the common frame before consulting the cut label. -/
@[expose] public section
namespace SquareFold.Units.Bonus

def common (p : ℤ × ℤ) := (p.1,-1-p.2)

theorem common_inj : Function.Injective common := by
  intro p q e
  have a := congrArg Prod.snd e
  dsimp only [common] at a
  have b := congrArg Prod.fst e
  exact Prod.ext b (by omega)

theorem reflect_sub {R T : Finset ℤ} (h : R ⊆ T) : reflect (-1) R ⊆ reflect (-1) T :=
  Finset.image_mono _ h

theorem mapped {R T : Finset ℤ} {p : ℤ × ℤ} (h : p ∈ R ×ˢ T) :
    common p ∈ R ×ˢ reflect (-1) T := by
  obtain ⟨a,b⟩ := Finset.mem_product.mp h
  exact Finset.mem_product.mpr ⟨a,Finset.mem_image.mpr ⟨_,b,rfl⟩⟩

variable (s t : Finset ℤ)

def openings := (hits s t ×ˢ hits t s).filter fun p =>
  Cuts.opens (heads s) (reflect (-1) (heads t)) (common p)

theorem opening_bound (d : Disjoint (heads s) (reflect (-1) (heads t))) :
    ((openings s t).card:ℤ) ≤ (((marks s t).card:ℤ)-(matrix s t).f) +
        (((marks s t).card:ℤ)-(matrix s t).g) := by
  have a := Cuts.subproduct d (hits_sub s t) (reflect_sub (hits_sub t s))
  have b : (openings s t).card ≤ (hits s t).card + (reflect (-1) (hits t s)).card := by
    apply le_trans _ a
    apply Finset.card_le_card_of_injOn common _ common_inj.injOn
    intro p h
    obtain ⟨hp,g⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨mapped hp,g⟩
  rw [reflect_card] at b
  have c := hits_card s t
  have e := hits_card t s
  rw [marks_symm t s] at e
  simp only [matrix]
  omega

def token (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℤ := if common p ∈ S then 1 else 0

theorem tally {S : Finset (ℤ × ℤ)} (h : S ⊆ heads s ×ˢ heads t) :
    (∑ p ∈ heads s ×ˢ reflect (-1) (heads t), token S p) = S.card := by
  have eq : ((heads s ×ˢ reflect (-1) (heads t)).filter fun p => common p ∈ S) =
      S.image common := by
    ext p
    rw [Finset.mem_filter,Finset.mem_image]
    have inv (q : ℤ × ℤ) : common (common q) = q := by
      exact Prod.ext rfl (by dsimp only [common]; omega)
    constructor
    · exact fun g => ⟨_,g.2,inv p⟩
    rintro ⟨q,hq,rfl⟩
    exact ⟨mapped (h hq),by rw [inv]; exact hq⟩
  unfold token
  rw [← Finset.sum_filter,eq,Finset.sum_const,Finset.card_image_of_injective _ common_inj,
    nsmul_eq_mul,mul_one]

def award (p : ℤ × ℤ) :=
  token (firstCredit s t (openings s t)) p + token (secondCredit s t) p +
    2*token (deep s t) p + token (shallow s t) p

theorem enough (d : Disjoint (heads s) (reflect (-1) (heads t))) :
    (matrix s t).credit ≤ ∑ p ∈ heads s ×ˢ reflect (-1) (heads t), award s t p := by
  have h := Finset.product_subset_product (hits_sub s t) (hits_sub t s)
  have k : secondCredit s t ⊆ heads s ×ˢ heads t :=
    (Finset.sdiff_subset.trans (twice_sub _ _)).trans
      (Finset.product_subset_product (firsts_sub _ _) (firsts_sub _ _))
  have a : shallow s t ⊆ heads s ×ˢ heads t :=
    (shallow_sub _ _).trans (Finset.subset_union_right.trans ((eligible _ _).trans h))
  unfold award
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,
    tally _ _ ((first_sub s t (openings s t)).trans h),tally _ _ k,
    tally _ _ (deep_sub s t),tally _ _ a]
  exact total_bound s t _ (opening_bound s t d)

end SquareFold.Units.Bonus
