module

public import HP3D.ExtraMasks

/-! Pointwise and finite-sum estimates for the five new terms. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Way

def bonus (v : Bool → ℝ) (f : Way → ℝ) :=
  2*v false + 2*v true + f flat + f tilt + f high

def extraPrice (r : Test → ℝ) (b : Bool) :=
  bonus (fun d => vPrice r d b) (fun w => fPrice r w b)

namespace Sample
variable (t : Sample)

def atV (h : 6 ≤ t.n) (u : t.Shifts) (i : Ix) (d : Bool) :=
  let s := t.sheet h u
  unitR (s.forced t.a t.s d i && s.forced t.a t.s d (nextZ i))

def atF (h : 6 ≤ t.n) (u : t.Shifts) (i : Ix) (w : Way) :=
  let s := t.sheet h u
  unitR (s.forced t.a t.s false i && s.forced t.a t.s false (peer w i))

def earned (h : 6 ≤ t.n) (u : t.Shifts) (i : Ix) :=
  if (t.sheet h u).deep i then bonus (t.atV h u i) (t.atF h u i) else 0

theorem price_unit (b : Bool) :
    0 ≤ extraPrice t.overall b ∧ extraPrice t.overall b ≤ 7 := by
  have m (p q : ℝ) (x : 0 ≤ p ∧ p ≤ 1) (y : 0 ≤ q ∧ q ≤ 1) :
      0 ≤ p*q ∧ p*q ≤ 1 :=
    ⟨mul_nonneg x.1 y.1,(mul_le_of_le_one_left y.1 x.2).trans y.2⟩
  have v (d : Bool) : 0 ≤ vPrice t.overall d b ∧ vPrice t.overall d b ≤ 1 := by
    unfold vPrice overall
    exact m _ _ (mean_bounds ..) (m _ _ (mean_bounds ..) (mean_bounds ..))
  have z (w : Way) : 0 ≤ fPrice t.overall w b ∧ fPrice t.overall w b ≤ 1 := by
    unfold fPrice overall
    exact m _ _ (mean_bounds ..)
      (m _ _ (mean_bounds ..) (m _ _ (mean_bounds ..) (mean_bounds ..)))
  unfold extraPrice bonus
  constructor <;> linarith only [z flat,z tilt,z high,v false,v true]

theorem from_filter (I : Finset Ix) (b : Ix → Prop) (p q : Ix → Bool) :
    (∑ i ∈ I, if b i then unitR (p i && q i) else 0) =
      ((I.filter fun i => b i ∧ p i ∧ q i).card:ℝ) := by
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_congr rfl
  intro i _
  simp [unitR,ite_and]

theorem earned_sum (h : 6 ≤ t.n) (u : t.Shifts) :
    (∑ i ∈ t.cells, t.earned h u i) = ((t.sheet h u).extra t.a t.s:ℝ) := by
  have v (d : Bool) :
      (∑ i ∈ t.cells, if (t.sheet h u).deep i then t.atV h u i d else 0) =
        ((t.sheet h u).tower t.a t.s d).card := by
    unfold atV tower
    apply from_filter
  have f (w : Way) :
      (∑ i ∈ t.cells, if (t.sheet h u).deep i then t.atF h u i w else 0) =
        ((t.sheet h u).facing t.a t.s w).card := by
    unfold atF facing
    apply from_filter
  have w (i : Ix) : t.earned h u i = bonus
      (fun d => if (t.sheet h u).deep i then t.atV h u i d else 0)
      (fun j => if (t.sheet h u).deep i then t.atF h u i j else 0) := by
    unfold earned bonus; split <;> simp
  simp only [w,bonus,sum_add_distrib,← mul_sum,v,f,extra,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat]

def margin (i : Ix) := rim (2*t.n) 6 i.1 + rim t.width (t.span+3) i.2

theorem margin_sum : (∑ i ∈ t.cells, t.margin i) ≤ 28*t.width := by
  simp only [cells,margin,sum_product,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum]
  have r := mul_le_mul_of_nonneg_left (rim_sum (2*t.n) 6) (Nat.cast_nonneg (α:=ℝ) t.width)
  have q := mul_le_mul_of_nonneg_left (rim_sum t.width (t.span+3))
    (Nat.cast_nonneg (α:=ℝ) (2*t.n))
  have e : (t.width:ℝ) = t.n*(t.span:ℝ) := by exact_mod_cast t.width_span
  have b : (t.n:ℝ) ≤ t.width := by exact_mod_cast t.width_ge
  push_cast at r q ⊢
  linarith only [r,q,e,b]

theorem rate_earned (h : 6 ≤ t.n) (g : t.GoodExtra) (i : Ix) :
    extraPrice t.overall (odd i.1) ≤
      expect (fun d => t.earned h d i) + 48*(1/(t.n:ℝ)) + 7*t.margin i := by
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  by_cases e : (t.sheet h t.emptyShifts).deep i
  · have q (u : t.Shifts) : (t.sheet h u).deep i := e
    simp only [extraPrice,earned,q,ite_true,bonus,expect.add,expect.mul,atV,atF]
    have f (w : Way) := (abs_le.mp (f_approx e g w)).1
    have v (d : Bool) := (abs_le.mp (v_approx e g d)).1
    have m : 0 ≤ t.margin i := add_nonneg (rim_nonneg ..) (rim_nonneg ..)
    linarith only [v false,v true,f flat,f tilt,f high,m]
  have q (u : t.Shifts) : ¬(t.sheet h u).deep i := e
  have m : 1 ≤ t.margin i := by
    by_cases z : 6 ≤ i.1 ∧ i.1+6 < 2*t.n
    · have b : ¬(t.span+3 ≤ i.2 ∧ i.2+(t.span+3) < t.width) := fun g => e ⟨z.1,z.2,g⟩
      exact le_add_of_nonneg_of_le (rim_nonneg ..) (rim_full b (by omega))
    exact le_add_of_le_of_nonneg (rim_full z (by decide)) (rim_nonneg ..)
  simp only [earned,q,ite_false,expect.const]
  linarith only [m,(t.price_unit (odd i.1)).2,show (0:ℝ) ≤ 1/t.n by positivity]

end Sample
end
end HP3D.Profile
