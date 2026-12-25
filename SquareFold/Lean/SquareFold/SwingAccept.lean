module

public import SquareFold.CountAccept
public import SquareFold.SwingScan

/-! Feed the two-run cap and ordinary rounding saving to the same
part counts, before using the mark prices on the posted bill. -/
@[expose] public section
namespace SquareFold.Large.Parts
open Middle
variable {xs ys : List ℕ} {W X Y δ h c E F l r B C G : ℤ}

theorem swing_accept (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + δ ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (two : xs.length = 2 → W ≤ 2*Y → E ≤ X+Swing.allowance W Y)
    (gap : (ys.length:ℤ) ≤ xs.length+l+r) (charge : C ≤ 8*G) :
    swingFail W X Y δ B h c E F l r C = false := by
  apply Bool.eq_false_iff.mpr
  intro scan
  obtain ⟨bounds,all⟩ := Bool.and_eq_true_iff.mp scan
  obtain ⟨hp,cp,ep,fp⟩ := of_decide_eq_true bounds
  obtain ⟨p,lp⟩ := x.min_count e hp ep
  obtain ⟨u,lu⟩ := y.min_count f cp fp
  rw [mul_assoc] at ordinary
  have cap : (xs.length:ℤ)*ys.length ≤ (B-δ)/2 - minimumPairs E F h c := by
    have := minimum_lower x y e f
    omega
  have i := between all lp ((Int.le_ediv_iff_mul_le (by omega)).mpr
    ((mul_le_mul_of_nonneg_left lu (by omega)).trans cap))
  rw [Bool.or_eq_true] at i
  rcases i with bad|more
  · obtain ⟨size,len,low⟩ := of_decide_eq_true bad
    exact low.not_ge (two (by omega) size)
  have j := between more lu (le_min gap ((Int.le_ediv_iff_mul_le (by omega)).mpr
    (by rw [mul_comm]; exact cap)))
  have k := of_decide_eq_true j
  rw [mul_assoc 4] at k
  have := x.peel_minimum y e f
  omega

end SquareFold.Large.Parts

namespace SquareFold.Units
open Middle Large

def WithSwing (W : ℤ) (reject : ChargeTest) : Prop :=
  ∀ (s t : Finset ℤ) {xs ys : List ℕ} {q x y k B H M E F : ℤ},
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    q = (marks s t).card → y = (pairs t).card → x = (pairs s).card →
    k = 2*(count t:ℤ)-t.card →
    Parts xs (retained W x y H q l) →
    Parts ys (balanced W (E+q+r-x) (F+q+l) x k M) →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) +
      max 0 ((E+q+r-x)+(y+k)-((E+q+r-x)-x)*k) ≤ B →
    (xs.length = 2 → W ≤ 2*y → E ≤ x+Swing.allowance W y) →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B →
    (ys.length:ℤ) ≤ xs.length+l+r →
    sparse W q x y k B H M l r E F = false →
    reject q x y k B H M l r E F = false


theorem swing_sound (W : ℤ) : WithSwing W (twoRuns W) := by
  intro s t xs ys q x y k B H M E F p l r eq num nx sing px py e f ordinary two posted gap prior
  unfold twoRuns
  dsimp only
  rw [prior]
  simp only [Bool.false_eq_true,↓reduceIte]
  split
  · rename_i big
    refine Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨?_,?_⟩,?_⟩
    · apply Bool.and_eq_false_iff.mpr
      by_cases ok : flatReady q y k l r
      · exact Or.inr (px.swing_accept py e f ordinary posted two gap (Bonus.flat_price s t eq num nx sing ok))
      exact Or.inl (decide_eq_false ok)
    · apply Bool.and_eq_false_iff.mpr
      by_cases dense : q+2 ≤ y
      · exact Or.inr (px.swing_accept py e f ordinary posted two gap (Bonus.split_price s t eq num nx sing big dense))
      exact Or.inl (decide_eq_false dense)
    apply Bool.and_eq_false_iff.mpr
    by_cases many : q+2 ≤ y ∧ 2 ≤ r
    · right
      obtain ⟨lo,hi,z⟩ := Bonus.curve_price s t eq num nx sing big many.1
      apply Bool.eq_false_iff.mpr
      intro all
      have ok := Middle.between all lo (by omega)
      exact Bool.noConfusion ((px.swing_accept py e f ordinary posted two gap (z many.2)).symm.trans ok)
    exact Or.inl (decide_eq_false many)
  rfl

end SquareFold.Units
