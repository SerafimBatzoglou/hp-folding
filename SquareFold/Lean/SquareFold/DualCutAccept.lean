module

public import SquareFold.SlotAccept
public import SquareFold.SitePrice
public import SquareFold.DualCutPrice

/-! Apply the new cap to both tests using the same actual partition. -/
@[expose] public section
namespace SquareFold.Units
open Middle Large

theorem cap29_mono {y E E' d d' : ℤ} (a : E' ≤ E) (c : d ≤ d') :
    cap29 y E d ≤ cap29 y E' d' := by
  unfold cap29
  split_ifs <;> omega

theorem dual_cut_accept (s t : Finset ℤ) {xs ys : List ℕ} {W q x y k B H M E F : ℤ} :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    let h := retained W x y H q l
    q = (marks s t).card → y = (pairs t).card → x = (pairs s).card →
    k = 2*(count t:ℤ)-t.card →
    Parts xs h → Parts ys (balanced W (E+q+r-x) (F+q+l) x k M) →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) +
      max 0 ((E+q+r-x)+(y+k)-((E+q+r-x)-x)*k) ≤ B →
    (xs.length = 2 → W ≤ 2*y → E ≤ x+Swing.allowance W y) →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B →
    (ys.length:ℤ) ≤ xs.length+l+r →
    sparse W q x y k B H M l r E F = false →
    (xs.length:ℤ) ≤ ys.length+(y+k)-(F+1)/2 →
    Parts ys (bisected W (E+q+r-x) (F+q+l) x k (balanced W (E+q+r-x) (F+q+l) x k M)) →
    (W = 29 → 19 ≤ y →
      Parts xs (cap29 y E (min (x-p.g) (x-(q-l+1)/2)))) →
    dualCuts W q x y k B H M l r E F = false := by
  intro p l r h eq num nx sing px py e f ordinary two posted gap prior rev cap more
  have old := exact_marks_sound W s t eq num nx sing px py e f ordinary two posted gap prior
  unfold dualCuts
  dsimp only
  refine Bool.or_eq_false_iff.mpr ⟨old,?_⟩
  have fast := Bonus.fast_price s t eq num nx sing
  obtain ⟨lo,hi,bill⟩ := Bonus.dual_price s t eq num nx sing
  let d := x-(q-l+1)/2
  have tight (t : ℤ) (ht : min (x-p.g) d ≤ t) : Parts xs (refinedCap W h y E t) := by
    unfold refinedCap
    split
    · rename_i ok
      have z := more ok.1 ok.2
      exact ⟨px.pos,fun i m => le_min (px.cap i m)
        ((z.cap i m).trans (cap29_mono le_rfl ht))⟩
    exact px
  have weak := tight d (min_le_right _ _)
  have both := tight _ le_rfl
  refine Bool.or_eq_false_iff.mpr ⟨weak.trial_accept cap e f ordinary posted two gap rev fast,?_⟩
  apply Bool.eq_false_iff.mpr
  intro all
  have failed := Middle.between all lo hi
  rcases Bool.or_eq_true_iff.mp failed with bad|bad
  · exact Bool.noConfusion ((both.trial_accept cap e f ordinary posted two gap rev fast).symm.trans bad)
  exact Bool.noConfusion ((both.trial_accept cap e f ordinary posted two gap rev
    (mul_le_mul_of_nonneg_left bill (by decide : (0:ℤ) ≤ 8))).symm.trans bad)

end SquareFold.Units
