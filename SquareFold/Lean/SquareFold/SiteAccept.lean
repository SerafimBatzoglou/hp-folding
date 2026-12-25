module

public import SquareFold.SlotAccept
public import SquareFold.SitePrice

/-! Apply the new cap to both tests using the same actual partition. -/
@[expose] public section
namespace SquareFold.Units
open Middle Large

theorem site_accept (s t : Finset ℤ) {xs ys : List ℕ} {W q x y k B H M E F : ℤ} :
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
    halves W q x y k B H M l r E F = false := by
  intro p l r h eq num nx sing px py e f ordinary two posted gap prior rev cap
  have old := exact_marks_sound W s t eq num nx sing px py e f ordinary two posted gap prior
  unfold halves
  dsimp only
  refine Bool.or_eq_false_iff.mpr ⟨old,?_⟩
  have fast := Bonus.fast_price s t eq num nx sing
  obtain ⟨lo,hi,bill⟩ := Bonus.slot_price s t eq num nx sing
  refine Bool.or_eq_false_iff.mpr ⟨px.trial_accept cap e f ordinary posted two gap rev fast,?_⟩
  apply Bool.eq_false_iff.mpr
  intro all
  have failed := Middle.between all lo hi
  exact Bool.noConfusion ((px.trial_accept cap e f ordinary posted two gap rev
    (mul_le_mul_of_nonneg_left bill (by decide : (0:ℤ) ≤ 8))).symm.trans failed)

end SquareFold.Units
