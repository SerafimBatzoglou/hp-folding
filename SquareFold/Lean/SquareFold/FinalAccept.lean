module

public import SquareFold.FinalPair
public import SquareFold.MixedAccept

/-! Apply the interior comparison with the actual marked-pair
count. Both possible conclusions of the joint test use the same
two lists and the same cost. -/
@[expose] public section
namespace SquareFold.Units
open Middle Large

theorem final_accept (s t : Finset ℤ) (dis : Disjoint (heads s) (reflect (-1) (heads t))) {xs ys : List ℕ} {W q x y k B H M E F : ℤ} :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    let a := E+q+r-x
    let b := y+k
    let d := min (x-p.g) (x-(q-l+1)/2)
    let h := retained W x y H q l
    let c := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    q = (marks s t).card → y = (pairs t).card → x = (pairs s).card →
    k = 2*(count t:ℤ)-t.card →
    Parts xs h → Parts ys c →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + max 0 (a+b-(a-x)*k) ≤ B →
    (ys.length:ℤ) ≤ xs.length+l+r →
    (xs.length:ℤ) ≤ ys.length+b-(F+1)/2 →
    mixCut W q x y k B H M l r E F = false →
    (W ≤ 22 → E+q+r = 30 → F+q+l = 30 →
      let T := finalX a y + d
      (PairLimit xs T ∧ ∀ j ∈ xs, (j:ℤ) ≤ if y = 12 ∧ 24 ≤ a then 7+d else T) ∧
      PairLimit ys (finalY a y) ∧
      (∀ j ∈ ys, (j:ℤ) ≤ finalSolo a y) ∧
      (y = 14 → a = 26 → PairLimit xs (7+d) ∨ ∀ j ∈ ys, j ≤ 8)) →
    2*((q-x)*r-q)+a+b-(a-x)*k + 2*(runPairs xs ys:ℤ) - 2*xs.length*(ys.length:ℤ) ≤ B →
    p.credit + Bonus.supplement s t + 2*(runPairs xs ys:ℤ) -
      min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) + (Bonus.saved s t).card ≤ B →
    finalCut W q x y k B H M l r E F = false := by
  intro p l r a b d h c eq num nx sing px py e f ordinary gap rev old tables rounded improved
  unfold finalCut
  refine Bool.or_eq_false_iff.mpr ⟨old,?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨small,scan⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨target,ss,tt⟩ := of_decide_eq_true small
  obtain ⟨⟨limit,xcap⟩,cols,ycap,alt⟩ := tables target ss tt
  obtain ⟨lo,hi,bill⟩ := Bonus.arc_price s t dis eq num nx sing
  let G := p.credit + Bonus.supplement s t + (Bonus.saved s t).card
  have posted : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) (q-p.g)*(ys.length:ℤ) ≤ B := by
    unfold G
    omega

  have fst : fastPrice q x y k l r ≤ 8*G := by
    have fast : fastPrice q x y k l r ≤ 8*(p.credit + Bonus.supplement s t) :=
      Bonus.fast_price s t eq num nx sing
    unfold G
    omega
  have charge : max (fastPrice q x y k l r) (8*arcTrial q x y k l r p.g) ≤ 8*G :=
    max_le fst (mul_le_mul_of_nonneg_left bill (by decide))
  have left : Parts xs (min h (if y = 12 ∧ 24 ≤ a then 7+d else finalX a y+d)) :=
    ⟨px.pos,fun j m => le_min (px.cap _ m) (xcap j m)⟩
  have right : Parts ys (min (finalSolo a y) c) :=
    ⟨py.pos,fun j m => le_min (ycap j m) (py.cap _ m)⟩
  have safe {t z : ℤ} (lim : PairLimit xs t) (col : Parts ys z) :=
    left.final_pair_accept col e f ordinary posted rounded lim gap rev cols charge
  rcases Bool.or_eq_true_iff.mp (Middle.between scan lo hi) with fail|extra
  · exact Bool.noConfusion ((safe limit right).symm.trans fail)
  obtain ⟨guard,last⟩ := Bool.and_eq_true_iff.mp extra
  obtain ⟨guard,first⟩ := Bool.and_eq_true_iff.mp guard
  obtain ⟨ey,ea⟩ := of_decide_eq_true guard
  rcases alt ey ea with stronger|bound
  · exact Bool.noConfusion ((safe stronger right).symm.trans first)
  have best : Parts ys (min (min (finalSolo a y) c) 8) :=
    ⟨py.pos,fun j m => le_min (right.cap _ m) (by have := bound j m; omega)⟩
  exact Bool.noConfusion ((safe limit best).symm.trans last)

end SquareFold.Units
