module

public import SquareFold.DirectScan

/-! Recover the two populations without any hypothesis about the
relative sizes of the unit sets. Neither incidence nor flags are used. -/
@[expose] public section
namespace SquareFold.Middle.Direct

def Supply (m N L W b a q I : ℤ) : Prop :=
  let J := j m N L (2*W-1) b a
  let H := firstCapX W (N-a) (L-b)
  let M := runCeiling m W (N-a) (L-b)
  W ≤ m → H ≤ M →
    ∃ l r : ℤ, 0 ≤ l ∧ 0 ≤ r ∧ I = q-max l r ∧
      returns W q (N-a) (L-b) (2*b-L) (4*q+2*m-J) H M l r (N-q-r) (L-q-l) = false

end SquareFold.Middle.Direct

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {s t : Finset (Idx w)} {m v W : ℤ}

theorem CompletePrices.direct_supply
    (site : SitePrices s t v)
    (ranks : Swing.RanksPrices s t v) (free : Swing.FreePrices s t v) (extra : ReturnPrices s t v)
    (swing : Swing.Prices s t v) (ready : MassReady s t v)
    (h : CompletePrices s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card) (low : v < W) :
    Middle.Direct.Supply m s.card t.card W (units t) (units s) (most s t) (twiceCount s t) := by
  unfold Middle.Direct.Supply
  intro J H M size order
  let q := most s t
  obtain ⟨rev,eq,_⟩ := link_reading s t
  change q = population s t rev at eq
  let p := matrix (X rev s) (Y rev t)
  let l := p.A+p.n
  let r := p.B+p.m
  have mid : twiceCount s t = q-max l r := by rw [eq]; exact twice_eq _ _ _
  have left : r+(edges s t).card+(isolated s t).card = q+s.card := by
    rw [eq]
    exact (degree_one rev s t).1
  have right : l+(edges s t).card+(isolated t s).card = q+t.card := by
    rw [eq]
    exact (degree_one rev s t).2
  refine ⟨l,r,add_nonneg p.ha p.hn,add_nonneg p.hb p.hm,mid,?_⟩
  have x : Parts (lengthsX rev s t) H := (h.2 rev).left_cap low (size.trans mt)
  have y : Parts (lengthsY rev s t) M := bins_parts fun i e => by
    have := bestRun_cap ((h.2 rev).2 i e) low (size.trans ms)
    unfold M runCeiling
    omega
  have u : ((edges s t).card:ℤ) ≤ 2*q := total_most s t
  have k : K s t v ≤ 4*q+2*m-J := by
    have e := mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
      (show 0 ≤ (units s:ℤ)+units t by omega)
    unfold K J j
    linarith only [e,u]
  have l1 := totalX rev s t (by omega)
  have r1 := totalY rev s t (by omega)
  have num : (t.card:ℤ)-units t = (pairs (Y rev t)).card := by
    have := pair_count (Y rev t)
    rw [Y_count,Y_card] at this
    omega
  have nx : (s.card:ℤ)-units s = (pairs (X rev s)).card := by
    have := pair_count (X rev s)
    rw [X_count,X_card] at this
    omega
  have singles : 2*(units t:ℤ)-t.card = 2*(count (Y rev t):ℤ)-(Y rev t).card := by
    rw [Y_count,Y_card]
  have charge (big : 7 ≤ q) (dense : q+2 ≤ (t.card:ℤ)-units t) : splitCost q (s.card-units s) (t.card-units t) (2*(units t:ℤ)-t.card) l r ≤
      8*plusCost s t rev := Bonus.split_price _ _ eq num nx singles big dense
  have e : (s.card:ℤ)-q-r ≤ (lengthsX rev s t).sum := by omega
  have f : (t.card:ℤ)-q-l ≤ (lengthsY rev s t).sum := by omega
  have pos : 1 ≤ M := by unfold M runCeiling; omega
  have ob := (ordinary_bill d (h.1 rev false)).trans k
  have pb := (posted_bill d (h.1 rev true)).trans k
  have capEq : (s.card:ℤ)-q-r+q+r-(s.card-units s) = units s := by omega
  have lenEq : (t.card:ℤ)-q-l+q+l = t.card := by omega
  obtain ⟨new,price⟩ := ready
  have bound := (new rev).1.cap low (size.trans mt) x
  dsimp only at bound
  rw [← eq] at bound
  have caps : Parts (lengthsY rev s t) (balanced W
      ((s.card:ℤ)-q-r+q+r-(s.card-units s)) ((t.card:ℤ)-q-l+q+l)
      (s.card-units s) (2*(units t:ℤ)-t.card) M) := by
    rw [capEq,lenEq]
    exact (new rev).2.cap (price rev) low y
  have gap := Arc.bin_difference d sides (by omega) eq
  have prior := sparse_accept bound y order pos e f ob pb caps gap
    charge (fun big dense => ⟨p.f,Bonus.curve_price _ _ eq num nx singles big dense⟩)
    (fun big => Bonus.solo_price _ _ eq nx big)
  have bill := (even_bill rev s t d (h.1 rev false)).trans k
  have pair := fun two large =>
    le_trans (by omega : (s.card:ℤ)-q-r ≤ (isolated s t).card) (swing rev two W low large)
  have sy : (t.card:ℤ)-units t+(2*(units t:ℤ)-t.card) = units t := by omega
  have sx : (units s:ℤ)-(s.card-units s) = 2*(units s:ℤ)-s.card := by omega
  have loss := Swing.lost_bound rev s t
  dsimp only at loss
  rw [← eq] at loss
  have all (z : ℤ) (cap : Parts (lengthsY rev s t) z) :
      returnedTest W z q (s.card-units s) (t.card-units t) (2*(units t:ℤ)-t.card)
        (4*q+2*m-J) H M l r (s.card-q-r) (t.card-q-l) = false := by
    refine returns_accept _ _ eq num nx singles bound caps e f ?_ pair pb gap prior ?_ cap ?_ ?_ ?_
    · rw [capEq,sy,sx]
      exact bill
    · rw [sy]
      have := Arc.reverse_gap rev d sides (by omega)
      omega
    · intro small many
      have each := ranks rev (by omega) many
      exact bins_parts fun i j => (each i j).trans
        (cap34_mono (by omega : (s.card:ℤ)-q-r ≤ (isolated s t).card) loss)
    · intro len size
      have := Swing.free_total rev s t
      have := free rev len W low size
      change Swing.lost s t ≤ min (_-p.g) (_-(q-l+1)/2) at loss
      change (s.card:ℤ)-q-r ≤ min (_-p.g) (_-(q-l+1)/2)+_
      omega
    have paid := (return_min d (extra rev) (h.1 rev true)).trans k
    rw [← eq] at paid
    exact paid
  rw [capEq,lenEq] at caps
  have base := (site rev).cap low caps
  have old : returns W q (s.card-units s) (t.card-units t) (2*(units t:ℤ)-t.card)
      (4*q+2*m-J) H M l r (s.card-q-r) (t.card-q-l) = false := by
    apply all (bisected W ((s.card:ℤ)-q-r+q+r-(s.card-units s)) ((t.card:ℤ)-q-l+q+l)
      (s.card-units s) (2*(units t:ℤ)-t.card)
      (balanced W ((s.card:ℤ)-q-r+q+r-(s.card-units s)) ((t.card:ℤ)-q-l+q+l)
        (s.card-units s) (2*(units t:ℤ)-t.card) M))
    rw [capEq,lenEq]
    exact base
  exact old

end SquareFold.Units
