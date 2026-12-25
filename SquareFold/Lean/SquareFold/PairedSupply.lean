module

public import SquareFold.BlockPrice
public import SquareFold.BinDifference
public import SquareFold.SwingAccept
public import SquareFold.SwingWitness
public import SquareFold.EvenBill
public import SquareFold.SlotAccept
public import SquareFold.SlotBins
public import SquareFold.SlotWitness
public import SquareFold.SiteAccept
public import SquareFold.DualCutAccept
public import SquareFold.DualCutWitness
public import SquareFold.ReturnAccept
public import SquareFold.ShiftPrice
public import SquareFold.LinkAccept

/-! Supply the two actual one-sided populations to the finite test.
The price and run partitions are all taken from one reading. -/
@[expose] public section
namespace SquareFold.Middle

def SupplyIf (need : ℤ → ℤ → Prop) (reject : ChargeTest) (m N L W b a q I G : ℤ) : Prop :=
  let T := 2*W-1
  let J := j m N L T b a
  let H := firstCapX W (N-a) (L-b)
  let M := runCeiling m W (N-a) (L-b)
  W ≤ m → b < a → need q (L-b) → H ≤ M →
    ∃ l r : ℤ, 0 ≤ l ∧ 0 ≤ r ∧ I = q-max l r ∧ v L T b a ≤ 4*(q+l) ∧
      (∀ R, 2*G ≤ R → pairedFlags N L T b a q R r = false) ∧
      reject q (N-a) (L-b) (2*b-L) (4*q+2*m-J) H M l r (N-q-r) (L-q-l) = false

abbrev ChargeSupply := SupplyIf (fun q y => 7 ≤ q ∧ q+2 ≤ y)
abbrev PairedSupply := ChargeSupply pairedReject

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {s t : Finset (Idx w)} {m v W : ℤ}

def ChargeReady (reject : ChargeTest) (s t : Finset (Idx w)) (v W : ℤ) : Prop :=
  WithCurve reject ∨ (WithSolo W reject ∧ ∀ rev, BlockPrice rev s t v)

def MassReady (s t : Finset (Idx w)) (v : ℤ) : Prop :=
  MassPrice s t v ∧ ∀ rev, BlockPrice rev s t v

/-- Extra tests can reuse the same reading and the same physical partitions.
The budget here is any upper bound on K for the chosen reading. -/
def Extension (reject : ChargeTest) (s t : Finset (Idx w)) (v W : ℤ) : Prop :=
  ∀ (rev : Bool) (H M B : ℤ),
    let q := most s t
    let p := matrix (X rev s) (Y rev t)
    let l := p.A+p.n
    let r := p.B+p.m
    let x := (s.card:ℤ)-units s
    let y := (t.card:ℤ)-units t
    let k := 2*(units t:ℤ)-t.card
    let E := (s.card:ℤ)-q-r
    let F := (t.card:ℤ)-q-l
    Disjoint s t → Alignment.Sides s t → 0 < s.card → 0 < t.card → v < W →
    q = population s t rev → K s t v ≤ B → CompletePrices s t v →
    Swing.FreePrices s t v → ReturnPrices s t v →
    Parts (lengthsX rev s t) (retained W x y H q l) →
    Parts (lengthsY rev s t) (bisected W (units s) t.card x k (balanced W (units s) t.card x k M)) →
    E ≤ (isolated s t).card → F ≤ (isolated t s).card →
    (lengthsY rev s t).length ≤ (lengthsX rev s t).length+l+r →
    returns W q x y k B H M l r E F = false →
    reject q x y k B H M l r E F = false

def SupplyReady (need : ℤ → ℤ → Prop) (reject : ChargeTest) (s t : Finset (Idx w)) (v W : ℤ) : Prop :=
  ∀ q y, need q y → (7 ≤ q ∧ q+2 ≤ y ∧ ChargeReady reject s t v W) ∨
    (reject = massReject W ∧ q+2 ≤ y ∧ MassReady s t v) ∨
    ((Refines W reject ∨ ((WithSwing W reject ∨
      (reject = halves W ∧ SitePrices s t v) ∨ (reject = slots W ∧ Swing.SlotPrices s t v) ∨
      (reject = dualCuts W ∧ SitePrices s t v ∧ Swing.CapPrices s t v) ∨
      ((reject = returns W ∨ (reject = offsetCuts W ∧ ShiftPrices s t v) ∨
        (reject = linked W ∧ SixPrices s t v ∧ Swing.PairPrices s t v ∧
          Swing.SmallRanksPrices s t v ∧ Swing.TriplePrices s t v) ∨ Extension reject s t v W) ∧
        SitePrices s t v ∧ Swing.RanksPrices s t v ∧ Swing.FreePrices s t v ∧ ReturnPrices s t v)) ∧ Swing.Prices s t v)) ∧ MassReady s t v)

theorem CompletePrices.supply_if {need : ℤ → ℤ → Prop} {reject : ChargeTest}
    (ok : SupplyReady need reject s t v W)
    (h : CompletePrices s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card) (low : v < W)
    (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v) :
    SupplyIf need reject m s.card t.card W (units t) (units s)
      (most s t) (twiceCount s t) (highCost s t) := by
  unfold SupplyIf
  intro T J H M size lt needed order
  let q := most s t
  obtain ⟨rev,eq,refund⟩ := link_reading s t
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
  refine ⟨l,r,add_nonneg p.ha p.hn,add_nonneg p.hb p.hm,mid,?_,?_,?_⟩
  · have mono : Middle.v t.card T (units t) (units s) ≤ directedCost s t v := by
      unfold T directedCost Middle.v
      linarith only [mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
        (show 0 ≤ (units s:ℤ) by omega)]
    have := c (Int.ofNat_lt.mp lt)
    have := center_occupied s t
    have := total_most s t
    unfold q at right
    omega
  · have e : r = singleCount s t := by unfold singleCount; unfold q at left; omega
    rw [e]
    exact fun _ bound => flags_single sides d low a lt bound
  have x : Parts (lengthsX rev s t) H := (h.2 rev).left_cap low (size.trans mt)
  have y : Parts (lengthsY rev s t) M := bins_parts fun i e => by
    have := bestRun_cap ((h.2 rev).2 i e) low (size.trans ms)
    unfold M runCeiling
    omega
  have u : ((edges s t).card:ℤ) ≤ 2*q := total_most s t
  have k : K s t v ≤ 4*q+2*m-J := by
    have e := mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
      (show 0 ≤ (units s:ℤ)+units t by omega)
    unfold K J T j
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
  rcases ok q _ needed with ⟨big,dense,prev⟩|runner
  · have cv := Bonus.curve_price _ _ eq num nx singles big dense
    rcases prev with old|⟨test,price⟩
    · exact old x y order pos e f ob pb (charge big dense) ⟨p.f,cv⟩
    refine test x y order pos e f ob pb (charge big dense) ⟨p.f,cv⟩ ?_ (Bonus.solo_price _ _ eq nx big)
    rw [capEq,lenEq]
    exact (price rev).cap low y
  have ready : MassReady s t v := runner.elim (fun a => a.2.2) (fun a => a.2)
  obtain ⟨new,price⟩ := ready
  have bound := (new rev).1.cap low (size.trans mt) x
  dsimp only at bound
  rw [← eq] at bound
  have caps : Parts (lengthsY rev s t) (balanced W
      ((s.card:ℤ)-q-r+q+r-(s.card-units s)) ((t.card:ℤ)-q-l+q+l)
      (s.card-units s) (2*(units t:ℤ)-t.card) M) := by
    rw [capEq,lenEq]
    exact (new rev).2.cap (price rev) low y
  rcases runner with ⟨rfl,dense,_⟩|⟨refinement,_⟩
  · exact mass_accept bound y order pos e f ob pb caps (Arc.bin_difference d sides (by omega) eq)
      (fun big => charge big dense) (fun big => ⟨p.f,Bonus.curve_price _ _ eq num nx singles big dense⟩)
      (fun big => Bonus.solo_price _ _ eq nx big)
  have gap := Arc.bin_difference d sides (by omega) eq
  have prior := sparse_accept bound y order pos e f ob pb caps gap
    charge (fun big dense => ⟨p.f,Bonus.curve_price _ _ eq num nx singles big dense⟩)
    (fun big => Bonus.solo_price _ _ eq nx big)
  rcases refinement with old|⟨test,swing⟩
  · exact old _ _ eq num nx singles bound caps e f ob pb gap prior
  have bill := (even_bill rev s t d (h.1 rev false)).trans k
  have pair := fun two large =>
    le_trans (by omega : (s.card:ℤ)-q-r ≤ (isolated s t).card) (swing rev two W low large)
  have sy : (t.card:ℤ)-units t+(2*(units t:ℤ)-t.card) = units t := by omega
  have sx : (units s:ℤ)-(s.card-units s) = 2*(units s:ℤ)-s.card := by omega
  rcases test with old|⟨rfl,site⟩|⟨rfl,slot⟩|⟨rfl,site,window⟩|⟨kind,site,ranks,free,extra⟩
  · refine old _ _ eq num nx singles bound caps e f ?_ pair pb gap prior
    rw [capEq,sy,sx]
    exact bill
  · refine site_accept _ _ eq num nx singles bound caps e f ?_ pair pb gap prior ?_ ?_
    · rw [capEq,sy,sx]
      exact bill
    · rw [sy]
      have := Arc.reverse_gap rev d sides (by omega)
      omega
    rw [capEq,lenEq] at caps ⊢
    exact (site rev).cap low caps
  · refine slot_accept _ _ eq num nx singles bound caps e f ?_ pair pb gap prior ?_ ?_
    · rw [capEq,sy,sx]
      exact bill
    · rw [sy]
      have := Arc.reverse_gap rev d sides (by omega)
      omega
    intro small many
    obtain ⟨two,each⟩ := slot rev (by omega) many
    have free := Swing.free_total rev s t
    have loss := Swing.lost_bound rev s t
    dsimp only at loss
    rw [← eq] at loss
    constructor
    · intro len
      rw [small]
      have := two len
      change (s.card:ℤ)-q-r ≤ (s.card:ℤ)-units s-p.g+_
      change Swing.lost s t ≤ min (_-p.g) _ at loss
      omega
    exact bins_parts fun i j => (each i j).trans
      (slot_mono (by omega : (s.card:ℤ)-q-r ≤ (isolated s t).card) loss)
  · refine dual_cut_accept _ _ eq num nx singles bound caps e f ?_ pair pb gap prior ?_ ?_ ?_
    · rw [capEq,sy,sx]
      exact bill
    · rw [sy]
      have := Arc.reverse_gap rev d sides (by omega)
      omega
    · rw [capEq,lenEq] at caps ⊢
      exact (site rev).cap low caps
    intro small many
    have each := window rev (by omega) many
    have loss := Swing.lost_bound rev s t
    dsimp only at loss
    rw [← eq] at loss
    exact bins_parts fun i j => (each i j).trans
      (cap29_mono (by omega : (s.card:ℤ)-q-r ≤ (isolated s t).card) loss)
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
  rcases kind with rfl|⟨rfl,sh⟩|⟨rfl,six,pairs,smallRanks,triple⟩|extension
  case inr.inr.inr =>
    apply extension rev H M _ d sides (by omega) (by omega) low eq k h free extra bound base
      (by rw [l1] at e; exact e) (by rw [r1] at f; exact f) gap old
  · exact old
  · unfold offsetCuts
    dsimp only
    apply all
    rw [capEq,lenEq]
    unfold q at eq
    rw [eq]
    exact (sh rev).cap low base
  have lost : Swing.lost s t ≤ min ((s.card:ℤ)-units s-p.g) ((s.card:ℤ)-units s-(q-l+1)/2) := loss
  refine link_accept _ _ eq num nx singles bound ?_ e f ?_ gap ?_ old ?_ ?_ ?_ ?_ ?_ ?_
  · rw [capEq,lenEq]
    unfold q at eq
    rw [eq]
    exact (six rev).cap low base
  · rw [capEq,sy,sx]
    exact bill
  · rw [sy]
    have := Arc.reverse_gap rev d sides (by omega)
    omega
  · intro small many
    have each := smallRanks rev (by omega) many
    exact bins_parts fun i j => (each i j).trans
      (cap26_mono (by omega : (s.card:ℤ)-q-r ≤ (isolated s t).card) lost)
  · intro len size
    have := Swing.free_total rev s t
    have := free rev len W low size
    omega
  · intro small many len
    have := Swing.free_total rev s t
    have := Swing.mid_count rev t
    have := triple rev (by omega) (by omega) len
    omega
  · intro room
    exact (pairs rev W low room).imp (fun a => le_trans a (add_le_add_left lost _))
  · rw [capEq,sy,sx]
    have b := (rounded_bill rev s t d (h.1 rev true)).trans k
    rw [← eq] at b
    exact b
  have paid := return_min d (extra rev) (h.1 rev true)
  rw [← eq] at paid
  refine (add_le_add_left paid _).trans ?_
  have mono := mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
    (show 0 ≤ (units s:ℤ)+units t by omega)
  change 2*((edges s t).card:ℤ) + edgeSaving _ _ p.g _ ≤ 4*q at refund
  unfold K J T j
  linarith only [mono,refund]

theorem CompletePrices.supply_ready {reject : ChargeTest} (ok : ChargeReady reject s t v W)
    (h : CompletePrices s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card) (low : v < W)
    (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v) :
    ChargeSupply reject m s.card t.card W (units t) (units s)
      (most s t) (twiceCount s t) (highCost s t) :=
  h.supply_if (fun _ _ big => Or.inl ⟨big.1,big.2,ok⟩) d sides mp ms mt low c a

theorem CompletePrices.with_curve {reject : ChargeTest} (ok : WithCurve reject)
    (h : CompletePrices s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card) (low : v < W)
    (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v) :
    ChargeSupply reject m s.card t.card W (units t) (units s)
      (most s t) (twiceCount s t) (highCost s t) :=
  h.supply_ready (Or.inl ok) d sides mp ms mt low c a

theorem CompletePrices.charged {reject : ChargeTest} (ok : SoundCharge reject)
    (h : CompletePrices s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card) (low : v < W)
    (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v) :
    ChargeSupply reject m s.card t.card W (units t) (units s)
      (most s t) (twiceCount s t) (highCost s t) :=
  with_curve ok.curve h d sides mp ms mt low c a

theorem CompletePrices.paired (h : CompletePrices s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card) (low : v < W)
    (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v) :
    PairedSupply m s.card t.card W (units t) (units s)
      (most s t) (twiceCount s t) (highCost s t) :=
  charged paired_sound h d sides mp ms mt low c a

end SquareFold.Units
