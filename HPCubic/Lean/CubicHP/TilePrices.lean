module

public import CubicHP.Bands

/-! The four physical price tables. A separate return column at 15 is
essential because that edit can only delete a marker. -/
@[expose] public section
namespace CubicHP.Ratio.Bands

inductive Kind
  | zero | notch | plain15 | return15 | u35 | u45 | u50 | u65
  | u70 | u80 | u85 | u100 | u120 | u150
  deriving DecidableEq, Repr

structure Column where
  u : ℕ
  smallLow : ℕ
  smallHigh : ℕ
  largeLow : ℕ
  largeHigh : ℕ

def table : Kind → Column
  | .zero     => ⟨0,     0,   0,   0,   0⟩
  | .notch    => ⟨9,     9,  12,   6,  15⟩
  | .plain15  => ⟨15,   11,  11,  10,  10⟩
  | .return15 => ⟨15,   11,  12,  10,  13⟩
  | .u35      => ⟨35,   24,  24,  24,  24⟩
  | .u45      => ⟨45,   33,  36,  30,  39⟩
  | .u50      => ⟨50,   35,  36,  34,  37⟩
  | .u65      => ⟨65,   46,  48,  44,  50⟩
  | .u70      => ⟨70,   48,  48,  48,  48⟩
  | .u80      => ⟨80,   57,  60,  54,  63⟩
  | .u85      => ⟨85,   59,  60,  58,  61⟩
  | .u100     => ⟨100,  70,  72,  68,  74⟩
  | .u120     => ⟨120,  83,  84,  82,  85⟩
  | .u150     => ⟨150, 105, 108, 102, 111⟩

def weightOf (t : Kind) : Bool → Bool → ℕ
  | false, false => (table t).smallLow
  | false, true  => (table t).smallHigh
  | true,  false => (table t).largeLow
  | true,  true  => (table t).largeHigh

/-- Twice the gain and the signed deletion count. These are the physical
constraints in ROW_BANDS Section 2, with no upper bound on the gain. -/
def Ordinary (u : ℕ) (g d : ℤ) : Prop :=
  -3 ≤ d ∧ d ≤ 3 ∧ -g ≤ d ∧ d ≤ g ∧
    2*(u:ℤ) ≤ 35*g - 5*d ∧ 2*(u:ℤ) ≤ 35*g + 5*d ∧ (g-d)%2 = 0

def Allowed (t : Kind) (g d : ℤ) : Prop :=
  match t with
  | .notch => g = 1 ∧ d = 3
  | .u45 => g = 3 ∧ d = 3
  | .u65 => g = 4 ∧ d = 2
  | .u80 => g = 5 ∧ d = 3
  | .u100 => g = 6 ∧ d = 2
  | .u150 => g = 9 ∧ d = 3
  | .return15 | .u50 | .u85 | .u120 => Ordinary (table t).u g d ∧ 0 ≤ d
  | _ => Ordinary (table t).u g d

theorem endpoints (t : Kind) (g d : ℤ) (h : Allowed t g d) :
    921*d ≤ 5000*g ∧
    ((table t).smallLow:ℤ) ≤ 12*g ∧ ((table t).smallLow:ℤ) ≤ 12*g-d ∧
    ((table t).smallHigh:ℤ) ≤ 12*g ∧ ((table t).smallHigh:ℤ) ≤ 12*g+d ∧
    ((table t).largeLow:ℤ) ≤ 12*g-d ∧ ((table t).largeLow:ℤ) ≤ 12*g-2*d ∧
    ((table t).largeHigh:ℤ) ≤ 12*g+d ∧ ((table t).largeHigh:ℤ) ≤ 12*g+2*d ∧
    2237*((table t).largeLow:ℤ) ≤ 30000*g - 5526*d ∧
    4079*((table t).largeHigh:ℤ) ≤ 50000*g + 9210*d := by
  cases t <;> simp only [Allowed,Ordinary,table] at *
  all_goals first | omega | (by_cases e : g ≤ 2 <;> omega)

structure Tile where
  kind : Kind
  twice : ℤ
  delta : ℤ
  legal : Allowed kind twice delta

def Tile.offer (t : Tile) (large high : Bool) : Offer :=
  ⟨t.twice / (2:ℚ), t.delta, weightOf t.kind large high⟩

theorem Tile.floor (t : Tile) (l h : Bool) :
    τ * (t.offer l h).change ≤ (t.offer l h).gain := by
  have a : (921:ℚ) * t.delta ≤ 5000 * (t.twice:ℚ) := by
    exact_mod_cast (endpoints _ _ _ t.legal).1
  simp only [τ,offer]
  linarith only [a]

theorem affine {a b l w r : ℚ} (lo : l ≤ w) (hi : w ≤ r)
    (left : a ≤ l*b) (right : a ≤ r*b) : a ≤ w*b := by
  rcases le_total 0 b with hb | hb
  · exact left.trans (mul_le_mul_of_nonneg_right lo hb)
  exact right.trans (mul_le_mul_of_nonpos_right hi hb)

theorem Tile.small (t : Tile) {w : ℚ} (lo : 0 ≤ w) (hi : w ≤ z) :
    Covers w (1/24) (t.offer false true) ∧ Covers (-w) (1/24) (t.offer false false) := by
  obtain ⟨_,l0,lz,h0,hz,_⟩ := endpoints _ _ _ t.legal
  have L0 : ((table t.kind).smallLow:ℚ) ≤ 12*t.twice := by exact_mod_cast l0
  have Lz : ((table t.kind).smallLow:ℚ) ≤ 12*t.twice-t.delta := by exact_mod_cast lz
  have H0 : ((table t.kind).smallHigh:ℚ) ≤ 12*t.twice := by exact_mod_cast h0
  have Hz : ((table t.kind).smallHigh:ℚ) ≤ 12*t.twice+t.delta := by exact_mod_cast hz
  simp only [Covers,offer,weightOf]
  unfold z at hi
  constructor
  · rw [← sub_le_iff_le_add']
    apply affine lo hi <;> linarith only [H0,Hz]
  · rw [← sub_le_iff_le_add',neg_mul,← mul_neg]
    apply affine lo hi <;> linarith only [L0,Lz]

theorem Tile.middle (t : Tile) {w : ℚ} (lo : z ≤ w) (hi : w ≤ x) :
    Covers w (1/24) (t.offer true true) ∧ Covers (-w) (1/24) (t.offer true false) := by
  obtain ⟨_,_,_,_,_,lz,lx,hz,hx,_⟩ := endpoints _ _ _ t.legal
  have Lz : ((table t.kind).largeLow:ℚ) ≤ 12*t.twice-t.delta := by exact_mod_cast lz
  have Lx : ((table t.kind).largeLow:ℚ) ≤ 12*t.twice-2*t.delta := by exact_mod_cast lx
  have Hz : ((table t.kind).largeHigh:ℚ) ≤ 12*t.twice+t.delta := by exact_mod_cast hz
  have Hx : ((table t.kind).largeHigh:ℚ) ≤ 12*t.twice+2*t.delta := by exact_mod_cast hx
  simp only [Covers,offer,weightOf]
  unfold z at lo
  unfold x at hi
  constructor
  · rw [← sub_le_iff_le_add']
    apply affine lo hi <;> linarith only [Hz,Hx]
  · rw [← sub_le_iff_le_add',neg_mul,← mul_neg]
    apply affine lo hi <;> linarith only [Lz,Lx]

theorem Tile.last (t : Tile) {w : ℚ} (lo : x ≤ w) (hi : w ≤ τ) :
    Covers w (bH w/2) (t.offer true true) ∧ Covers (-w) (bL w/2) (t.offer true false) := by
  obtain ⟨_,_,_,_,_,_,lx,_,hx,lt,ht⟩ := endpoints _ _ _ t.legal
  have Lx : ((table t.kind).largeLow:ℚ) ≤ 12*t.twice-2*t.delta := by exact_mod_cast lx
  have Hx : ((table t.kind).largeHigh:ℚ) ≤ 12*t.twice+2*t.delta := by exact_mod_cast hx
  have Lt : 2237*((table t.kind).largeLow:ℚ) ≤ 30000*t.twice-5526*t.delta := by exact_mod_cast lt
  have Ht : 4079*((table t.kind).largeHigh:ℚ) ≤ 50000*t.twice+9210*t.delta := by exact_mod_cast ht
  simp only [Covers,offer,weightOf,bH,bL]
  unfold x at lo
  unfold τ at hi
  constructor
  · have h : ((table t.kind).largeHigh:ℚ)/20-t.twice/2 ≤
        w * (t.delta+((table t.kind).largeHigh:ℚ)/10) := by
      apply affine lo hi <;> linarith only [Hx,Ht]
    linarith only [h]
  · have h : ((table t.kind).largeLow:ℚ)/12-t.twice/2 ≤
        w * (((table t.kind).largeLow:ℚ)/2-t.delta) := by
      apply affine lo hi <;> linarith only [Lx,Lt]
    linarith only [h]

end CubicHP.Ratio.Bands
