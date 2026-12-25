module

public import SquareFold.PairEdges
public import SquareFold.CutBridge

/-! Translate local price tables to the half-contact sums. In the
ordinary case the two potential cap charges concern the outer and
inner endpoints. In an overlap the base contribution vanishes. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

def tip (s : Finset ℤ) (x : ℤ) := if x ∈ pairs s then x+2 else x

def capCost (s t : Finset ℤ) (x y : ℤ) : ℕ :=
  (if x+y = 0 then 1 else 0) + (if tip s x + tip t y = -2 then 1 else 0)

abbrev overlap (s t : Finset ℤ) (x y : ℤ) :=
  (x+y = -2 ∧ (x ∈ pairs s ∨ y ∈ pairs t)) ∨ (x+y = -4 ∧ x ∈ pairs s ∧ y ∈ pairs t)

def basic (s t : Finset ℤ) (x y : ℤ) : ℤ :=
  if overlap s t x y then 0 else (2 + mass s x * mass t y : ℕ) - 2*(capCost s t x y : ℤ)

variable {s t : Finset ℤ} {x y : ℤ}

theorem caps_paid (hx : x ∈ heads s) (hy : y ∈ heads t) :
    capCost s t x y ≤ (between s t x y).card := by
  have r (s : Finset ℤ) (x : ℤ) : tip s x = x ∨ x ∈ pairs s ∧ tip s x = x+2 := by
    unfold tip
    split <;> simp_all only [true_or,true_and,or_true]
  have le (s : Finset ℤ) (x : ℤ) : x ≤ tip s x := by have := r s x; omega
  unfold capCost
  split
  · have := le s x
    have := le t y
    rw [ite_eq_right (show tip s x + tip t y ≠ -2 by omega),add_zero]
    exact Finset.card_pos.mpr ⟨(x,y),(pair_members hx hy).mpr
      ⟨Or.inl rfl,Or.inl rfl,Or.inl ‹_›⟩⟩
  rw [zero_add]
  split
  · exact Finset.card_pos.mpr ⟨(tip s x,tip t y),(pair_members hx hy).mpr
      ⟨r s x,r t y,Or.inr ‹_›⟩⟩
  omega

theorem basic_bound (hx : x ∈ heads s) (hy : y ∈ heads t) :
    ((2 + mass s x * mass t y : ℕ) : ℤ) - 2*(between s t x y).card ≤ basic s t x y := by
  unfold basic
  split
  · rename_i h
    rcases h with ⟨e,p⟩|⟨e,p,q⟩
    · rw [close_cost hx hy e p]
      omega
    rw [deep_cost hx hy e p q]
    omega
  have := caps_paid hx hy
  omega

variable {w : Word} (rev : Bool) (a b : Finset (Idx w))

def tableBase (marked : Bool) (p : ℤ × ℤ) :=
  let u := X rev a
  let v := Y rev b
  basic u v p.1 (-1-p.2) + if marked then Bonus.posted u v p.1 (-1-p.2) else 0

def extras (marked : Bool) : ℤ × ℤ → ℤ :=
  if marked then Bonus.award (X rev a) (Y rev b) else fun _ => 0

theorem table_price (marked : Bool) (p : ℤ × ℤ) (hp : p ∈ grid rev a b) :
    net rev a b (extras rev a b marked) p ≤ tableBase rev a b marked p := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨x,y⟩ := p
  change y ∈ reflect (-1) (heads (Y rev b)) at hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  have h := basic_bound hx hz
  simp only [net,price,massA,massB,touches_eq,tableBase,show -1-(-1-z)=z by omega]
  apply add_le_add h
  cases marked with
  | false => exact le_rfl
  | true =>
    simp only [extras,↓reduceIte,Bonus.award_eq]
    exact Bonus.posted_bound hx hz

def runPrice (v : ℤ) (marked : Bool) : Prop :=
  ∀ c ∈ Cuts.cuts (armA rev a) (armB rev b),
    Cuts.bill (armA rev a) (armB rev b) (tableBase rev a b marked)
      (insertion rev a b (if marked then -1 else 2)) c ≤ 2*v+1

theorem cut_le {v : ℤ} (marked : Bool) (h : runPrice rev a b v marked) :
    perCut rev a b v (if marked then -1 else 2) (extras rev a b marked) := by
  intro c hc
  apply le_trans _ (h c hc)
  unfold Cuts.bill
  exact add_le_add (Finset.sum_le_sum
    (fun p hp => table_price rev a b marked p (Finset.mem_filter.mp hp).1)) le_rfl

end SquareFold.Units
