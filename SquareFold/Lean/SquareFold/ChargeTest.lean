module

public import SquareFold.PairedBills
public import SquareFold.TrimRuns

/-! Separate the numerical run test from the construction. Earlier
tables remain available with their original reduction proofs. -/
@[expose] public section
namespace SquareFold.Middle
open Large

abbrev ChargeTest := ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool

def SoundCharge (reject : ChargeTest) : Prop :=
  ∀ {xs ys : List ℕ} {H M E F B q y l r G X k : ℤ},
    Parts xs H → Parts ys M → H ≤ M → 1 ≤ M →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B →
    G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B →
    splitCost q X y k l r ≤ 8*G → reject q X y k B H M l r E F = false

theorem paired_sound : SoundCharge pairedReject := by
  intro xs ys H M E F B q y l r G X k
  exact paired_accept

def chargeRow (reject : ChargeTest) (m N L T b a J q : ℤ) : Bool :=
  unequalRow m N L T b a J q ||
    (let W := (T+1)/2
     let M := runCeiling m W (N-a) (L-b)
     let H := firstCapX W (N-a) (L-b)
     let top := q-priorityI m M J q
     decide (7 ≤ q ∧ q+2 ≤ L-b ∧ H ≤ M) &&
       allBetween 0 top fun r =>
         pairedFlags N L T b a q (priorityR m M J q) r ||
         allBetween (max 0 ((v L T b a+3)/4-q)) top fun l =>
           reject q (N-a) (L-b) (2*b-L) (4*q+2*m-J) H M l r (N-q-r) (L-q-l))

def chargeTest (reject : ChargeTest) : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let U := surplusCap J
  decide (529 < 12*J ∨ 4*U < v L T b a) ||
    (decide ((T+1)/2 ≤ m ∧ b < a) &&
      allBetween (max 0 ((v L T b a+7)/8)) (U/2) (chargeRow reject m N L T b a J))

def trimReject (q x y k B H M l r E F : ℤ) : Bool :=
  let C := splitCost q x y k l r
  decide (12*B < C + 24*pairedZ E F H M ∨
    (M < min E F ∧ B ≤ 2*min E F+6*M+6 ∧
      8*B < C + 8*trimCharge E F M B))

theorem trim_sound : SoundCharge trimReject := by
  intro xs ys H M E F B q y l r G X k x t ord pos e f ordinary posted charge
  simp only [trimReject,decide_eq_false_iff_not]
  rintro (bad|⟨big,room,bad⟩)
  · have := pairedZ_le x t ord e f
    linarith only [this,bad,ordinary,posted,charge]
  have u : Parts xs M := ⟨x.pos,fun i h => (x.cap i h).trans ord⟩
  have := u.trimmed t pos e f big ordinary room
  omega

end SquareFold.Middle
