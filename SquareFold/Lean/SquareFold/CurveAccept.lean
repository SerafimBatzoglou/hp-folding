module

public import SquareFold.CurvePrice

/-! Verify the bin estimates and mark-count interval in the refined test. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def WithCurve (reject : ChargeTest) : Prop :=
  ∀ {xs ys : List ℕ} {H M E F B q y l r G X k : ℤ},
    Parts xs H → Parts ys M → H ≤ M → 1 ≤ M →
    E ≤ (xs.sum:ℤ) → F ≤ (ys.sum:ℤ) →
    2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B →
    G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B →
    splitCost q X y k l r ≤ 8*G →
    (∃ f, 0 ≤ f ∧ 2*f ≤ q ∧ (2 ≤ r → curveCost q X y k l r f ≤ 8*G)) →
    reject q X y k B H M l r E F = false

theorem SoundCharge.curve {reject : ChargeTest} (h : SoundCharge reject) :
    WithCurve reject := by
  intro xs ys H M E F B q y l r G X k x t ord pos e f ordinary posted charge _
  exact h x t ord pos e f ordinary posted charge

theorem curve_budget {xs ys : List ℕ} {H M E F B C G : ℤ}
    (x : Parts xs H) (t : Parts ys M) (ord : H ≤ M) (pos : 1 ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (charge : C ≤ 8*G) : curveFail B H M E F C = false := by
  have u : Parts xs M := ⟨x.pos,fun i h => (x.cap i h).trans ord⟩
  simp only [curveFail,decide_eq_false_iff_not]
  rintro (bad|⟨big,many,bad⟩|⟨big,room,bad⟩)
  · have := pairedZ_le x t ord e f
    linarith only [this,bad,ordinary,posted,charge]
  · have p : 2 ≤ xs.length := by
      by_cases hp : 0 ≤ H
      · exact x.many (by omega) hp
      have : xs = [] := by
        by_contra ne
        obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ ne
        have := x.cap i m
        omega
      subst xs
      simp at e
      have := t.rest
      have := t.many (by omega) (by omega)
      simp [runPairs] at posted
      omega
    have q := t.many (many.trans_le f) (by omega)
    have a := Nat.mul_le_mul_left xs.length q
    have b := Nat.mul_le_mul_right ys.length p
    have z := u.lower t
    have := u.rest
    have := t.rest
    rw [← Nat.cast_mul] at posted
    omega
  have := u.trimmed t pos e f big ordinary room
  omega

theorem curve_sound : WithCurve curveReject := by
  intro xs ys H M E F B q y l r G X k x t ord pos e f ordinary posted charge counts
  obtain ⟨n,lo,hi,c⟩ := counts
  have g := curve_budget x t ord pos e f ordinary posted charge
  simp only [curveReject,g,Bool.false_or,Bool.and_eq_false_iff]
  by_cases many : 2 ≤ r
  · right
    apply Bool.eq_false_iff.mpr
    intro h
    have := between h lo (by omega)
    exact Bool.noConfusion ((curve_budget x t ord pos e f ordinary posted (c many)).symm.trans this)
  left
  exact decide_eq_false many

end SquareFold.Middle
