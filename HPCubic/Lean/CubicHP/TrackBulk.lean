module

public import CubicHP.TrackPadTime

/-! Intervals 3 and 13 have at least two intermediate retained H's.
Both outer switches are indirect. This gives a right detour using
the first intermediate H in either direction. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Run Circle
noncomputable section

variable {w : Word} {i : Bool} {a b : ℕ}

theorem Edge.opposite (e : Edge w i a b) (u : a+1 < b) :
    Retain.stamp w (a+1) % 2 ≠ Retain.stamp w a % 2 ∧
    Retain.stamp w (b-1) % 2 ≠ Retain.stamp w b % 2 := by
  have l := e.gap (a+1) (by omega) u
  have r := e.gap (b-1) (by omega) (by omega)
  have f := e.first
  have z := e.last
  unfold site bit at f z l r
  rw [f,z]
  exact ⟨l,r⟩

theorem Edge.indirect (e : Edge w i a b) (u : a+1 < b) :
    (direct w a = false → Retain.stamp w a+3 ≤ Retain.stamp w (a+1)) ∧
    (direct w (b-1) = false → Retain.stamp w (b-1)+3 ≤ Retain.stamp w b) := by
  have z : b < 2 * minority w := e.bound
  have := e.opposite u
  have := Retain.strict (show a < a+1 by omega) (u.trans z)
  have := Retain.strict (show b-1 < b by omega) z
  simp only [direct,decide_eq_false_iff_not,show b-1+1=b by omega]
  constructor <;> omega

theorem Edge.distant (e : Edge w i a b) (u : a+3 ≤ b) :
    Retain.stamp w (a+1)+2 ≤ Retain.stamp w (b-1) := by
  have z : b < 2 * minority w := e.bound
  have := e.opposite (by omega)
  have := Retain.strict (show a+1 < b-1 by omega) (show b-1 < 2 * minority w by omega)
  have f := e.first
  have r := e.last
  unfold site bit at f r
  omega

theorem Edge.bulk (e : Edge w i a b)
    (v : atom w a b ∈ [3,13] ∨ flip (atom w a b) ∈ [3,13]) :
    a+3 ≤ b ∧ Retain.stamp w a+3 ≤ Retain.stamp w (a+1) ∧
    Retain.stamp w (a+1)+2 ≤ Retain.stamp w (b-1) ∧
    Retain.stamp w (b-1)+3 ≤ Retain.stamp w b := by
  have test : ∀ (x y : Bool) (m : Fin 3),
      let c := cross x.toNat (Run.encode m y).val
      (c ∈ [3,13] ∨ flip c ∈ [3,13]) → x = false ∧ y = false ∧ 0 < m.val := by decide
  unfold atom at v
  split at v
  · split at v <;> exfalso <;> revert v <;> decide
  obtain ⟨l,r,z⟩ := test _ _ _ v
  simp only [Run.level] at z
  have t : a+3 ≤ b := by omega
  have p := e.indirect (by omega)
  exact ⟨t,p.1 l,e.distant t,p.2 r⟩

end
end CubicHP.Ratio.Frontier.Interval
