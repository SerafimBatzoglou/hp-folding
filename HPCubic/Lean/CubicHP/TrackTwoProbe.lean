module

public import CubicHP.TrackTurnReset

/-! Two interior retained times with an indirect exit, or three
interior times with either exit. In both cases the second one leaves
at least three steps to return to the next marker. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Run Circle Opt
noncomputable section

variable {w : Word} {i j : Bool} {a b q : ℕ}

theorem Edge.two_entry (e : Edge w i a b)
    (v : (if j then flip (atom w a b) else atom w a b) ∈ [3,5,13,15,17,18]) :
    a+3 ≤ b ∧
    (j = false → Retain.stamp w a < Retain.stamp w (a+1) ∧
      Retain.stamp w (a+1)+2 ≤ Retain.stamp w (a+2) ∧
      Retain.stamp w (a+2)+3 ≤ Retain.stamp w b ∧
      Retain.stamp w (a+2)%2 ≠ Retain.stamp w a%2) ∧
    (j = true → Retain.stamp w (b-1) < Retain.stamp w b ∧
      Retain.stamp w (b-2)+2 ≤ Retain.stamp w (b-1) ∧
      Retain.stamp w a+3 ≤ Retain.stamp w (b-2) ∧
      Retain.stamp w (b-2)%2 ≠ Retain.stamp w b%2) := by
  have test : ∀ (x y z : Bool) (m : Fin 3),
      let c := cross x.toNat (Run.encode m y).val
      (if z then flip c else c) ∈ [3,5,13,15,17,18] →
        0 < m.val ∧ (z = false → y = false ∨ m.val = 2) ∧
        (z = true → x = false ∨ m.val = 2) := by decide
  unfold atom at v
  by_cases k : b = a+1
  · rw [ite_eq_left k] at v
    cases j <;> simp only [Bool.false_eq_true,↓reduceIte] at v <;> split at v <;>
      exfalso <;> revert v <;> decide
  rw [ite_eq_right k] at v
  obtain ⟨l,y,x⟩ := test _ _ _ _ v
  simp only [Run.level] at l y x
  have n : a+3 ≤ b := by omega
  have t : b < 2*minority w := e.bound
  have d := e.indirect (by omega)
  have mono (r s : ℕ) (p : r ≤ s) (u : s < b) : Retain.stamp w r ≤ Retain.stamp w s := by
    rcases p.eq_or_lt with rfl|g
    · exact le_rfl
    exact (Retain.strict g (u.trans t)).le
  have f := e.first
  have g := e.last
  have p := e.gap (a+2) (by omega) (by omega)
  have r := e.gap (b-2) (by omega) (by omega)
  unfold site bit at f g p r
  have := e.opposite (by omega)
  refine ⟨n,?_,?_⟩
  · intro u
    have v : Retain.stamp w (a+2)+3 ≤ Retain.stamp w b := by
      rcases y u with m|m
      · have := d.2 m
        have := mono (a+2) (b-1) (by omega) (by omega)
        omega
      have := Retain.strict (show a+2 < b-1 by omega) (show b-1 < 2*minority w by omega)
      have := Retain.strict (show b-1 < b by omega) t
      omega
    have := Retain.strict (show a+1 < a+2 by omega) (show a+2 < 2*minority w by omega)
    exact ⟨Retain.strict (by omega) (by omega),by omega,by omega,by omega⟩
  intro u
  have v : Retain.stamp w a+3 ≤ Retain.stamp w (b-2) := by
    rcases x u with m|m
    · have := d.1 m
      have := mono (a+1) (b-2) (by omega) (by omega)
      omega
    have := Retain.strict (show a < a+1 by omega) (show a+1 < 2*minority w by omega)
    have := Retain.strict (show a+1 < b-2 by omega) (show b-2 < 2*minority w by omega)
    omega
  have := Retain.strict (show b-2 < b-1 by omega) (show b-1 < 2*minority w by omega)
  exact ⟨Retain.strict (by omega) t,by omega,by omega,by omega⟩

namespace Edit

theorem two_probe (l : q < minority w-1) (v : entry (row w i j) q ∈ [3,5,13,15,17,18]) :
    let a := start w i j q
    let b := start w i j (q+1)
    let t := probe w i j q 1
    let c := probe w i j q 2
    a < t ∧ t+2 ≤ c ∧ c+3 ≤ b ∧ c%2 ≠ a%2 ∧ w[orient w j c]? = some Letter.H := by
  rw [row_entry,ite_eq_left l] at v
  cases j
  · have z := row_edge l i
    obtain ⟨n,f,_⟩ := z.two_entry (j := false) v
    obtain ⟨p,r,s,t⟩ := f rfl
    have b : index w i (q+1) < 2 * minority w := z.bound
    exact ⟨p,r,s,t,Retain.isH (show index w i q+2 < 2*minority w by omega)⟩
  let k := minority w-1-1-q
  have y : k < minority w-1 := by unfold k; omega
  have z := row_edge y i
  obtain ⟨_,_,f⟩ := z.two_entry (j := true) v
  obtain ⟨p,r,s,t⟩ := f rfl
  have b : index w i (k+1) < 2*minority w := z.bound
  have u : source w true q = k+1 := by simp [source,k]; omega
  have g : source w true (q+1) = k := by simp [source,k]; omega
  have a := (Retain.spec b).1
  have x : index w i (k+1)-2 < 2*minority w := by omega
  have := period_long w
  simp only [start,center,probe,u,g,orient,ite_true]
  rw [Nat.sub_sub_self (show Retain.stamp w (index w i (k+1)-2) ≤ period w by omega)]
  exact ⟨by omega,by omega,by omega,by omega,Retain.isH x⟩

end Edit
end
end CubicHP.Ratio.Frontier.Interval
