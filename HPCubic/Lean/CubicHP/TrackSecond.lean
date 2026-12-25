module

public import CubicHP.TrackLeft

/-! The second intermediate retained H of a bulk crossing is
at odd distance at least five from the start and three from the end. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Run Circle Opt
noncomputable section

variable {w : Word} {i j : Bool} {a b q : ℕ}

theorem Edge.second (e : Edge w i a b)
    (v : atom w a b ∈ [3,13] ∨ flip (atom w a b) ∈ [3,13]) :
    a+3 ≤ b ∧
    (Retain.stamp w a+5 ≤ Retain.stamp w (a+2) ∧
      Retain.stamp w (a+2)+3 ≤ Retain.stamp w b ∧
      Retain.stamp w (a+2)%2 ≠ Retain.stamp w b%2) ∧
    (Retain.stamp w a+3 ≤ Retain.stamp w (b-2) ∧
      Retain.stamp w (b-2)+5 ≤ Retain.stamp w b ∧
      Retain.stamp w (b-2)%2 ≠ Retain.stamp w a%2) := by
  obtain ⟨l,f,_,z⟩ := e.bulk v
  have m : b < 2*minority w := e.bound
  have p := e.gap (a+2) (by omega) (by omega)
  have r := e.gap (b-2) (by omega) (by omega)
  have u := e.first
  have y := e.last
  unfold site bit at p r u y
  have := e.opposite (by omega)
  have := Retain.strict (show a+1 < a+2 by omega) (show a+2 < 2*minority w by omega)
  have := Retain.strict (show b-2 < b-1 by omega) (show b-1 < 2*minority w by omega)
  have mono (x y : ℕ) (j : x ≤ y) (k : y < b) : Retain.stamp w x ≤ Retain.stamp w y := by
    rcases j.eq_or_lt with rfl|g
    · exact le_rfl
    exact (Retain.strict g (k.trans m)).le
  have := mono (a+1) (b-2) (by omega) (by omega)
  have := mono (a+2) (b-1) (by omega) (by omega)
  exact ⟨l,⟨by omega,by omega,by omega⟩,by omega,by omega,by omega⟩

namespace Edit

theorem second_probe (l : q < minority w-1) (v : entry (row w i j) q ∈ [3,13]) :
    let a := start w i j q
    let b := start w i j (q+1)
    let c := probe w i j q 2
    a+5 ≤ c ∧ c+3 ≤ b ∧ c%2 ≠ b%2 ∧ w[orient w j c]? = some Letter.H := by
  rw [row_entry,ite_eq_left l] at v
  cases j
  · have z := row_edge l i
    obtain ⟨p,⟨r,s,t⟩,_⟩ := z.second (.inl v)
    have b : index w i (q+1) < 2 * minority w := z.bound
    exact ⟨r,s,t,Retain.isH (show index w i q+2 < 2*minority w by omega)⟩
  let k := minority w-1-1-q
  have y : k < minority w-1 := by unfold k; omega
  have z := row_edge y i
  obtain ⟨p,_,r,s,t⟩ := z.second (.inr v)
  have b : index w i (k+1) < 2*minority w := z.bound
  have f : source w true q = k+1 := by simp [source,k]; omega
  have g : source w true (q+1) = k := by simp [source,k]; omega
  have a := (Retain.spec b).1
  have x : index w i (k+1)-2 < 2*minority w := by omega
  have := period_long w
  simp only [start,center,probe,f,g,orient,ite_true]
  rw [Nat.sub_sub_self (show Retain.stamp w (index w i (k+1)-2) ≤ period w by omega)]
  exact ⟨by omega,by omega,by omega,Retain.isH x⟩

end Edit
end
end CubicHP.Ratio.Frontier.Interval
