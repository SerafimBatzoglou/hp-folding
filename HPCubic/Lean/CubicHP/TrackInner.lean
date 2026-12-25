module

public import CubicHP.TrackUnderTime

/-! The first intervening retained H of a suitable crossing is
at odd distance at least three from each of its bounding centers. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Run Circle Opt
noncomputable section

def InteriorHit (x : ℕ) := x ∈ [2,3,7,13,17]

instance (x : ℕ) : Decidable (InteriorHit x) := by unfold InteriorHit; infer_instance

variable {w : Word} {i j : Bool} {a b q : ℕ}

theorem Edge.inner (e : Edge w i a b)
    (v : InteriorHit (if j then flip (atom w a b) else atom w a b)) :
    a+1 < b ∧ (j = false →
      Retain.stamp w a+3 ≤ Retain.stamp w (a+1) ∧ Retain.stamp w (a+1)+3 ≤ Retain.stamp w b) ∧
      (j = true → Retain.stamp w a+3 ≤ Retain.stamp w (b-1) ∧
        Retain.stamp w (b-1)+3 ≤ Retain.stamp w b) := by
  have test : ∀ (x y z : Bool) (m : Fin 3),
      let c := cross x.toNat (Run.encode m y).val
      InteriorHit (if z then flip c else c) →
        (z = false → x = false ∧ (y = false ∨ 0 < m.val)) ∧
        (z = true → y = false ∧ (x = false ∨ 0 < m.val)) := by decide
  unfold atom at v
  by_cases k : b = a+1
  · rw [ite_eq_left k] at v
    cases j <;> simp only [Bool.false_eq_true,↓reduceIte] at v <;> split at v <;>
      exfalso <;> revert v <;> decide
  · rw [ite_eq_right k] at v
    obtain ⟨l,r⟩ := test _ _ _ _ v
    have u : a+1 < b := by have := e.lt; omega
    have y := e.indirect u
    have p : b < 2*minority w := e.bound
    have c := Retain.strict (show a < a+1 by omega) (u.trans p)
    have d := Retain.strict (show b-1 < b by omega) p
    have m : Retain.stamp w (a+1) ≤ Retain.stamp w (b-1) := by
      by_cases f : a+1 = b-1
      · rw [f]
      exact (Retain.strict (by omega) (by omega)).le
    refine ⟨u,fun x => ⟨y.1 (l x).1,?_⟩,fun x => ⟨?_,y.2 (r x).1⟩⟩
    · rcases (l x).2 with f|f
      · have := y.2 f; omega
      simp only [Run.level] at f
      have := e.distant (by omega); omega
    rcases (r x).2 with f|f
    · have := y.1 f; omega
    simp only [Run.level] at f
    have := e.distant (by omega); omega

namespace Edit

theorem inner_probe (l : q < minority w-1) (v : InteriorHit (entry (row w i j) q)) :
    let a := start w i j q
    let b := start w i j (q+1)
    let c := probe w i j q 1
    a+3 ≤ c ∧ c+3 ≤ b ∧ c%2 ≠ a%2 ∧ w[orient w j c]? = some Letter.H := by
  rw [row_entry,ite_eq_left l] at v
  cases j
  · have z := row_edge l i
    obtain ⟨p,r,_⟩ := z.inner (j := false) v
    have b : index w i (q+1) < 2 * minority w := z.bound
    exact ⟨(r rfl).1,(r rfl).2,(z.opposite p).1,Retain.isH (p.trans b)⟩
  let k := minority w-1-1-q
  have y : k < minority w-1 := by unfold k; omega
  have z := row_edge y i
  obtain ⟨p,_,r⟩ := z.inner (j := true) v
  have m := r rfl
  have u := (z.opposite p).2
  have b : index w i (k+1) < 2*minority w := z.bound
  have f : source w true q = k+1 := by simp [source,k]; omega
  have g : source w true (q+1) = k := by simp [source,k]; omega
  have a := (Retain.spec b).1
  have x : index w i (k+1)-1 < 2*minority w := by omega
  have := period_long w
  simp only [start,center,probe,f,g,orient,ite_true]
  rw [Nat.sub_sub_self (show Retain.stamp w (index w i (k+1)-1) ≤ period w by omega)]
  exact ⟨by omega,by omega,by omega,Retain.isH x⟩

theorem inner_delay (l : q < minority w-1) (v : InteriorHit (entry (row w i j) q)) :
    let t := delayAt w i j q 1
    3 ≤ t ∧ start w i j q + t + 3 ≤ start w i j (q+1) ∧ t%2 = 1 ∧
      w[orient w j (start w i j q+t)]? = some Letter.H := by
  obtain ⟨a,b,c,h⟩ := inner_probe l v
  simp only [delayAt,Nat.add_sub_of_le (by omega : start w i j q ≤ probe w i j q 1)]
  exact ⟨by omega,b,by omega,h⟩

end Edit
end
end CubicHP.Ratio.Frontier.Interval
