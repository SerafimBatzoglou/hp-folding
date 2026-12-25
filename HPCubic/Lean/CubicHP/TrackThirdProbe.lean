module

public import CubicHP.TrackNarrowSelect

/-! Label 15 has three or more retained H's and an indirect exit.
The second and third probes therefore work as an offset pair. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
open Run Circle Opt
noncomputable section

variable {w : Word} {i j : Bool} {a b q : ℕ}

theorem Edge.third_entry (e : Edge w i a b)
    (v : (if j then flip (atom w a b) else atom w a b) = 15) :
    a+4 ≤ b ∧
    (j = false → Retain.stamp w a < Retain.stamp w (a+2) ∧
      Retain.stamp w (a+2)+2 ≤ Retain.stamp w (a+3) ∧
      Retain.stamp w (a+3)+3 ≤ Retain.stamp w b ∧
      Retain.stamp w (a+3)%2 ≠ Retain.stamp w a%2) ∧
    (j = true → Retain.stamp w (b-2) < Retain.stamp w b ∧
      Retain.stamp w (b-3)+2 ≤ Retain.stamp w (b-2) ∧
      Retain.stamp w a+3 ≤ Retain.stamp w (b-3) ∧
      Retain.stamp w (b-3)%2 ≠ Retain.stamp w b%2) := by
  have test : ∀ (x y z : Bool) (m : Fin 3),
      let c := cross x.toNat (Run.encode m y).val
      (if z then flip c else c) = 15 →
        m.val = 2 ∧ (z = false → y = false) ∧ (z = true → x = false) := by decide
  unfold atom at v
  by_cases k : b = a+1
  · rw [ite_eq_left k] at v
    cases j <;> simp only [Bool.false_eq_true,↓reduceIte] at v <;> split at v <;>
      exfalso <;> revert v <;> decide
  rw [ite_eq_right k] at v
  obtain ⟨l,y,x⟩ := test _ _ _ _ v
  simp only [Run.level] at l
  have n : a+4 ≤ b := by omega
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
  have q := e.gap (a+3) (by omega) (by omega)
  have s := e.gap (b-3) (by omega) (by omega)
  unfold site bit at f g p r q s
  refine ⟨n,?_,?_⟩
  · intro u
    have := d.2 (y u)
    have := mono (a+3) (b-1) (by omega) (by omega)
    have := Retain.strict (show a+2 < a+3 by omega) (show a+3 < 2*minority w by omega)
    exact ⟨Retain.strict (by omega) (by omega),by omega,by omega,by omega⟩
  intro u
  have := d.1 (x u)
  have := mono (a+1) (b-3) (by omega) (by omega)
  have := Retain.strict (show b-3 < b-2 by omega) (show b-2 < 2*minority w by omega)
  exact ⟨Retain.strict (by omega) t,by omega,by omega,by omega⟩

namespace Edit

theorem third_probe (l : q < minority w-1) (v : entry (row w i j) q = 15) :
    let a := start w i j q
    let b := start w i j (q+1)
    let t := probe w i j q 2
    let c := probe w i j q 3
    a < t ∧ t+2 ≤ c ∧ c+3 ≤ b ∧ c%2 ≠ a%2 ∧ w[orient w j c]? = some Letter.H := by
  rw [row_entry,ite_eq_left l] at v
  cases j
  · have z := row_edge l i
    obtain ⟨n,f,_⟩ := z.third_entry (j := false) v
    obtain ⟨p,r,s,t⟩ := f rfl
    have b : index w i (q+1) < 2 * minority w := z.bound
    exact ⟨p,r,s,t,Retain.isH (show index w i q+3 < 2*minority w by omega)⟩
  let k := minority w-1-1-q
  have y : k < minority w-1 := by unfold k; omega
  have z := row_edge y i
  obtain ⟨_,_,f⟩ := z.third_entry (j := true) v
  obtain ⟨p,r,s,t⟩ := f rfl
  have b : index w i (k+1) < 2*minority w := z.bound
  have u : source w true q = k+1 := by simp [source,k]; omega
  have g : source w true (q+1) = k := by simp [source,k]; omega
  have a := (Retain.spec b).1
  have x : index w i (k+1)-3 < 2*minority w := by omega
  have := period_long w
  simp only [start,center,probe,u,g,orient,ite_true]
  rw [Nat.sub_sub_self (show Retain.stamp w (index w i (k+1)-3) ≤ period w by omega)]
  exact ⟨by omega,by omega,by omega,by omega,Retain.isH x⟩

namespace Job

theorem Compact.third_hit {d : Job} {k : ℕ} (s : d.Compact) (h : d.Core)
    (l : k < d.op.width) (v : d.letterAt k = 15) :
    d.Inset k (d.hitAt k 3) ∧ d.hitAt k 2+2 ≤ d.hitAt k 3 := by
  have := h.known.limit
  obtain ⟨a,b,u,p,r⟩ := third_probe (i := d.o) (j := d.rev)
    (show d.base+k < minority d.w-1 by omega) v
  refine ⟨s.inset h l (by omega) u p r,?_⟩
  unfold hitAt delayAt
  omega

end Job
end Edit
end
end CubicHP.Ratio.Frontier.Interval
