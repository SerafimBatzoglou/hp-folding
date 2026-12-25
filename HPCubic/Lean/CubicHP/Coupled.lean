module

public import CubicHP.ThreeMarks

/-! Short coupled offers. The earlier target need not be the last
preceding mark. Its reserve must be strictly after the paid prefix. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

variable {r : Row} {s : Fin 4} {x j q : ℕ}

/-- Payment at any incoming phase for a branch on q omitted sites. -/
theorem coupled_pay (close : q ≤ 3) (start : 3 ≤ r.y j)
    (endAt : q+2 ≤ r.y (j+q)) :
    ∃ k : Kind, k.kept = 2 ∧ (∀ d, k.fits r j d q q) ∧
      k.gross q = 4*q+(if q+3 ≤ r.y (j+q) then 4 else 2) := by
  by_cases high : q+3 ≤ r.y (j+q)
  · by_cases unit : r.y j = 3 ∧ r.direct j
    · refine ⟨.unit,rfl,fun _ => ?_,?_⟩
      · exact ⟨rfl,close,unit.1,unit.2,high⟩
      · rw [ite_eq_left high]; rfl
    · refine ⟨.boost,rfl,fun _ => ?_,?_⟩
      · exact ⟨rfl,close,by by_cases e : r.y j = 3
                            · exact Or.inr ⟨e,fun h => unit ⟨e,h⟩⟩
                            · exact Or.inl (by omega),high⟩
      · rw [ite_eq_left high]; rfl
  · refine ⟨.coupled,rfl,fun _ => ?_,?_⟩
    · exact ⟨rfl,close,start,endAt⟩
    · rw [ite_eq_right high]; rfl

theorem couple (s : Fin 4) (reserve : x < j) (gap : 1 ≤ q) (close : q ≤ 3)
    (start : 3 ≤ r.y j) (endAt : q+2 ≤ r.y (j+q)) :
    score r s x + q + (if q+3 ≤ r.y (j+q) then 4 else 2) ≤ score r s (j+q+1) := by
  obtain ⟨k,keep,fit,value⟩ := coupled_pay close start endAt
  let phase := (s.val + emitted (optimize r 0 s.val x))%4
  let extra := if q+3 ≤ r.y (j+q) then 4 else 2
  have pos : 1 ≤ extra := by unfold extra; split <;> omega
  have inc := Rect.place (x := x) (t := q+extra-1) (s := phase)
    (by unfold phase; omega) (by omega) gap le_rfl (by omega) (fit _) (by unfold extra; omega)
  have p := optimized r (0+x) phase (j+q+1-x)
  have d := continuation (r := r) (n := x) s.isLt p
  rw [show x+(j+q+1-x) = j+q+1 by omega,Nat.zero_add] at d
  change score r s x + best r x phase (j+q+1-x) ≤ score r s (j+q+1) at d
  change score r s x + q + extra ≤ _
  omega

end CubicHP.Ratio.LocalPlan
