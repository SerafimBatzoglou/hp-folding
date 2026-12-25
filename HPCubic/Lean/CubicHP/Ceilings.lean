module

public import CubicHP.MarkCount

/-! Shift the mark count down by ten while adding 24 sites to the
omission count and 18 to the score. Both inequalities are invariant.
Only ten residues and a short terminal interval need evaluation. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

def limit : ℕ → ℕ
  | 0 => 71
  | 1 => 68
  | 2 => 66
  | 3 => 65
  | 4 => 62
  | 5 => 60
  | 6 => 59
  | 7 => 56
  | 8 => 54
  | _ => 53

def ceiling (j : ℕ) := limit (j%10) - 18*(j/10)

def upper (a q : ℕ) := (3*(5*(q+6)/3) - (6*a+2))/10

theorem range_limit (a : ℕ) : 53 ≤ limit a ∧ limit a ≤ 71 := by
  unfold limit
  split <;> decide

set_option maxHeartbeats 2000000 in
theorem last_checks : ∀ a : Fin 10, ∀ i : Fin 39,
    6*(5*(i.val+100+2)/8) ≤ upper a.val (i.val+100) + 34 + 3*(i.val+100) →
    upper a.val (i.val+100) ≤ limit a.val := by decide +kernel

theorem normalize {a q v : ℕ} (r : a < 10)
    (cost : 10*v + 6*a + 2 ≤ 3*(5*(q+6)/3)) (pay : 6*(5*(q+2)/8) ≤ v + 34 + 3*q) :
    v ≤ limit a := by
  have l := range_limit a
  by_cases small : q < 100
  · omega
  have bound : q ≤ 138 := by omega
  have u : v ≤ upper a q := by unfold upper; omega
  have t := last_checks ⟨a,r⟩ ⟨q-100,by omega⟩
  simp only [show q-100+100 = q by omega] at t
  exact u.trans (t (by omega))

theorem periodic {q v j l : ℕ} (cost : 10*v + 6*j + 2 ≤ 3*(5*l/3))
    (enough : l ≤ q+6) (pay : lower q ≤ v) :
    v + 18*(j/10) ≤ limit (j%10) := by
  apply normalize (q := q+24*(j/10)) (by omega)
  · have : 5*l/3 ≤ 5*(q+6)/3 := Nat.div_le_div_right (by omega)
    rw [show 5*(q+24*(j/10)+6) = 5*(q+6)+3*(40*(j/10)) by omega,
      Nat.add_mul_div_left _ _ (by decide)]
    omega
  · unfold lower Double.pay at pay
    rw [show 5*(q+24*(j/10)+2) = 5*(q+2)+8*(15*(j/10)) by omega,
      Nat.add_mul_div_left _ _ (by decide)]
    omega

variable {r : Row} {b : Fin 2} {flag : Bool} {s : Fin 4}

theorem Failure.score_limit (a : Failure r b flag s) {j : ℕ} (h : j ≤ marks r r.len) :
    best r 0 s.val r.len + 18*(j/10) ≤ limit (j%10) := by
  have cost := a.cost h
  by_cases l : 6 ≤ r.len
  · obtain ⟨q,_,x,y⟩ := a.four s l
    exact periodic cost x y
  have := range_limit (j%10)
  omega

theorem Failure.mark_limit (a : Failure r b flag s) : marks r r.len ≤ 37 := by
  by_contra! h
  have := a.score_limit (j := 38) h
  have e : limit (38%10) = 54 := by decide
  have := a.positive
  omega

theorem Failure.prefix_limit (a : Failure r b flag s) {j k : ℕ}
    (h : j ≤ marks r r.len) (l : k ≤ r.len) : best r 0 s.val k ≤ ceiling j := by
  have := a.score_limit h
  have := monotone r 0 s.isLt l
  unfold ceiling
  omega

end CubicHP.Ratio.LocalPlan
