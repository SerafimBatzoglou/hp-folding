module

public import CubicHP.FiniteLocal

/-! It suffices to try four consecutive omission counts. The payment
bound already forces a putative failure down to at most 138 sites. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

def lower (q : ℕ) := Double.pay (5*(q+2)/8+1-4) 16 q

variable {r : Row} {b : Fin 2} {flag : Bool} {s : Fin 4} {i j c : ℕ}

theorem Short.mono (a : Short r b flag) (l : i ≤ j) (h : j ≤ r.len) :
    r.mass i ≤ r.mass j := by
  induction j, l using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (a.sorted _ h)

theorem Short.final (a : Short r b flag) (rank : (s.val+c-1)%4 = 2)
    (reserve : 3 ≤ c) (enough : c ≤ r.len) :
    lower (r.len-c) ≤ best r 0 s.val r.len := by
  by_cases pos : 0 < lower (r.len-c)
  · let q := r.len-c
    let h := 5*(q+2)/8+1-4
    let k := c-3
    let x := Action.branch .spare q h
    change 0 < 6*h - (16+3*q) at pos
    obtain ⟨m,l,u,t⟩ := a.supply (q+2) (by omega) (by unfold q; omega)
    have f : h+4 ≤ m := by unfold h; omega
    have g : h+2 ≤ q := by unfold h at *; omega
    have bnd : r.mass (c-1+(h+2)) + (h+4) ≤ r.mass r.len := by
      have e := a.mono (i := c-1+(h+2)) (j := r.len-(q+2)+m-1)
        (by unfold q at *; omega) (by unfold q at *; omega)
      omega
    have last := a.last
    have good : x.Legal r k ((s.val+k)%4) := by
      change 0 < h ∧ h ≤ q ∧ 0 < r.y (k+2+q) ∧ 3*q < 6*h-16 ∧
        ((s.val+k)%4+2)%4 = 2 ∧ h+2 ≤ q ∧
        r.mass (k+2+(h+2)) + (h+4) ≤ r.mass (k+2+1+q)
      rw [show k+2 = c-1 by unfold k; omega,show c-1+q = r.len-1 by unfold q; omega,
        show c-1+1+q = r.len by unfold q; omega]
      exact ⟨by omega,by omega,last,by omega,by unfold k; omega,g,bnd⟩
    have v := terminal (n := r.len) s.isLt good (by
      simp only [x,Action.width,Kind.kept,q,k]; omega)
    change 6*h - (16+3*q) ≤ _
    simp only [x,Action.gain,Kind.gross] at v
    omega
  omega

theorem Short.four (a : Short r b flag) (s : Fin 4) (h : 6 ≤ r.len) :
    ∃ q, q+3 ≤ r.len ∧ r.len ≤ q+6 ∧ lower q ≤ best r 0 s.val r.len := by
  obtain ⟨x,y,z⟩ := (Double.phase s.val).2
  exact ⟨r.len-Double.second s.val,by omega,by omega,a.final z x (by omega)⟩

/-- A direct arithmetic replacement for evaluating the full final-action
table at large lengths. -/
theorem long_pay {l q : ℕ} (a : 139 ≤ l) (h : l ≤ q+6) :
    5*l < 6+10*lower q := by
  unfold lower Double.pay
  rcases show q = 133 ∨ q = 134 ∨ q = 135 ∨ q = 136 ∨ 137 ≤ q by omega with
    rfl|rfl|rfl|rfl|b <;> omega

theorem fee_le_sum (r : Row) (flag : Bool) (loan : ℕ) (h : j < r.len) :
    fee r flag loan j ≤ fees r flag loan r.len :=
  Finset.single_le_sum (f := fee r flag loan) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr h)

theorem Failure.first (a : Failure r b flag s) : 6 ≤ fees r flag b.val r.len := by
  obtain ⟨k,h,t⟩ := a.mark
  have e := fee_le_sum r flag b.val h
  unfold fee at e
  omega

theorem Failure.limits (a : Failure r b flag s) :
    r.len ≤ 138 ∧ r.mass r.len ≤ 230 ∧ best r 0 s.val r.len ≤ 68 := by
  have := a.capacity r.len le_rfl
  have := a.unpaid
  have := a.first
  by_cases z : 139 ≤ r.len
  · obtain ⟨q,_,d,t⟩ := a.four s (by omega)
    have := long_pay z d
    omega
  omega

end CubicHP.Ratio.LocalPlan
