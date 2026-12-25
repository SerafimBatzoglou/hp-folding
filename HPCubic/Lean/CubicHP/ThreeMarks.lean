module

public import CubicHP.Pool

/-! Consecutive sites through a prefix of score at most six.
At most one of three sufficiently late positions admits nine
secondaries. The other positions would pay more at rank two. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

variable {r : Row} {b : Fin 2} {flag : Bool} {s : Fin 4} {j n : ℕ}

theorem score_mono (r : Row) (s : Fin 4) (h : j ≤ n) :
    score r s j ≤ score r s n := monotone _ _ s.isLt h

theorem nine (a : Short r b flag) (l : 9 ≤ j) (e : j < r.len)
    (small : score r s (j+1) ≤ 6) (big : 9 ≤ r.y j) : (s.val+j)%4 = 2 := by
  by_contra! bad
  have options : ∃ q k, 5 ≤ q ∧ q ≤ 7 ∧
      Rect.Pattern ((s.val+(j-q-0))%4) q q 8 k ∧ 6+3*q < k.gross q := by
    rcases show (s.val+j)%4 = 3 ∨ (s.val+j)%4 = 0 ∨ (s.val+j)%4 = 1 by omega with h|h|h
    · exact ⟨5,.longSingle,by simp [Rect.Pattern,Kind.gross]; omega⟩
    · exact ⟨6,.longSingle,by simp [Rect.Pattern,Kind.gross]; omega⟩
    · exact ⟨7,.tip,by simp [Rect.Pattern,Kind.gross]; omega⟩
  obtain ⟨q,k,u,v,w,z⟩ := options
  have f : j-q+q = j := by omega
  have fits := Rect.fit_spread (j := j-q) (e := 0) a (by omega)
    (le_refl q) w (by rw [f]; change r.mass j + 8 < r.mass (j+1); unfold Row.y at big; omega) (by omega)
  have := k.bounds
  have win := Rect.place (x := 0) (j := j-q) (k := k) (q := q) (h := q)
    s.isLt (by omega) (by omega) le_rfl (by rw [f]; omega) fits z
  rw [f,Nat.sub_zero] at win
  exact small.not_gt win

theorem nine_limit (a : Short r b flag) (l : 9 ≤ j) (e : j < r.len)
    (small : score r s (j+1) ≤ 6) :
    r.y j ≤ 9 ∧ (9 ≤ r.y j → (s.val+j)%4 = 2) := by
  have t := Rect.mark (Rect.rule a s) (Nat.zero_le _) e
  have h := Rect.mono (show score r s (j+1)-score r s 0 ≤ 6 by omega)
  rw [show Rect.sites 6 = 9 by decide,show Rect.supply 6 = 9 by decide] at h
  exact ⟨by omega,nine a l e small⟩

theorem three (a : Short r b flag) (e : j+3 ≤ r.len) (small : score r s (j+3) ≤ 6) :
    r.y j + r.y (j+1) + r.y (j+2) ≤ 25 := by
  by_cases early : j < 9
  · have := a.capacity (j+3) e
    have := a.sorted j (by omega)
    have := a.sorted (j+1) (by omega)
    have := a.sorted (j+2) (by omega)
    unfold Row.y
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have x := nine_limit a (j := j) (by omega) (by omega)
    ((score_mono _ _ (by omega : j+1 ≤ j+3)).trans small)
  have y := nine_limit a (j := j+1) (by omega) (by omega)
    ((score_mono _ _ (by omega : j+1+1 ≤ j+3)).trans small)
  have z := nine_limit a (j := j+2) (by omega) (by omega) small
  omega

theorem three_marks (a : Short r b flag) (e : j+3 ≤ r.len)
    (small : score r s (j+3) ≤ 6)
    (x : 3 ≤ r.y j) (y : 3 ≤ r.y (j+1)) (z : 3 ≤ r.y (j+2)) :
    3*(r.y j + r.y (j+1) + r.y (j+2)) ≤
      fee r flag b.val j + fee r flag b.val (j+1) + fee r flag b.val (j+2) + 57 := by
  have := three a e small
  unfold fee
  omega

end CubicHP.Ratio.LocalPlan
