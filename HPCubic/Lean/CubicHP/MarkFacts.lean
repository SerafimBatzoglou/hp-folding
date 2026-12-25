module

public import CubicHP.MarkRanks

/-! Remove the unmarked sites from the local checks. Use a one-based
mark index and the optimal payment through the end of each mark. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
noncomputable section

variable {r : Row} {b : Fin 2} {flag : Bool} {s : Fin 4} {m i j : ℕ}

namespace Short

theorem pool_price (a : Short r b flag) (l : 0 < i) (d : i ≤ j) (h : j ≤ marks r r.len) :
    excess r flag b.val (pos r j) + 6*(j-i+1) + 2*wide r (pos r j) ≤
    excess r flag b.val (pos r (i-1)) + 2*wide r (pos r i) +
      3*(r.mass (pos r j)-r.mass (atMark r i)) := by
  have e := d.trans h
  obtain ⟨x,g,_,k⟩ := rank l e
  have t := a.ledger (positions d h) (pos_info h).1
  rw [(pos_info e).2,(pos_info h).2] at t
  have paid : prepaid r flag (pos r i) = 0 := by rw [← k,prepaid_after g]
  rw [paid] at t
  have p := a.exact (pos_info e).1
  have q := a.exact (pos_info h).1
  have f := a.jump l e
  have := marked_fee g b.val flag
  have w := a.sorted _ x
  unfold Row.y at f
  rw [k] at w f
  omega

theorem pool (a : Short r b flag) (e : m < i) (d : i ≤ j) (h : j ≤ marks r r.len)
    (s : Fin 4) :
    let z := score r s (pos r j) - score r s (pos r m) + 3*(pos r j-pos r i)
    pos r i-pos r m ≤ Rect.sites z ∨
    excess r flag b.val (pos r j) + 6*(j-i+1) + 2*wide r (pos r j) ≤
      excess r flag b.val (pos r (i-1)) + 2*wide r (pos r i) + 3*Rect.supply z := by
  have k := d.trans h
  have f := increasing e k
  have u := positions d h
  have l := rank (r := r) (j := i) (by omega) k
  have v := rank (r := r) (j := j) (by omega) h
  have t := Rect.rule a s (pos r m) (atMark r i) (atMark r j) (by omega) (by omega) v.1
  dsimp only at t ⊢
  rw [v.2.2.2,l.2.2.2,show atMark r j-atMark r i = pos r j-pos r i by omega] at t
  have := a.pool_price (by omega : 0 < i) d h
  omega

theorem single (a : Short r b flag) (e : m < j) (h : j ≤ marks r r.len) (s : Fin 4) :
    let z := score r s (pos r j) - score r s (pos r m)
    pos r j-pos r m ≤ Rect.sites z ∨ r.y (atMark r j) ≤ Rect.supply z := by
  have f := increasing e h
  have v := rank (r := r) (j := j) (by omega) h
  have t := Rect.mark (Rect.rule a s) (x := pos r m) (by omega) v.1
  rwa [v.2.2.2] at t

theorem close (_a : Short r b flag) (d : i < j) (h : j ≤ marks r r.len)
    (e : pos r m+2 ≤ pos r i) (u : pos r j-pos r i ≤ 3)
    (endAt : pos r j-pos r i+2 ≤ r.y (atMark r j)) (s : Fin 4) :
    let q := pos r j-pos r i
    score r s (pos r m)+q+(if q+3 ≤ r.y (atMark r j) then 4 else 2) ≤ score r s (pos r j) := by
  have z : 0 < i := by
    by_contra! f
    rw [Nat.eq_zero_of_le_zero f,pos_zero] at e
    omega
  have f := rank z (d.le.trans h)
  have v := rank (z.trans d) h
  have x := increasing d h
  let gap := pos r j-pos r i
  have eq : atMark r i+gap = atMark r j := by unfold gap; omega
  have l := couple (x := pos r m) (q := gap) s (by omega)
    (by unfold gap; omega) u f.2.1 (by rw [eq]; exact endAt)
  rwa [eq,v.2.2.2] at l

theorem zero_limit (a : Short r b flag) (l : 0 < j) (h : j ≤ marks r r.len)
    (z : score r s (pos r j) = 0) : excess r flag b.val (pos r j) ≤ 1 := by
  obtain ⟨f,g,_,e⟩ := rank l h
  have d : pos r j ≤ 2 := by
    by_contra! t
    have q := tip s.isLt (by omega : 2 ≤ atMark r j) (by omega : atMark r j < pos r j) g
    unfold score at z
    omega
  have u := a.capacity_marks (pos_info h).1
  rw [(pos_info h).2] at u
  have w : 1 ≤ wide r (pos r j) := by
    by_cases p : 1 < j
    · have k := rank (by omega : 0 < j-1) (show j-1 ≤ marks r r.len by omega)
      have := a.mark_order k.1 k.2.1
      have := increasing (by omega : j-1 < j) h
      omega
    have := a.mark_order f g
    rw [a.gap l h,show j-1 = 0 by omega,pos_zero,ite_eq_left (by omega)]
    omega
  omega

theorem triple (a : Short r b flag) (h : 3 ≤ marks r r.len)
    (f : pos r 2 = pos r 1+1) (g : pos r 3 = pos r 2+1)
    (v : score r s (pos r 3) ≤ 6) : excess r flag b.val (pos r 3) ≤ 57 := by
  have x := rank (by decide : 0 < 1) (show 1 ≤ marks r r.len by omega)
  have y := rank (by decide : 0 < 2) (show 2 ≤ marks r r.len by omega)
  have z := rank (by decide : 0 < 3) h
  have t := three_marks (j := atMark r 1) (s := s) a (by omega)
    (by rw [show atMark r 1+3 = pos r 3 by omega]; exact v) x.2.1
    (by rw [show atMark r 1+1 = atMark r 2 by omega]; exact y.2.1)
    (by rw [show atMark r 1+2 = atMark r 3 by omega]; exact z.2.1)
  rw [show atMark r 1+2 = atMark r 3 by omega,show atMark r 1+1 = atMark r 2 by omega] at t
  have p := a.jump (by decide : 0 < 1) (by omega)
  have q := a.jump (by decide : 0 < 2) (by omega)
  have u := a.jump (by decide : 0 < 3) h
  have empty : excess r flag b.val 0 = 0 := by simp [excess,a.start]
  rw [show 1-1 = 0 by decide,pos_zero,empty] at p
  rw [show 2-1 = 1 by decide] at q
  rw [show 3-1 = 2 by decide] at u
  omega

end Short
end
end CubicHP.Ratio.LocalPlan
