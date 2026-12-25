module

public import CubicHP.MarkFacts

/-! A numerical form of the remaining mixed induction. This removes
the optimizer and the full row from its statement. All variables at a
positive index refer to a mark, index zero to the empty prefix. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

structure Chain where
  n : ℕ
  site : ℕ → ℕ
  length : ℕ → ℕ
  score : ℕ → ℕ
  excess : ℕ → ℕ
  wide : ℕ → ℕ

namespace Chain

structure Rules (c : Chain) : Prop where
  count : 1 ≤ c.n ∧ c.n ≤ 37
  empty : c.site 0 = 0 ∧ c.score 0 = 0 ∧ c.excess 0 = 0 ∧ c.wide 0 = 0
  first : 2 ≤ c.site 1
  ordered : ∀ i j, i < j → j ≤ c.n → c.site i < c.site j ∧ c.score i ≤ c.score j
  limits : ∀ j ≤ c.n, c.site j ≤ 138 ∧ c.score j ≤ 68 ∧ c.score j ≤ ceiling j
  gap : ∀ j, 0 < j → j ≤ c.n → c.wide j = c.wide (j-1) +
    if c.site (j-1)+1 < c.site j then 1 else 0
  step : ∀ j, 0 < j → j ≤ c.n → 3 ≤ c.length j ∧
    c.excess (j-1)+3*c.length j ≤ c.excess j+8 ∧
    c.excess j+6 ≤ c.excess (j-1)+3*c.length j
  capacity : ∀ j ≤ c.n, c.excess j + 6*j + 2*c.wide j ≤ 3*(5*c.site j/3)
  zero : ∀ j, 0 < j → j ≤ c.n → c.score j = 0 → c.excess j ≤ 1
  triple : 3 ≤ c.n → c.site 2 = c.site 1+1 → c.site 3 = c.site 2+1 →
    c.score 3 ≤ 6 → c.excess 3 ≤ 57
  single : ∀ m j, m < j → j ≤ c.n →
    c.site j-c.site m ≤ Rect.sites (c.score j-c.score m) ∨
    c.length j ≤ Rect.supply (c.score j-c.score m)
  pool : ∀ m i j, m < i → i ≤ j → j ≤ c.n →
    let z := c.score j-c.score m + 3*(c.site j-c.site i)
    c.site i-c.site m ≤ Rect.sites z ∨
      c.excess j + 6*(j-i+1) + 2*c.wide j ≤
      c.excess (i-1) + 2*c.wide i + 3*Rect.supply z
  close : ∀ m i j, m < i → i < j → j ≤ c.n → c.site m+2 ≤ c.site i →
    c.site j-c.site i ≤ 3 → c.site j-c.site i+2 ≤ c.length j →
    let q := c.site j-c.site i
    c.score m+q+(if q+3 ≤ c.length j then 4 else 2) ≤ c.score j

/-- The numerical induction target. -/
def Bound : Prop :=
  ∀ c : Chain, Rules c → 0 < c.score c.n → c.excess c.n + 1 ≤ 10*c.score c.n

noncomputable section
def extract (r : Row) (b : Fin 2) (flag : Bool) (s : Fin 4) : Chain :=
  ⟨marks r r.len,pos r,fun j => r.y (atMark r j),
   fun j => LocalPlan.score r s (pos r j),
   fun j => LocalPlan.excess r flag b.val (pos r j),
   fun j => LocalPlan.wide r (pos r j)⟩

variable {r : Row} {b : Fin 2} {flag : Bool} {s : Fin 4}

theorem rules (a : Reduced r b flag s) : Rules (extract r b flag s) := by
  have h : Short r b flag := a.toShort
  have first : 1 ≤ marks r r.len := a.marked
  constructor
  · exact ⟨first,a.count⟩
  · simp only [extract,pos_zero,LocalPlan.excess,h.start,Nat.mul_zero,Nat.zero_sub,LocalPlan.wide,
      Finset.range_zero,Finset.sum_empty]
    exact ⟨trivial,rfl,trivial,trivial⟩
  · obtain ⟨l,t,_,e⟩ := rank (by decide : 0 < 1) first
    have := h.mark_order l t
    change 2 ≤ pos r 1
    omega
  · intro i j x y
    have z := increasing x (show j ≤ marks r r.len from y)
    exact ⟨z,score_mono _ _ z.le⟩
  · intro j l
    have x := (pos_info (show j ≤ marks r r.len from l)).1
    exact ⟨x.trans a.sites,(score_mono r s x).trans a.bound,a.prefixes _ l _ x⟩
  · exact fun _ x y => h.gap x y
  · intro j x y
    have f := (rank x (show j ≤ marks r r.len from y)).2.1
    have := h.jump x y
    have := marked_fee f b.val flag
    simp only [extract]
    omega
  · intro j l
    obtain ⟨x,y⟩ := pos_info (show j ≤ marks r r.len from l)
    have t := h.capacity_marks x
    rwa [y] at t
  · exact fun _ x y z => h.zero_limit (s := s) x y z
  · exact fun l x y z => h.triple (s := s) l x y z
  · exact fun _ _ x y => h.single x y s
  · exact fun _ _ _ x y z => h.pool x y z s
  · exact fun m _ _ _ x y z g t => h.close (m := m) x y z g t s

theorem validate (inductionProof : Bound) : Certificate := by
  intro r b flag s a
  have h := rules a
  let c := extract r b flag s
  obtain ⟨l,u⟩ := pos_info (le_refl (marks r r.len))
  have e := (a.no_mark_between l le_rfl u.symm).1
  have paid := a.unpaid
  have eq := a.exact (le_refl r.len)
  have pos := a.positive
  have v := score_mono r s l
  change c.score c.n ≤ best r 0 s.val r.len at v
  change LocalPlan.excess r flag b.val r.len = c.excess c.n at e
  have z := h.zero _ h.count.1 le_rfl
  change c.score c.n = 0 → c.excess c.n ≤ 1 at z
  have := inductionProof c h (by omega)
  omega

end
end Chain
end CubicHP.Ratio.LocalPlan

namespace CubicHP.Ratio

theorem chains_suffice (bound : LocalPlan.Chain.Bound)
    (walks : Physical LocalPlan.plans) : Target :=
  certificate_suffices (LocalPlan.Chain.validate bound) walks

end CubicHP.Ratio
