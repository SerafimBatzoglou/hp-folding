module

public import HP3D.SingleGain

/-! Credit 9/2 per consecutive pair of blocked requests. Instead
of splitting into even and odd streaks, pass nine ordered units
from the second member of a paired miss to the first. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset
open scoped Classical
noncomputable section

def unitR (b : Bool) : ℝ := if b then 1 else 0

def quote (b c u : Bool) := 18*unitR b - 4*unitR (b && u) - 9*unitR (b && c)

theorem pair_step (b c u : Bool) (prev now : Prop)
    (step : now ↔ b = true ∧ ¬prev) (e : u = true → c = false) :
    (if now then (18:ℝ) else 0) - (if now ∧ u = true then 4 else 0) +
        (if prev ∧ b = true then 9 else 0) ≤
      quote b c u + (if now ∧ c = true then 9 else 0) := by
  by_cases p : prev <;> cases b <;> cases c <;> cases u <;>
    simp [quote,unitR,step,p] at e ⊢ <;> norm_num

variable (s : Slide)

def owed (a : Gaps) (r k : ℕ) (x : ℤ) : ℝ :=
  if s.Fell a r k x ∧ s.blocked a r k (later k x) then 9 else 0

def bill (a : Gaps) (r : ℕ) (i : Ix) : ℝ :=
  (if s.Gone a r i then 18 else 0) - (if s.Saved a r i then 4 else 0)

def pay (a : Gaps) (r : ℕ) (i : Ix) : ℝ :=
  if s.interior i then quote (s.blocked a r i.1 i.2)
    (s.blocked a r i.1 (later i.1 i.2)) (s.lookup oneNext a r i.1 i.2)
  else 27

def after (f : Profile.Test) : Profile.Test := fun a i => f a (i+1)

variable {s} {a : Gaps} {r k : ℕ} {x : ℤ} {i : Ix}

theorem after_eq (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.inner k x)
    (f : Profile.Test) :
    s.lookup f a r k (later k x) = s.lookup (after f) a r k x := by
  obtain ⟨j,t,e⟩ := s.frame_has hk g.1
  have p : (s.frame k).port (j+1:ℕ) = later k x := by rw [s.next_port,e]; rfl
  rw [s.lookup_eq h hk g.2 (internal hk g e) p,s.lookup_eq h hk g.1 t e,after,add_assoc]

theorem clear_next (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.inner k x)
    (d : s.lookup oneNext a r k x) : s.blocked a r k (later k x) = false := by
  rw [blocked,after_eq h hk g]
  obtain ⟨j,t,e⟩ := s.frame_has hk g.1
  rw [s.lookup_eq h hk g.1 t e,oneNext,decide_eq_true_eq] at d
  rw [s.lookup_eq h hk g.1 t e]
  simp [after,Profile.missed,Scan.miss,d]

theorem owed_bound (s : Slide) (a : Gaps) (r k : ℕ) (x : ℤ) :
    0 ≤ s.owed a r k x ∧ s.owed a r k x ≤ 9 := by
  unfold owed; split <;> norm_num

theorem discounted (h : r+s.len ≤ a.length) (v : i ∈ s.grid) :
    s.bill a r i + s.owed a r i.1 (earlier i.1 i.2) ≤ s.pay a r i + s.owed a r i.1 i.2 := by
  unfold pay
  split
  next g =>
    have hk := (grid_mem.mp v).1
    have b := inner_ok g
    have e := pair_step _ _ _ _ _ (recurrence h hk b) (clear_next h hk b)
    simp only [bill,Gone,Saved,owed,later,earlier,add_sub_cancel_right,
      not_true_eq_false,b.1,g,false_or,true_and]
    exact e
  have f : s.bill a r i ≤ 18 := by unfold bill; split_ifs <;> norm_num
  linarith only [f,(s.owed_bound a r i.1 (earlier i.1 i.2)).2,(s.owed_bound a r i.1 i.2).1]

end
end HP3D.Lower.Slide
