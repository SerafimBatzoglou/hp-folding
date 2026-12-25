module

public import CubicHP.LinkTimes

/-! Recover witnesses after both clipping and opposite-track repairs.
Only two intervals can need fewer double witnesses than scheduled. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan.Timing
open Arm Weave
noncomputable section
open scoped Classical

def kept (c : Timing) (ys : Tags) (i : ℕ) := Shift.keep c.count c.tags ys i
def observed (c : Timing) (i j : ℕ) := ∃ k < c.limit, c.time k = c.clock i+j
def shrink (c : Timing) (i : ℕ) := if c.source (i+1) < c.raw.length then 0 else 1
def height (c : Timing) (i h : ℕ) := h-c.advance i-c.shrink i

def payment (c : Timing) (ys : Tags) (i : ℕ) :=
  match c.kept ys i with
  | .double h _ => 3*c.height i h
  | x => x.credit

variable {c : Timing} {z i j h : ℕ} {ys : Tags} {tag : Tag} {b : Bool}

namespace Good
variable (g : c.Good z)
include g

omit g in
theorem quiet (ys : Tags) (u : i < c.count) (e : Clip.silent c.raw c.blocks i) :
    c.kept ys i = .quiet false := by
  unfold kept Shift.keep tags
  rw [Clip.at_rank _ u,Clip.remap,ite_eq_left e]
  split <;> rfl

theorem turn_quiet (ys : Tags) : c.kept ys (top c.count) = .quiet false := by
  have := g.positive
  apply quiet
  · unfold top count; omega
  unfold top count Clip.silent
  omega

theorem last_quiet (ys : Tags) : c.kept ys (c.count-1) = .quiet false := by
  have := g.positive
  apply quiet
  · unfold count; omega
  unfold count Clip.silent
  omega

theorem surviving (u : i+1 < c.count) (e : c.kept ys i = tag) (live : tag ≠ .quiet false) :
    Arm.read c.raw (c.source i) = tag ∧
    Backed c.primary c.time c.limit (c.rank i) (c.rank (i+1)) tag ∧
    c.index (i+1) = c.rank (i+1) ∧
    (c.advance i = 0 ∨ (i = 4*c.blocks+2 ∧ tag.guard)) := by
  have a : i < c.count := by omega
  have v : ¬Clip.silent c.raw c.blocks i := fun bad => live (e.symm.trans (quiet ys a bad))
  have f : Arm.read c.raw (c.source i) = tag := by
    unfold kept Shift.keep tags at e
    rw [Clip.at_rank _ a,Clip.remap,ite_eq_right v] at e
    split at e
    · exact False.elim (live e.symm)
    exact e
  have s : c.source i+1 = c.source (i+1) :=
    g.safe.joint (by omega) u (by simpa using v)
  have t := g.support u s
  rw [f] at t
  have r := g.positive
  refine ⟨f,t,?_,?_⟩
  · have nq : ¬c.change (i+1) := by
      unfold change
      unfold Clip.silent at v
      omega
    simp [index,advance,nq]
  unfold advance
  split
  · rename_i y
    have l : i = 4*c.blocks+2 := by
      unfold change at y
      unfold Clip.silent at v
      omega
    exact .inr ⟨l,by rw [← f,l]; exact middle y.1⟩
  exact .inl rfl

theorem unaltered (u : i+1 < c.count) (e : c.kept ys i = tag) (live : tag ≠ .quiet false)
    (v : tag.guard = false) :
    Backed c.primary c.time c.limit (c.index i) (c.index (i+1)) tag ∧
    c.site (i+1) < c.limit ∧ c.clock (i+1) = c.time (c.site (i+1)) := by
  obtain ⟨f,t,r,s⟩ := g.surviving u e live
  have d : c.advance i = 0 := s.resolve_right (fun a => Bool.false_ne_true (v.symm.trans a.2))
  have k : c.source (i+1) < c.raw.length := by
    by_contra! z
    have q := (g.tail_guard u z).1
    rw [f,v] at q
    contradiction
  have a := g.real u k
  exact ⟨by rw [r,index,d,Nat.add_zero]; exact t,a.2.1,a.2.2.2⟩

theorem single (u : i+1 < c.count) (e : c.kept ys i = .single h) :
    SingleSource c.primary c.time c.limit (c.index i) (c.index (i+1)) h ∧
      c.site (i+1) < c.limit ∧ c.clock (i+1) = c.time (c.site (i+1)) :=
  g.unaltered u e (by simp) rfl

theorem begins (u : i+1 < c.count) : c.observed i 0 :=
  ⟨c.site i,(g.actual u).1,(g.actual u).2.2.symm⟩

theorem direct (u : i+1 < c.count) (e : c.kept ys i = .quiet true) :
    2 < c.gap i ∧ c.observed i (c.gap i-1) := by
  obtain ⟨q,l,y⟩ := g.unaltered u e (by simp) rfl
  have r : Direct c.primary c.time c.limit (c.index i) (c.index (i+1)) := q.2 rfl
  change c.site (i+1) < c.limit ∧ c.site i+1 < c.site (i+1) ∧
    c.time (c.site i)+2 < c.time (c.site (i+1)) ∧
    c.time (c.site (i+1)-1)+1 = c.time (c.site (i+1)) at r
  have := (g.actual u).2.2
  unfold gap
  exact ⟨by omega,_,show c.site (i+1)-1 < c.limit by omega,by omega⟩

theorem double (u : i+1 < c.count) (e : c.kept ys i = .double h b) :
    4 ≤ c.height i h ∧
    c.index i+c.height i h+2 < c.index (i+1) ∧
    Supply c.primary c.limit (c.rank i) (c.rank (i+1)) h ∧
    c.index (i+1) = c.rank (i+1) := by
  obtain ⟨f,t,r,_⟩ := g.surviving u e (by simp)
  have x := Clip.fit g.safe.ready (c.source i)
  rw [f] at x
  have a : 8 ≤ h := x.2
  have s : Supply c.primary c.limit (c.rank i) (c.rank (i+1)) h := t
  have := s.early
  refine ⟨?_,?_,s,r⟩
  · unfold height advance shrink
    split_ifs <;> omega
  rw [r,index,height]
  unfold advance shrink
  split_ifs <;> omega

theorem ordinary (b : Bool) (u : i+1 < c.count) (v : i ≠ top c.count)
    (a : (c.kept ys i).active = false) :
    Leg c.count b c.tags ys i (c.gap i) (ordinary c.count b i (c.gap i)) ∧
    Wins (ordinary c.count b i (c.gap i)) (c.gap i) (c.observed i) (c.payment ys i) := by
  have t := g.even_gap u
  refine ⟨ordinary_leg b _ _ u v t.1 t.2,?_⟩
  unfold payment
  cases e : c.kept ys i with
  | quiet d =>
    cases d
    · exact Wins.zero _ _ _
    obtain ⟨l,f⟩ := g.direct u e
    exact Wins.direct _ _ _ l (g.begins u) f
  | single | double => rw [e] at a; contradiction

end Good
end
end CubicHP.Ratio.LocalPlan.Timing
