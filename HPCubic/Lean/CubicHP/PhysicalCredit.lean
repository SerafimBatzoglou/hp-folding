module

public import CubicHP.DoubleTimes

/-! Pay the direct credits, charge at most three lost units of double
height to a protected turn and one to the terminal dummy, and transfer
every other local edge to the original HP word. -/
@[expose] public section
namespace CubicHP.Ratio
open Weave Arm
noncomputable section

namespace Weave.Wins

theorem lift {f : Line} {d k : ℕ} {H G : ℕ → Prop} (w : Wins f d H k)
    (q : ∀ j, H j → G j) : Wins f d G k := by
  obtain ⟨E,s,e⟩ := w
  refine ⟨E,s,fun x hx => ?_⟩
  obtain ⟨a,b,c,r,t⟩ := e x hx
  exact ⟨a,b,q _ c,q _ r,t⟩

end Weave.Wins

namespace LocalPlan.Timing

def charged (c : Timing) (i : ℕ) :=
  (if i = 4*c.blocks+2 then 9 else 0) + (if i = c.count-2 then 3 else 0)

def realized (c : Timing) (ys : Tags) := ∑ i ∈ Finset.range (c.count-1), c.payment ys i

def Works (c : Timing) (b : Bool) (ys : Tags) (i : ℕ) (p : Line) :=
  Leg c.count b c.tags ys i (c.gap i) p ∧ Wins p (c.gap i) (c.observed i) (c.payment ys i)

/-- Only the specialized active intervals need a drawing. -/
def Branches (c : Timing) (b : Bool) (ys : Tags) (f : Drawing) :=
  ∀ i, i+1 < c.count → i ≠ top c.count → (c.kept ys i).active → c.Works b ys i (f i)

def use (c : Timing) (b : Bool) (ys : Tags) (f : Drawing) (i : ℕ) :=
  if (c.kept ys i).active then f i else ordinary c.count b i (c.gap i)

variable {c : Timing} {z i : ℕ} {b : Bool} {ys : Tags} {f : Drawing}
namespace Good
variable (g : c.Good z)
include g

theorem charge (ys : Tags) (u : i+1 < c.count) :
    (c.kept ys i).credit ≤ c.payment ys i + c.charged i := by
  unfold payment
  cases e : c.kept ys i with
  | quiet | single => exact Nat.le_add_right _ _
  | double h t =>
    have m := (g.surviving u e (by simp)).2.2.2
    have q : c.advance i ≤ 3 := by unfold advance; split <;> omega
    have r : c.shrink i ≤ 1 := by unfold shrink; split <;> omega
    have t : c.shrink i = 0 ∨ i = c.count-2 := by
      unfold shrink
      split
      · exact .inl rfl
      · rename_i l
        have := (g.tail u (Nat.le_of_not_gt l)).1
        omega
    have a : c.advance i = 0 ∨ i = 4*c.blocks+2 := m.imp_right And.left
    change 3*h ≤ 3*c.height i h + c.charged i
    unfold charged height
    split_ifs <;> omega

theorem budget (ys : Tags) : Shift.earned c.count c.tags ys ≤ c.realized ys+12 := by
  have := g.positive
  have h := Finset.sum_le_sum (s := Finset.range (c.count-1))
    (fun i e => g.charge ys (i := i) (by have := Finset.mem_range.mp e; omega))
  have m : (∑ i ∈ Finset.range (c.count-1), c.charged i) = 12 := by
    simp [charged,Finset.sum_add_distrib,
      show 4*c.blocks+2 < c.count-1 by unfold count; omega,
      show c.count-2 < c.count-1 by unfold count; omega]
  rw [Finset.sum_add_distrib,m] at h
  have e : (c.kept ys (c.count-1)).credit = 0 := by rw [g.last_quiet]; rfl
  have q := Finset.sum_range_succ (fun j => (c.kept ys j).credit) (c.count-1)
  rw [show c.count-1+1 = c.count by unfold count; omega,e,Nat.add_zero] at q
  change (∑ j ∈ Finset.range c.count, (c.kept ys j).credit) ≤ _
  rw [q]
  exact h

theorem works (a : c.Branches b ys f) (u : i+1 < c.count) (v : i ≠ top c.count) :
    c.Works b ys i (c.use b ys f i) := by
  unfold use
  split
  · exact a i u v (by assumption)
  exact g.ordinary b u v (by simpa using ‹¬(c.kept ys i).active = true›)

theorem legal (a : c.Branches b ys f) : c.Legal b ys (c.use b ys f) :=
  fun _ u v => (g.works a u v).1

theorem pays (a : c.Branches b ys f) {H : ℕ → Prop}
    (w : ∀ i, i+1 < c.count → ∀ j, c.observed i j → H (c.mark i+j)) :
    Pays (c.rail (c.use b ys f)) c.count b H (Shift.earned c.count c.tags ys) := by
  have q := g.budget ys
  unfold realized at q
  refine ⟨c.payment ys,by omega,?_⟩
  intro i u
  by_cases v : i = top c.count
  · subst i
    rw [payment,g.turn_quiet]
    exact Wins.zero _ _ _
  rw [Rail.piece,ite_eq_left u,ite_eq_right v,g.gap_eq _ u]
  exact (g.works a u v).2.lift (w i u)

theorem observed_time (u : i+1 < c.count) (j : ℕ) (e : c.observed i j) :
    ∃ r < c.limit, c.time r = c.clock 0+(c.mark i+j) := by
  obtain ⟨r,h,k⟩ := e
  exact ⟨r,h,by rw [← Nat.add_assoc,g.marked (by omega),k]⟩

end Good
end LocalPlan.Timing

namespace LocalPlan
open Circle
variable {w : Word} {f g : Drawing}

def assemble (w : Word) (f g : Drawing) :=
  belt w ((frontTimes w).use false (back w) f) ((backTimes w).use true (front w) g)

theorem assemble_paid (k : cutoff ≤ minority w)
    (a : (frontTimes w).Branches false (back w) f)
    (b : (backTimes w).Branches true (front w) g) :
    (assemble w f g).Paid w ((frontTimes w).clock 0) (front w) (back w) := by
  have m := front_good k
  have n := back_good k
  refine ⟨belt_marked k (m.legal a) (n.legal b),m.pays a ?_,n.pays b ?_⟩
  · intro i u j e
    obtain ⟨r,l,t⟩ := m.observed_time u j e
    change forward w r = _ at t
    have h := front_letter l (by omega)
    rwa [show forward w r-(frontTimes w).clock 0 = (frontTimes w).mark i+j by omega] at h
  intro i u j e
  obtain ⟨r,l,t⟩ := n.observed_time u j e
  change backward w r = _ at t
  have h := back_letter k ((frontTimes w).use false (back w) f)
    ((backTimes w).use true (front w) g) l (by omega)
  rwa [show backward w r-(backTimes w).clock 0 = (backTimes w).mark i+j by omega] at h

end LocalPlan
open LocalPlan

def ActiveDrawings : Prop :=
  ∃ f g : Word → Drawing, Cost.BeltTime (fun w => assemble w (f w) (g w)) ∧
    Cost.Num letters (fun w => (frontTimes w).clock 0) ∧
    ∀ w, cutoff ≤ minority w →
      (frontTimes w).Branches false (back w) (f w) ∧ (backTimes w).Branches true (front w) (g w)

theorem ActiveDrawings.inputs (u : ActiveDrawings) : MixedInputs := by
  obtain ⟨f,g,t,d,q⟩ := u
  exact ⟨_,_,t,d,fun w h => ⟨rfl,assemble_paid h (q w h).1 (q w h).2⟩⟩

theorem active_suffices (mixed : ActiveDrawings) (circular : CircularWalk) : Target :=
  inputs_suffice mixed.inputs circular

end
end CubicHP.Ratio
