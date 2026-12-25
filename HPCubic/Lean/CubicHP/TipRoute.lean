module

public import CubicHP.TipTrace

/-! Compile local geometry certificates with the elastic schedule. -/
@[expose] public section
namespace CubicHP.Ratio.Double.Tip
open Weave
open Elastic (Fits plan spec width climb slack climb_width)

def mark (z : Site) (r : Elastic.Route) (j : ℕ) := first z (r.drop j).flatten

def home (o : Bool) := peg o false 0
def dest (o : Bool) := peg (!o) true 0
def region (o : Bool) (r : Elastic.Route) := cover (dest o) r.flatten
def line (o : Bool) (r : Elastic.Route) (t : Clock) := paint (dest o) (plan t 0 r)

def check (o : Bool) (r : Elastic.Route) : Bool :=
  legal (dest o) r.flatten && first (dest o) r.flatten = home o &&
    (region o r).all (safe (home o) (dest o))

structure Verified (o : Bool) (r : Elastic.Route) (t : Clock) : Prop where
  ok : check o r
  zero : t 0 = 0
  fit : Fits t 0 (r.map spec)

variable {t : Clock} {i j k : ℕ} {r : Elastic.Route} {o : Bool}
theorem reached (z : Site) (a : Fits t i (r.map spec)) (u : j ≤ r.length) :
    t i ≤ t (i+j) ∧ paint z (plan t i r) (t (i+j)-t i) = mark z r j := by
  induction r generalizing i j with
  | nil =>
    have : j = 0 := by simpa using u
    simp [this,mark,plan,Elastic.shape,first]
  | cons s r ih =>
    cases j with
    | zero => simp [mark]
    | succ j =>
      simp only [List.map_cons,spec,Fits] at a
      obtain ⟨b,c⟩ := ih a.2 (j := j) (Nat.le_of_succ_le_succ u)
      rw [show i+j.succ = i+1+j by omega]
      have eq : t (i+1) = t i + width (climb s (slack t i s.length)) := by
        rw [climb_width]
        exact a.1.2
      refine ⟨by omega,?_⟩
      rw [plan,show t (i+1+j)-t i = width (climb s (slack t i s.length)) +
        (t (i+1+j)-t (i+1)) by omega,paint_append,c]
      rfl


namespace Verified
variable (v : Verified o r t)
include v

theorem at_mark (b : j ≤ r.length) :
    line o r t (t j) = mark (dest o) r j := by
  simpa [line,v.zero] using (reached (dest o) v.fit b).2

theorem size : t r.length = width (plan t 0 r) := by
  simpa [v.zero] using Elastic.duration v.fit

theorem good : Valid (dest o) (plan t 0 r) := by
  have := v.ok
  simp only [check,Bool.and_eq_true] at this
  exact valid (by rw [Elastic.shape_plan]; exact this.1.1) (Elastic.plan_ready t 0 r)

theorem covered (b : i ≤ t r.length) :
    ∃ a ∈ region o r, a.has (line o r t i) := by
  rw [v.size] at b
  simpa only [region,line,Elastic.shape_plan] using v.good.covered _ b

theorem path : Path o (t r.length) (line o r t) := by
  have ok := v.ok
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have run : Weave.Run (line o r t) (t r.length) := by rw [v.size]; exact v.good.run
  have l : line o r t 0 = home o := by rw [line,start_paint,Elastic.shape_plan,ok.1.2]
  have u : line o r t (t r.length) = dest o := by rw [line,v.size,end_paint]
  refine ⟨⟨Nat.zero_le _,fun _ _ b _ _ c => run.simple _ b _ c,fun _ _ b => run.step _ b⟩,l,u,?_⟩
  intro i a b
  obtain ⟨z,hz,g⟩ := v.covered b.le
  rcases safe_mem (List.all_eq_true.mp ok.2 _ hz) g with c|c|c
  · exact c
  · exact False.elim (a.ne' (run.simple _ b.le _ (Nat.zero_le _) (c.trans l.symm)))
  exact False.elim (b.ne (run.simple _ b.le _ le_rfl (c.trans u.symm)))

end Verified
end CubicHP.Ratio.Double.Tip
