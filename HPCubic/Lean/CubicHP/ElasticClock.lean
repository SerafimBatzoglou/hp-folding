module

public import CubicHP.ElasticTrace

/-! Read a finite route as intervals between consecutive prescribed
time stamps. The final stamp need not be hydrophobic. -/
@[expose] public section
namespace CubicHP.Ratio.Elastic
open Weave

abbrev Route := List Segment
abbrev Clock := ℕ → ℕ
abbrev Spec := ℕ × ℕ

def spec (s : Segment) : Spec :=
  (s.length, (s.filter (fun e => decide (e.kind ≠ .fixed))).length)

def slack (t : Clock) (i n : ℕ) := (t (i+1)-t i-n)/2

def Fits (t : Clock) (i : ℕ) : List Spec → Prop
  | [] => True
  | (n,k)::gs =>
    (t i + 2 ≤ t (i+1) ∧ t (i+1) = t i + (n + k*(2*slack t i n))) ∧ Fits t (i+1) gs

def climb (s : Segment) (h : ℕ) : Trace :=
  s.map fun e => (e,if e.kind = .fixed then 0 else h)

def plan (t : Clock) (i : ℕ) : Route → Trace
  | [] => []
  | s::ss => climb s (slack t i s.length) ++ plan t (i+1) ss

def mark (r : Route) (j : ℕ) := start (r.drop j).flatten

variable {t : Clock} {i j k : ℕ} {r : Route} {gs : List Spec}

theorem Fits.gap (a : Fits t i gs) (b : j < k) (u : k ≤ gs.length) :
    t (i+j) + 2 ≤ t (i+k) := by
  induction gs generalizing i j k with
  | nil => simp at u; omega
  | cons z gs ih =>
    obtain ⟨n,m⟩ := z
    rw [Fits] at a
    rw [List.length_cons] at u
    cases k with
    | zero => omega
    | succ k =>
      rw [show i+k.succ = i+1+k by omega]
      cases j with
      | zero =>
        cases k with
        | zero => exact a.1.1
        | succ k =>
          have h := ih a.2 (show 0 < k+1 by omega) (by omega)
          simp only [Nat.add_zero] at h ⊢
          have := a.1.1
          omega
      | succ j =>
        rw [show i+j.succ = i+1+j by omega]
        exact ih a.2 (by omega) (by omega)

theorem Fits.sep (a : Fits t 0 gs) (b : j < k) (u : k ≤ gs.length) :
    t j + 1 < t k := by
  have h := a.gap b u
  simp only [Nat.zero_add] at h
  omega

theorem climb_width (s : Segment) (h : ℕ) :
    width (climb s h) = s.length + (spec s).2*(2*h) := by
  induction s with
  | nil => simp [climb,spec,width]
  | cons e s ih =>
    rw [show climb (e::s) h = (e,if e.kind = .fixed then 0 else h) :: climb s h from rfl,
      width,ih]
    by_cases z : e.kind = .fixed <;> simp [spec,z,Nat.add_mul] <;> omega

theorem plan_ready (t : Clock) (i : ℕ) (r : Route) : Ready (plan t i r) := by
  induction r generalizing i with
  | nil => simp [Ready,plan]
  | cons s r ih =>
    intro e h u eq
    rw [plan,List.mem_append] at u
    rcases u with u|u
    · obtain ⟨f,_,v⟩ := List.mem_map.mp u
      simp only [Prod.mk.injEq] at v
      rw [← v.2,v.1,ite_eq_left eq]
    exact ih _ _ _ u eq

@[simp] theorem shape_plan (t : Clock) (i : ℕ) (r : Route) :
    shape (plan t i r) = r.flatten := by
  induction r generalizing i with
  | nil => rfl
  | cons s r ih =>
    rw [plan,shape,List.map_append,show (plan t (i+1) r).map Prod.fst = _ from ih _]
    simp [climb,Function.comp_def]

theorem reached (a : Fits t i (r.map spec)) (u : j ≤ r.length) :
    t i ≤ t (i+j) ∧ paint (plan t i r) (t (i+j)-t i) = mark r j := by
  induction r generalizing i j with
  | nil =>
    have : j = 0 := by simpa using u
    simp [this,mark]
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

theorem duration (a : Fits t i (r.map spec)) :
    t (i+r.length) = t i + width (plan t i r) := by
  induction r generalizing i with
  | nil => simp [plan,width]
  | cons s r ih =>
    simp only [List.map_cons,spec,Fits] at a
    rw [List.length_cons,show i+(r.length+1) = i+1+r.length by omega,
      ih a.2,plan,width_append,climb_width,← Nat.add_assoc]
    rw [show t (i+1) = t i + (s.length + (spec s).2*(2*slack t i s.length)) from a.1.2]

end CubicHP.Ratio.Elastic
