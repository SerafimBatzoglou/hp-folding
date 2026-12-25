module

public import CubicHP.SampleTime

/-! A fixed menu of singles. The credit determines the only possible
height for each shape. The tests use the *current* physical schedule. -/
@[expose] public section
namespace CubicHP.Ratio
open Arm LocalPlan
noncomputable section
open scoped Classical

inductive Single where
  | plain | tip | extra | coupled | boost | unit | eight
  deriving DecidableEq, Repr

namespace Single

def menu : List Single := [.plain,.tip,.extra,.coupled,.boost,.unit,.eight]

def height (s : Single) (r : ℕ) := match s with
  | .plain => (r+1)/2
  | .tip => r/2
  | .extra | .coupled => (r-1)/2
  | .boost | .unit => (r-2)/2
  | .eight => 2

def price (s : Single) (h : ℕ) := match s with
  | .plain => 2*h-1
  | .tip => 2*h
  | .extra | .coupled => 2*h+1
  | .boost | .unit => 2*h+2
  | .eight => 8

def Fits (s : Single) (c : Timing) (i h : ℕ) : Prop := match s with
  | .plain => 0 < h ∧ c.Pool i h (h+1)
  | .tip => 0 < h ∧ c.Pool i h (h+2)
  | .extra => 2 ≤ h ∧ h ≤ 28 ∧ c.Pool i h (h+3)
  | .coupled => 0 < h ∧ h ≤ 3 ∧ 3 ≤ c.between i 0 ∧ c.Pool i h (h+2)
  | .boost => 0 < h ∧ h ≤ 3 ∧ (4 ≤ c.between i 0 ∨ (c.between i 0 = 3 ∧ ¬c.tight i 0)) ∧
      c.Pool i h (h+3)
  | .unit => 0 < h ∧ h ≤ 3 ∧ c.between i 0 = 3 ∧ c.tight i 0 ∧ c.Pool i h (h+3)
  | .eight => h = 2 ∧ c.index (i+1) = c.index i+3 ∧ c.octet i

def Accept (s : Single) (c : Timing) (i r : ℕ) :=
  s.price (s.height r) = r ∧ s.Fits c i (s.height r)

variable {c : Timing} {i r : ℕ} {s : Single}

theorem Accept.alternative (a : s.Accept c i r) : c.Alternative i r := by
  obtain ⟨e,f⟩ := a
  rw [← e]
  cases s with
  | plain => exact .plain f.1 f.2
  | tip => exact .tip f.1 f.2
  | extra => exact .extra f.1 f.2.1 f.2.2
  | coupled => exact .coupled f.1 f.2.1 f.2.2.1 f.2.2.2
  | boost => exact .boost f.1 f.2.1 f.2.2.1 f.2.2.2
  | unit => exact .unit f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2
  | eight => exact .eight f.2.1 f.2.2

theorem complete (a : c.Alternative i r) : ∃ s ∈ menu, Accept s c i r := by
  cases a with
  | @plain h p t =>
    refine ⟨.plain,by simp [menu],?_⟩
    rw [Accept,show plain.height (2*h-1) = h by simp only [height]; omega]
    exact ⟨rfl,p,t⟩
  | @tip h p t =>
    refine ⟨.tip,by simp [menu],?_⟩
    rw [Accept,show tip.height (2*h) = h by simp only [height]; omega]
    exact ⟨rfl,p,t⟩
  | @extra h p l t =>
    refine ⟨.extra,by simp [menu],?_⟩
    rw [Accept,show extra.height (2*h+1) = h by simp only [height]; omega]
    exact ⟨rfl,p,l,t⟩
  | @coupled h p l u t =>
    refine ⟨.coupled,by simp [menu],?_⟩
    rw [Accept,show coupled.height (2*h+1) = h by simp only [height]; omega]
    exact ⟨rfl,p,l,u,t⟩
  | @boost h p l u t =>
    refine ⟨.boost,by simp [menu],?_⟩
    rw [Accept,show boost.height (2*h+2) = h by simp only [height]; omega]
    exact ⟨rfl,p,l,u,t⟩
  | @unit h p l u v t =>
    refine ⟨.unit,by simp [menu],?_⟩
    rw [Accept,show unit.height (2*h+2) = h by simp only [height]; omega]
    exact ⟨rfl,p,l,u,v,t⟩
  | eight u t => exact ⟨.eight,by simp [menu],rfl,rfl,u,t⟩

def choose (c : Timing) (i r : ℕ) : List Single → Single
  | [] => .plain
  | s::ss => if s.Accept c i r then s else choose c i r ss

theorem found {ss : List Single} (a : ∃ s ∈ ss, Accept s c i r) :
    (choose c i r ss).Accept c i r := by
  induction ss with
  | nil => simp at a
  | cons s ss ih =>
    rw [choose]
    split
    · assumption
    rename_i h
    apply ih
    obtain ⟨v,e,f⟩ := a
    rcases List.mem_cons.mp e with rfl|k
    · contradiction
    exact ⟨v,k,f⟩

theorem chosen (a : c.Alternative i r) : (choose c i r menu).Accept c i r :=
  found (complete a)

end Single
end
end CubicHP.Ratio
