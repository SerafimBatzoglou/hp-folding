module

public import HP3D.SideCheck

/-! Extract usable implications and uniqueness from the kernel calculation. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier
open Run Terminal

namespace Table

def admitted (s : Source) (t : Target) (g : Guard) (r : Rule) :=
  r.source = s ∧ r.target t = true ∧ r.gate.passes g = true

def active (s : Source) (t : Target) (g : Guard) :=
  (candidates s t).filter fun r => r.gate.passes g

theorem guard_mem (g : Guard) : g ∈ guards := by
  obtain ⟨a,b,c,d,e⟩ := g
  have u (i : Bool) : i ∈ bools := by cases i <;> decide
  simp only [guards,List.mem_flatMap,List.mem_map]
  exact ⟨a,u _,b,u _,c,u _,d,u _,e,u _,rfl⟩

theorem target_mem (t : Target) : t ∈ targets := by
  obtain ⟨k,p,b⟩ := t
  simp only [targets,List.mem_flatMap,List.mem_map]
  exact ⟨k,by cases k <;> decide,p,by cases p <;> decide,b,by cases b <;> decide,rfl⟩

theorem all_checked (s : Source) (t : Target) (g : Guard) :
    validList s t g (active s t g) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (show sources.all (fun s => targets.all (fun t => inspect s t (candidates s t))) = true
      from checked) s (by cases s <;> decide)) t (target_mem t)) g (guard_mem g)

theorem mem_active {s : Source} {t : Target} {g : Guard} {r : Rule} :
    r ∈ active s t g ↔ r ∈ rules ∧ admitted s t g r := by
  simp [active,candidates,admitted]
  tauto

theorem unique {s : Source} {t : Target} {g : Guard} {r : Rule}
    (e : r ∈ rules) (a : admitted s t g r) :
    active s t g = [r] ∧ allowed s t g r = true := by
  have u := all_checked s t g
  have d := mem_active.mpr ⟨e,a⟩
  cases x : active s t g with
  | nil => rw [x] at d; contradiction
  | cons y l =>
    cases l with
    | nil =>
      rw [x,List.mem_singleton] at d
      subst y
      exact ⟨rfl,by rwa [x,validList] at u⟩
    | cons y l => simp [x,validList] at u

theorem nodup : rules.Nodup := by decide +kernel
theorem count : rules.length = 66 := by decide +kernel

theorem allows_iff {u v : Bool} : allows u v = true ↔ (u = true → v = true) := by
  cases u <;> cases v <;> decide

structure Good (s : Source) (t : Target) (g : Guard) (r : Rule) : Prop where
  live : s ≠ .off
  busy : t.active = true
  fixed : r.fixed → fixedStart s t
  bypass : ¬(s.first = true ∧ t.fresh = true)
  covered : access t g → (¬s.first = true ∧ s.double = true) ∧ t.follows = true
  vacant : ¬((s.short = true ∧ t.kind = .firstLong) ∧ g.safe = true)
  draw : ¬((s.short = true ∧ t.kind = .lateOne) ∧ ¬g.here = true)
  edge : protects s t g = true
  cap : r.points ≤ 6
  small : s.short = true ∨ exchange s t g = true → r.points ≤ 2
  cut : s.double = true ∧ (t.follows = true ∨ ¬fixedStart s t = true) → r.points ≤ 3

theorem deny {b : Bool} : (!b) = true ↔ ¬b = true := by cases b <;> decide

theorem good {s : Source} {t : Target} {g : Guard} {r : Rule}
    (h : allowed s t g r = true) : Good s t g r := by
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,allows_iff,deny,
    bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,i⟩,j⟩,k⟩,l⟩,m⟩ := h
  exact ⟨a,b,c,d,e,f,i,j,k,l,m⟩

end Table

end Side
end Scene
end
end HP3D.Profile
