module

public import HP3D.StripList

/-! An all-binary target for the steep and plain inequalities. Charge each run at its end, including the final run, so there is no approximation at a cut. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library

def lastCharge (k : Kind) (m : ℕ) : ℤ :=
  (k.bonus m : ℤ) - if nonsingle m then k.change else 0

def target (k : Kind) : ℕ → Flags → ℤ
  | m, [] => lastCharge k m
  | m, false::f => (k.base:ℤ)+200 + target k (m+1) f
  | m, true::f => (k.base:ℤ)-k.gap + lastCharge k m + target k 1 f

theorem target_eq (k : Kind) (m : ℕ) (w : Gaps) :
    target k m (flags w) =
      ((k.base:ℤ)+200)*w.length + ((sizes m w).map k.bonus).sum -
      ((k.gap:ℤ)+200)*positives w - (k.change:ℤ)*(sizes m w).countP nonsingle := by
  induction w generalizing m with
  | nil =>
    by_cases h : nonsingle m <;>
      simp [flags,target,lastCharge,sizes,positives,h]
  | cons x w ih =>
    cases x with
    | zero =>
      rw [show flags (0::w)=false::flags w from rfl,target,ih]
      simp [sizes,positives]; ring
    | succ x =>
      rw [show flags ((x+1)::w)=true::flags w from rfl,target,ih]
      by_cases h : nonsingle m <;> simp [sizes,positives,lastCharge,h] <;> ring

theorem match_target (k : Kind) (w : Gaps) :
    target k 1 (flags w) = (k.demand w:ℤ)-k.discount w := by
  rw [target_eq,Kind.demand,Kind.discount,Kind.extra]
  push_cast
  ring

def Coverage (k : Kind) :=
  ∃ D C : ℕ, ∀ f : Flags, ∃ v, Offered D f v ∧ target k 1 f ≤ 100*(v:ℤ)+C

theorem Coverage.strip {k : Kind} (h : Coverage k) : k.Coverage := by
  obtain ⟨D,C,a⟩ := h
  refine ⟨D,C,fun w => ?_⟩
  obtain ⟨v,p,e⟩ := a (flags w)
  rw [match_target] at e
  exact ⟨v,p.actual,by omega⟩

theorem comparison (a : Coverage .steep) (b : Coverage .plain) :
    Compact.Layouts indices ∧ Compact.Extra := Kind.comparison a.strip b.strip

end Detour.Library

end HP3D.Profile.Runs.Strip
