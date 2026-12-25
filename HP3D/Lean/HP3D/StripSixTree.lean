module

public import HP3D.StripSixRoute

/-! Structural replay of binary splits. A successful tree certifies every continuation of length at least forty including words that stop at the depth bound. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Six

inductive Fork where
  | leaf (p : Paths)
  | split (a b : Fork)

def replay (A N : ℕ) : Flags → Fork → Bool
  | v, .leaf x => !v.isEmpty && test A N v x
  | v, .split a b => decide (v.length<40) &&
    replay A N (v++[false]) a && replay A N (v++[true]) b

def Covers (v : Flags) :=
  ∀ f : Flags, 40 ≤ (v++f).length →
    ∃ u t, v++f=u++t ∧ u≠[] ∧ Stop u

theorem Covers.fork {v : Flags} (n : v.length<40)
    (a : Covers (v++[false])) (b : Covers (v++[true])) : Covers v := by
  intro f h
  cases f with
  | nil => simp at h; omega
  | cons x f =>
    rw [show v++x::f=v++[x]++f by simp] at h ⊢
    cases x
    · exact a f h
    exact b f h

theorem sound {A N : ℕ} (g : checked A N) {v : Flags} {p : Fork}
    (h : replay A N v p) : Covers v := by
  induction p generalizing v with
  | leaf x =>
    simp only [replay,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
    exact fun f _ => ⟨v,f,rfl,h.1,test_ok g h.2⟩
  | split a b u w =>
    simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Covers.fork h.1.1 (u h.1.2) (w h.2)

theorem empty (h : Covers []) : Tree := by
  simpa only [Covers,List.nil_append,Tree] using h

end Detour.Library.Six

end HP3D.Profile.Runs.Strip
