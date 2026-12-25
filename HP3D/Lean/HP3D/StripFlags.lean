module

public import HP3D.StripRewards

/-! Only the positivity flags of the original gaps are needed to select a compressed arc and its guaranteed payment. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

abbrev Flags := List Bool

def flags (w : Gaps) := w.map (fun k => decide (0<k))

@[simp] theorem flags_append (a b : Gaps) : flags (a++b) = flags a ++ flags b :=
  List.map_append

theorem flags_split {w : Gaps} {a b : Flags} (h : flags w = a++b) :
    ∃ x y, w=x++y ∧ flags x=a ∧ flags y=b := by
  refine ⟨w.take a.length,w.drop a.length,(List.take_append_drop ..).symm,?_,?_⟩
  · simpa [flags] using congrArg (List.take a.length) h
  simpa [flags] using congrArg (List.drop a.length) h

theorem flags_count (w : Gaps) : (flags w).count true = positives w := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    cases k <;> simp [flags,positives,add_comm] at ih ⊢ <;> omega

def plainCost (f : Flags) := if 2 ≤ f.length then f.length - f.count true else 0

theorem plain_eq (w : Gaps) : plainCost (flags w) = due w := by
  rw [plainCost,flags_count,show (flags w).length=w.length by simp [flags],due]
  have := Sweep.span_le w
  cases w with
  | nil => simp
  | cons k w =>
    cases w with
    | nil =>
      cases k <;> simp [Lower.span,body,positives]
    | cons l w =>
      simp only [List.length_cons] at this ⊢
      split_ifs <;> omega

def permits (d : ℕ) (f : Flags) :=
  if f = [false] then d.testBit 0 else d.testBit 1 && d.testBit 2

theorem flags_span (w : Gaps) : Lower.span w=1 ↔ flags w=[false] := by
  have h := Sweep.span_le w
  match w with
  | [] => simp [Lower.span,body,flags]
  | [k] => cases k <;> simp [Lower.span,body,flags]
  | k::l::t =>
    simp only [List.length_cons] at h
    simp [flags,show Lower.span (k::l::t)≠1 by omega]

theorem permits_span {d : ℕ} {w : Gaps} (h : permits d (flags w)) :
    supports d (Lower.span w) := by
  unfold permits at h
  simp only [← flags_span] at h
  unfold supports
  split_ifs at h ⊢
  · exact h
  · exact (Bool.and_eq_true_iff.mp h).1
  exact (Bool.and_eq_true_iff.mp h).2

end Detour

end HP3D.Profile.Runs.Strip
