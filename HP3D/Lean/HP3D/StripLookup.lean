module

public import HP3D.StripLibrary
public import HP3D.StripFlagJoin
public import HP3D.StripStacks

/-! The indexed library supplies paid moves, including arbitrary relabelings allowed by the binary quote. Ordinary transitions can use any pair of checked entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem total : allRows.length = 1490 := by decide +kernel

theorem dense_total : Solid.batches.length = 94 := by decide +kernel

def ready (b : Batch) := b.panel.ready && decide (2 ≤ b.count) &&
  decide (b.count ≤ 47) && !b.rows.isEmpty

theorem prepared : allRows.all ready = true := by decide +kernel

theorem dense_prepared : Solid.batches.all ready = true := by decide +kernel

def entry (i : ℕ) :=
  if h : i%1584 < 1490 then allRows[i%1584]'(by rw [total]; exact h)
  else Solid.batches[i%1584-1490]'(by rw [dense_total]; omega)

theorem member (i : ℕ) : entry i ∈ allRows ∨ entry i ∈ Solid.batches := by
  unfold entry
  split
  · exact .inl (List.getElem_mem ..)
  exact .inr (List.getElem_mem ..)

theorem bounds (i : ℕ) :
    (entry i).panel.ready ∧ 2 ≤ (entry i).count ∧ (entry i).count ≤ 47 ∧
      (entry i).rows ≠ [] := by
  have e : ready (entry i) = true :=
    (member i).elim (List.all_eq_true.mp prepared _) (List.all_eq_true.mp dense_prepared _)
  simp [ready] at e
  tauto

def table (i : ℕ) := (entry i).rows.map Row.terms

theorem covers {i d : ℕ} (h : d ∈ table i) : Grants (entry i).panel (entry i).count d := by
  obtain ⟨r,k,rfl⟩ := List.mem_map.mp h
  exact (member i).elim (fun h => placed h k) (fun h => Solid.placed h k)

def available (i : ℕ) (f : Flags) (u : ℕ) :=
  ∃ d ∈ table i, Quote (entry i).count d f u

theorem realize {i u : ℕ} {w : Gaps} (h : available i (flags w) u) (z : ℤ) :
    Section w (entry i).panel.x (entry i).panel.y z (entry i).panel.n
      ((entry i).panel.more z) (125*(entry i).count) ((entry i).panel.price+2*u) := by
  obtain ⟨_,a,b⟩ := h
  exact covers a (b.realize rfl) z

theorem passage {i j r : ℕ} {w : Gaps}
    (h : (entry i).panel.legal (entry j).panel (flags w))
    (e : r ≤ (entry i).panel.across (entry j).panel +
      (entry i).panel.toll (entry j).panel (flags w)) :
    (entry i).panel.Connect (entry j).panel w r :=
  Panel.can_pay (bounds i).1 (bounds j).1 h e

end Detour.Library

end HP3D.Profile.Runs.Strip
