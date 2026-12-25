module

public import HP3D.SixParse

/-! Omitted runs have length one or two and are separated by actual positive gaps. Each join retains its terminal polar beads. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows
namespace Parse

inductive Front : Gaps → Prop where
  | nil : Front []
  | cons {m k : ℕ} {w : Gaps} (e : 0 < m) (l : m ≤ 2) (d : 0 < k) (h : Front w) :
      Front (solid m ++ k::w)

def ShortRuns (s : List ℕ) := ∀ m ∈ s, 0 < m ∧ m ≤ 2
def Skip (w : Gaps) := ∃ k a, w=k::a ∧ 0 < k ∧ Front a
def Back (w : Gaps) := w=[] ∨ ∃ k a, w=k::a ∧ 0 < k ∧ ShortRuns (sizes 1 a)

variable {a b w : Gaps}

theorem ShortRuns.cons {s : List ℕ} {m : ℕ} (h : ShortRuns s) (l : 0 < m) (u : m ≤ 2) :
    ShortRuns (m::s) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|g
  · exact ⟨l,u⟩
  exact h k g

theorem ShortRuns.none {s : List ℕ} (h : ShortRuns s) : s.filter active=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro m e
  have := (h m e).2
  simp [active,show ¬ 3 ≤ m by omega]

theorem Front.list (h : Front a) :
    ∃ s, ShortRuns s ∧ ∀ t, sizes 1 (a++t) = s++sizes 1 t := by
  induction h with
  | nil => exact ⟨[],by simp [ShortRuns],fun _ => rfl⟩
  | @cons m k w e l d g ih =>
    obtain ⟨s,b,r⟩ := ih
    refine ⟨m::s,b.cons e l,fun t => ?_⟩
    rw [List.append_assoc,List.cons_append,more e d,r,List.cons_append]

theorem Front.last (h : Front a) (k : ℕ) (d : 0 < k) :
    ∃ b t, k::a=t++[b] ∧ 0 < b := by
  induction h generalizing k with
  | nil => exact ⟨k,[],rfl,d⟩
  | @cons m n w e l g r ih =>
    obtain ⟨b,t,h,p⟩ := ih n g
    exact ⟨b,k::(solid m++t),by rw [List.cons_append,List.append_assoc,h],p⟩

theorem Skip.buffer (h : Skip w) : LocalPath.Buffered w ∧ 1 ≤ positives w := by
  obtain ⟨k,a,rfl,d,e⟩ := h
  obtain ⟨b,t,l,p⟩ := e.last k d
  exact ⟨LocalPath.buffered rfl l d p,by simp [positives,d.ne']⟩

theorem Skip.sizes (h : Skip w) :
    ∃ s, ShortRuns s ∧ ∀ a b, Runs.sizes 1 (a++w++b) = Runs.sizes 1 a ++ s ++ Runs.sizes 1 b := by
  obtain ⟨k,t,rfl,d,g⟩ := h
  obtain ⟨s,e,c⟩ := g.list
  refine ⟨s,e,fun a b => ?_⟩
  rw [List.append_assoc,List.cons_append,split d,c,List.append_assoc]

end Parse

end Tiles

end HP3D.Profile.Runs
