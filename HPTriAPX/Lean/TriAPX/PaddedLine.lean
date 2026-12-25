module
public import TriAPX.LegFamily

/-! Close a line of strip visits with one more horizontal link.
Only the visits can leave the baseline. -/
@[expose] public section
namespace TriAPX.Strip.Line
open Finset
variable (A : Line) (b : Bool) (n : ℕ)

theorem delaySum : A.time n = A.x n + ∑ i ∈ range n, A.width i := by
  induction n with
  | zero => simp [time,x]
  | succ n ih =>
    rw [time,x,ih,sum_range_succ]
    unfold steps width
    ring

theorem tickSum : A.tick n = A.socket n + ∑ i ∈ range n, A.width i := by
  rw [tick,socket,A.delaySum]; ring

theorem firstGap : A.gap 0 ≤ A.socket n := by
  induction n with
  | zero => simp [socket,x]
  | succ n ih =>
    exact ih.trans ((A.geometry n).2.2.2.le.trans (A.geometry (n+1)).2.2.1.le)

theorem beforeFirst {z : Site} (m : (A.build b n).path.visits z)
    (u : z.1 < A.gap 0) : z.2 = height b := by
  induction n with
  | zero =>
    have g := (A.build b 0).sites _ m
    exact g.2.2.2.1 (le_antisymm g.2.1 g.1)
  | succ n ih =>
    rw [build,Partial.more,Route.append_visits,Partial.extended,Route.append_visits] at m
    rcases m with (h|h)|h
    · exact ih h
    · exact (A.link_sites b n h).2.2
    exact (u.not_ge ((A.firstGap n).trans (A.strip_sites b n h).1)).elim

def padded := (A.build b n).extended

theorem paddedEnds :
    (A.padded b n).start = (0,height b) ∧
    (A.padded b n).finish = (A.socket n,height b) ∧
    (A.padded b n).len = A.tick n := by
  refine ⟨(Route.append_start _ _ (A.build b n).joins).trans (A.build b n).start,?_,(A.build b n).duration⟩
  rw [padded,Partial.extended,Route.append_finish]
  rfl

theorem paddedSites {z : Site} (m : (A.padded b n).visits z) :
    0 ≤ z.1 ∧ z.1 ≤ A.socket n ∧ band b z.2 ∧
    (z.2 ≠ height b → A.gap 0 ≤ z.1 ∧ z.1 ≤ A.x n) := by
  rw [padded,Partial.extended,Route.append_visits] at m
  rcases m with h|h
  · obtain ⟨l,r,s,_⟩ := (A.build b n).sites _ h
    exact ⟨l,r.trans (A.geometry n).2.2.1.le,s,
      fun e => ⟨le_of_not_gt (fun g => e (A.beforeFirst b n h g)),r⟩⟩
  obtain ⟨l,r,s⟩ := A.link_sites b n h
  exact ⟨(A.nonneg n).1.trans l,r,by rw [s]; cases b <;> simp [band,height],
    fun e => (e s).elim⟩

theorem paddedTrace {i : ℕ} (h : i < n) {t : ℤ} (l : 0 ≤ t) (u : t ≤ steps (A.label i)) :
    (A.padded b n).atTime (A.tick i+t) = walk (A.label i) b b t + A.shift i := by
  have g : A.tick i+t ≤ (A.build b n).path.len := by
    rw [(A.build b n).length]; exact A.fits n h u
  rw [padded,Partial.extended,Route.earlier _ _ _ g]
  exact (A.build b n).trace _ h t l u

end TriAPX.Strip.Line
