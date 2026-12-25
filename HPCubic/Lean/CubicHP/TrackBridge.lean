module

public import CubicHP.TrackBridgeSpan

/-! The short and long bridges meet the same charge. A long
middle gap permits the adjacent construction with a one-step turn. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

variable {t u d : ℕ} (v : ShortBridge t u) (stairs : Bool)

def bridgePath (stairs : Bool) (t u d : ℕ) : Line :=
  if d = u+2 then shortBridge stairs t u else adjacent t u (u+1) d

include v

theorem ShortBridge.sites :
    let f := shortBridge stairs t u
    f 0 = (0,0,0) ∧ f t = (0,1,0) ∧ f u = (1,2,-1) ∧
      f (u+2) = diag 1 ∧ f (u+2+1) = (1,2,0) := by
  have := v.pre
  have := v.odd
  have := v.gap
  refine ⟨(v.arc stairs).start,?_,?_,?_,?_⟩
  · rw [shortBridge,Double.join_left _ _ (by omega),shortFront,Double.join_left _ _ le_rfl]
    exact (arch_arc 0 0 0 1 0 (a := 0) (b := t) (by omega) (by omega) (by decide)).stop
  · rw [shortBridge,Double.join_left _ _ le_rfl]; exact (v.front stairs).stop
  · rw [shortBridge,Double.join_right _ _ (by omega),Double.join_right _ _ (by omega)]
    exact (cap_arc (u+2)).start
  rw [shortBridge,Double.join_right _ _ (by omega),Double.join_right _ _ (by omega),
    capLine,Double.join_right _ _ (by omega),Double.join_left _ _ le_rfl]

theorem ShortBridge.wins {H : ℕ → Prop} {k : ℕ} (a : H 0) (b : H t) (c : H u)
    (g : H (u+2)) (h : H (u+2+1)) (l : k ≤ 3) :
    Wins (shortBridge stairs t u) (u+2+2) H k := by
  obtain ⟨o,i,j,f,s⟩ := v.sites stairs
  have := v.pre
  have := v.gap
  have p := (Witnesses.empty (shortBridge stairs t u) (u+2+2) H).prepend
    (i := u) (j := u+2+1) (by omega) (by
      apply hit_intro (by omega) (by omega) c h
      rw [j,s]; decide)
  have q := p.prepend (i := t) (j := u+2) (by omega) (by
    apply hit_intro (by omega) (by omega) b g
    rw [i,f]; decide)
  have r := q.prepend (i := 0) (j := t) (by omega) (by
    apply hit_intro (by omega) (by omega) a b
    rw [o,i]; decide)
  exact r.wins l

theorem ShortBridge.draw {s : Board} (h : s.OK) (free : Bool)
    (g : u+2 ≤ d) (y : d%2 = 0)
    (w : s.width = 2) (m : s.time 1 = d) (z : s.duration = d+2)
    (a : s.H 0) (b : s.H t) (c : s.H u) (i : s.H d) (j : s.H (d+1))
    (l : s.charge ≤ 3) : s.Draw free (bridgePath stairs t u d) := by
  unfold bridgePath
  split <;> rename_i e
  · subst e
    exact (v.arc stairs).drawTwo h free (fun _ => v.zone stairs free)
      (v.sites stairs).2.2.2.1 w m z (v.wins stairs a b c i j l)
  have := v.even
  have k : Adjacent t u (u+1) d :=
    ⟨v.pre,v.odd,v.gap,v.even,by omega,by omega,by omega,y⟩
  exact k.turn.arc.drawTwo h free (fun _ => k.turn.zone free) k.turn.mid w m z
    (k.wins a b c i (.inr ⟨j,by omega⟩))

end CubicHP.Ratio.Slide.Board
