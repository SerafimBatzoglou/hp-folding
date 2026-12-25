module

public import CubicHP.TrackBridge

/-! Charge a bridge at actual marker times and compute it from the
first interior retained H, using the original short-gap choice. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Cost CubicHP.Machine.Stack
noncomputable section

theorem Cost.Num.bridgePath {U : Type} {x : U → Bits} {a b c i : U → ℕ}
    (stairs : Bool) (t : Num x a) (u : Num x b) (d : Num x c) (j : Num x i) :
    Location x (fun v => Board.bridgePath stairs (a v) (b v) (c v) (i v)) := by
  simp only [Board.bridgePath,ite_apply]
  apply (d.eq (u.add (Num.lit _ 2))).loc _ (Num.adjacent t u u.succ d j)
  apply (j.cmp u).loc
  · apply (j.cmp t).loc (Num.arch (Num.lit _ 0) t j 0 0 0 1 0)
    cases stairs
    · exact (j.cmp t.succ).loc (.const _ (0,2,0))
        (Num.arch (t.add (Num.lit _ 2)) u j 0 2 1 2 (-1))
    have m := u.sub (Num.lit _ 1)
    exact (j.cmp m).loc (Num.zig t.succ m j 0 2 0 (-1)) (.const _ (1,2,-1))
  have v := u.add (Num.lit _ 2)
  exact (j.cmp u.succ).loc (.const _ (1,1,-1)) ((j.cmp v).loc (.const _ (1,1,0))
    ((j.cmp (Count.succ v)).loc (.const _ (1,2,0)) (.const _ (2,2,0))))

namespace Frontier.Interval.Edit
open Opt

def bridges := [93,107]

def bridgeCheck (k : ℕ) :=
  let r := recipe k
  let ms := masks k
  8 < k ∧ ms.length = 3 ∧ r.deleted = [1] ∧ r.padLong = false ∧
    Only (entry ms 0) InteriorHit ∧ entry ms 2 = 2 ∧ r.gross = 3

instance (k : ℕ) : Decidable (bridgeCheck k) := by
  unfold bridgeCheck; dsimp only; infer_instance

theorem bridge_masks : bridges.all (fun k => decide (bridgeCheck k)) := by decide +kernel

theorem Job.Tile.bridge_paid {d : Job} (s : d.Tile) (h : d.Core) (k : d.op.code ∈ bridges)
    (stairs : Bool) :
    d.localBoard.Draw d.free (Board.bridgePath stairs (d.hitAt 0 1) (d.elapsed 1) (d.elapsed 2)) := by
  have t : bridgeCheck d.op.code := of_decide_eq_true (List.all_eq_true.mp bridge_masks _ k)
  unfold bridgeCheck at t
  dsimp only at t
  obtain ⟨b,w,u,p,a,l,g⟩ := t
  rw [h.known.mask_size b] at w
  obtain ⟨z,m,n⟩ := s.two_gap h ⟨w,u,p⟩
  obtain ⟨_,y,o,x,c,h₂⟩ := s.turn_marks h w
  have r : 2 < d.op.width := by omega
  have e := s.compact.first_hit h (by omega : 0 < d.op.width) (h.known.only b (by omega) a)
  have f : Board.ShortBridge (d.hitAt 0 1) (d.elapsed 1) :=
    ⟨by simpa only [Job.elapsed_zero] using e.enter,e.odd,e.exit,y⟩
  obtain ⟨i,j⟩ := s.compact.one_H h r (h.known.label_one b r l)
  exact f.draw stairs h.known.live.ok _ (h.elapsed_gap (by omega : 1 < d.op.width)) o
    z m (n.trans i) x e.letter c h₂ j (le_trans s.compact.charge g.le)

theorem bridge_routes : TileRoutes bridges := by
  intro k l t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    Board.bridgePath (decide (k = 107)) (d.hitAt 0 1) (d.elapsed 1) (d.elapsed 2),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (r : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ r)
    have q := hitAt_time (z := z) i t v o b m (Num.lit _ 0) (Num.lit _ 1)
    exact Num.bridgePath _ q (e 1) (e 2) p
  intro w o b a z d h u
  exact u.1.bridge_paid h (u.2.symm ▸ l) _

def afterBridge := removeTags afterHooks bridges

theorem bridge_count : afterBridge.length = 17 := by decide +kernel

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_bridge_suffice (p : TileRoutes afterBridge) (q : TileRoutes triples) : Target :=
  after_hooks_suffice (bridge_routes.remove p) q

end
end CubicHP.Ratio
