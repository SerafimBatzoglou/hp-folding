module

public import SquareHP.BridgeJog

/-! The jogs and both adjacent horizontal portions stay exactly
    in the reserved bands, even at their four corners. -/
@[expose] public section
namespace SquareHP.Draw.Board

def bridgeSites (B : Board) (i : ℕ) :=
  jogSites (200*B.Z) (B.S-200*B.Z) B.jog (B.S-B.jog)
    (if i = 9 then B.edge9 else B.edge15) (if i = 9 then B.mid9 else B.mid15)

def bridgeCost (B : Board) (i : ℕ) :=
  (B.S-400*B.Z+2*(if i = 9 then 25*B.Z else 75*B.Z)).toNat

variable {B : Board} (g : B.Good) {i : ℕ} {p : Site}
include g

theorem Good.jog_order :
    200*B.Z < B.jog ∧ B.jog < B.S-B.jog ∧ B.S-B.jog < B.S-200*B.Z := by
  have := g.wide
  have := g.size
  unfold jog
  omega

theorem Good.jog9 (a : B.bridgeSites 9 p) : B.Within 9 p := by
  have v := g.jog_order
  have z := g.size
  change jogSites _ _ _ _ B.edge9 B.mid9 p at a
  obtain ⟨x,y,h,t,u⟩ := jog_room v.1 v.2.1 v.2.2 a
  have r : B.mid9 ≤ p.2 ∧ p.2 ≤ B.edge9 := by unfold Between mid9 at h; unfold mid9; omega
  have l : B.base9 p.1 ≤ p.2 := by unfold base9; split <;> omega
  have k : p.2 ≤ B.cap9 p.1 := by unfold cap9; split <;> omega
  exact ⟨x,y,(g.fences p.1).1.trans_le r.1,by rw [tag,ite_eq_right l.not_gt,ite_eq_left k]⟩

theorem Good.jog15 (a : B.bridgeSites 15 p) : B.Within 15 p := by
  have v := g.jog_order
  have z := g.size
  change jogSites _ _ _ _ B.edge15 B.mid15 p at a
  obtain ⟨x,y,h,t,u⟩ := jog_room v.1 v.2.1 v.2.2 a
  have r : B.edge15 ≤ p.2 ∧ p.2 ≤ B.mid15 := by unfold Between mid15 at h; unfold mid15; omega
  have l : B.base15 p.1 ≤ p.2 := by unfold base15; split <;> omega
  have k : p.2 ≤ B.cap15 p.1 := by unfold cap15; split <;> omega
  have := g.fences p.1
  exact ⟨x,y,by omega,by unfold tag; split_ifs <;> omega⟩

theorem Good.bridge (h : i = 9 ∨ i = 15) :
    Run (B.west i 0) (B.east i 0) (B.bridgeCost i+1) (B.bridgeSites i) ∧
      ∀ p, B.bridgeSites i p → B.Within i p := by
  have v := g.jog_order
  have := g.size
  have := g.wide
  rcases h with rfl|rfl
  · refine ⟨?_,fun _ => g.jog9⟩
    have a := jog_run v.1 v.2.1 v.2.2 B.edge9 B.mid9
    norm_num [west,east,eastPort,axis,inset,bridgeCost,bridgeSites,mid9,edge9] at a ⊢
    convert a using 2 <;> omega
  refine ⟨?_,fun _ => g.jog15⟩
  have a := jog_run v.1 v.2.1 v.2.2 B.edge15 B.mid15
  norm_num [west,east,eastPort,axis,inset,bridgeCost,bridgeSites,mid15,edge15] at a ⊢
  convert a using 2 <;> omega

end SquareHP.Draw.Board
