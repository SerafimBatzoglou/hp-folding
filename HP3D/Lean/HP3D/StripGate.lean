module

public import HP3D.StripThread

/-! One bridge may need several insertions. Pass the right-hand account to the new last layer and leave the rest of the old bridge available for another cut. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense

def rightFee (j : ℕ) := receive upper (entry j).panel

structure Gate (c : Call) (j : ℕ) : Prop where
  legal : c.panel.legal (entry j).panel c.exit
  cost : c.v ≤ c.panel.across (entry j).panel + plainCost c.exit
  split : ∀ p i, c.v ≤ c.panel.across (row p i) + rightFee j + plainCost c.exit

variable {c : Call} {j : ℕ}

theorem Gate.old (a : entry c.i ∈ allRows) (b : entry j ∈ allRows)
    (e : c.panel.legal (entry j).panel c.exit)
    (v : c.v ≤ c.panel.across (entry j).panel + plainCost c.exit) : Gate c j := by
  refine ⟨e,v,fun p i => ?_⟩
  have u : splitTest (entry j).panel := List.all_eq_true.mp split_cert _ b
  have y := split_contact upper c.panel (entry j).panel (Bool.and_eq_true_iff.mp u).1
  have z : send envelope upper c.panel ≤ c.panel.across (row p i) := (charges a p i).1
  unfold rightFee
  omega

theorem Gate.last (e : Gate c j) (b : entry j ∈ allRows)
    (r : ℕ) (f : Flags) (h : f ≠ []) :
    Gate (block (!(decide (c.panel.y ≠ 0))) r f (rightFee j + plainCost f) h) j := by
  let p := !(decide (c.panel.y ≠ 0))
  constructor
  · change (row p r).legal (entry j).panel f
    have u := e.legal.1
    rw [Panel.legal,(facts p r).2.2.1]
    unfold p
    by_cases a : c.panel.y=0
    · have y : (entry j).panel.x=0 := by unfold Bend.allowed at u; omega
      simp [a,h,y,Bend.allowed]
    have y : 2 ≤ (entry j).panel.x ∧ (entry j).panel.x ≤ 3 := by
      unfold Bend.allowed at u
      omega
    simp [a,h,Bend.allowed]
    omega
  · exact Nat.add_le_add_right (charges b p r).2 _
  exact fun _ _ => by
    change rightFee j + plainCost f ≤ _ + rightFee j + plainCost f
    omega

def revise (c : Call) (f : Flags) (v : ℕ) (h : f≠[]) : Call :=
  ⟨c.i,c.inside,f,c.u,v,c.offered,h⟩

def initial (f : Flags) := f ++ [false,false]

theorem many (f : Flags) : 2 ≤ (initial f).length := by simp [initial]

theorem begins (c : Call) (i : ℕ) (f : Flags) :
    c.panel.legal (row (decide (c.panel.y ≠ 0)) i) (initial f) := by
  have u := c.sides
  unfold facing at u
  have k := many f
  have g : initial f ≠ [] := by intro e; simp [e] at k
  have t : initial f ≠ [false] := by intro e; simp [e] at k
  refine ⟨?_,g,fun _ => t⟩
  rw [(facts ..).2.1]
  by_cases a : c.panel.y=0 <;> simp [a,Bend.allowed]
  omega

theorem plain_bound (f : Flags) : plainCost f ≤ f.length := by
  unfold plainCost
  split <;> omega

theorem recovered (f g : Flags) :
    plainCost (f++false::g)+1 ≤ plainCost (initial f)+plainCost (false::g) := by
  simp [initial,plainCost]
  have a := List.count_le_length (a:=true) (l:=f)
  have b := List.count_le_length (a:=true) (l:=g)
  split_ifs <;> omega

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
