module

public import HP3D.SixChain

/-! Keep the initial ray and the final descending tail outside the reserved shell of all rows. Neither can meet the other. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

def boundary (w : ℕ) (r : Bool) : ℤ := if r then (w:ℤ) else -1

def shell (w n : ℕ) (f : Bool) := {v : Cell |
  -1 ≤ v 0 ∧ v 0 ≤ w ∧ 0 ≤ v 1 ∧
  0 ≤ Prism.sign f (v 2) ∧ Prism.sign f (v 2) < n}

variable {w n : ℕ} {r f : Bool} {v : Cell} {p q : Tip} {m : ℕ}

theorem entry_cost (w : ℕ) (f : Bool) : (entry w f).cost=2 := by
  simp [Tip.cost,entry,lengthX]

theorem entry_ray (e : v ∈ (entry w f).space) :
    v 0=outside w f ∧ 0 ≤ v 1 ∧ v 2=0 := by
  have g := Tip.bounds e
  simp [entry] at g
  omega

theorem apart (w n : ℕ) (f : Bool) : Disjoint (entry w f).space (shell w n f) := by
  apply Set.disjoint_left.mpr
  intro v h k
  obtain ⟨t,_⟩ := entry_ray h
  have e := k.1
  have b := k.2.1
  unfold outside at t
  split at t <;> omega

theorem initial (e : p.edge=boundary w (!f)) (d : p.z=0) : (entry w f).Close p := by
  right
  simp only [entry,outside,e,boundary,d]
  cases f <;> simp

theorem last_side (e : q.edge=boundary w r) (x : 0 ≤ q.x) (y : q.x < w) :
    q.side r := by
  cases r <;> simp [Tip.side,e,boundary] <;> omega

theorem escape (e : q.edge=boundary w r)
    (d : v ∈ q.exitSet r m) (s : v ∈ shell w n f) : v ∈ q.space := by
  have l := s.1
  have b := s.2.1
  rcases d with (g|g)|g
  · exact g
  · apply q.top
    simp only [segmentX,Tip.outward,Set.mem_ofPred_eq] at g
    simp only [Face.top,Set.mem_ofPred_eq]
    cases r <;> simp [boundary] at e g <;> omega
  have t := g.1
  cases r <;> simp [boundary,Tip.outward] at e t <;> omega

theorem exit_apart (e : q.edge=boundary w r) (z : q.z≠0)
    (s : q.space ⊆ shell w n f) :
    Disjoint (entry w f).space (q.exitSet r m) := by
  apply Set.disjoint_left.mpr
  intro v h d
  have t := entry_ray h
  rcases d with (g|g)|g
  · exact Set.disjoint_left.mp (apart ..) h (s g)
  · exact z (g.2.2.2.symm.trans t.2.2)
  have a := g.1
  cases f <;> cases r <;> simp [boundary,Tip.outward,outside] at a e t <;> omega

end Pads
end

end Tiles

end HP3D.Profile.Runs
