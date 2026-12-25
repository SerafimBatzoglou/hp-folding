module
public import TriAPX.SupplyPrefix

/-! Extend the prefix through the next marker and its disk.
The new disk lies below the terminal line except at its ports. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Dimensions
variable {A : Single} {a : Assignment A.v} {z : Site}

namespace Prefix
variable (i : Fin A.P.N) (B : A.Prefix a i)

theorem reach : B.path.Meets (A.P.toGate i).path := by
  apply B.attach (A.P.toGate i).start
  intro p m
  have u := (A.P.toGate i).sites m
  exact ⟨u.1,(A.P.toGateSites i m).1,fun e => u.2.2 (Or.inl e)⟩

def across := B.path.append _ (B.reach i)

theorem atLeft : (B.across i).finish = (A.P.gate i-A.P.port,-A.P.T) := by
  rw [across,Route.append_finish,(A.P.toGate i).finish]

theorem acrossLen : (B.across i).len = A.rail.enter i := by
  change B.path.len+(A.P.toGate i).path.len = _
  rw [B.len,A.rail.atGate]

theorem acrossSites (m : (B.across i).visits z) :
    (0 < z.1 ∧ z.1 ≤ A.P.gate i-A.P.port ∧ -A.P.T ≤ z.2 ∧ z.2 ≤ -1) ∨
    (z.2 < -A.P.T ∧ ∃ j : Fin A.P.N, j.val < i.val ∧ (A.supplyRun a j).visits z) := by
  rw [across,Route.append_visits] at m
  rcases m with h|h
  · rcases B.sites h with ⟨l,r,t⟩|u
    · exact Or.inl ⟨l,r.trans (A.P.gateOrder i.isLt).1.le,t⟩
    exact Or.inr u
  have v := (A.P.toGate i).sites h
  exact Or.inl ⟨(A.P.dockBounds i.isLt.le).1.trans_le v.1,v.2.1,A.P.toGateSites i h⟩

theorem meetsGate : (B.across i).Meets (A.supplyRun a i) where
  edge := (B.atLeft i).trans (A.supplyEnds a i).1.symm
  overlap z m n := by
    rcases B.acrossSites i m with ⟨_,x,y,_⟩|⟨_,j,l,p⟩
    · have g := (A.supplyBox a i n).2.2
      have e := g.2 (le_antisymm g.1 y)
      rw [B.atLeft i]
      rw [(A.supplyEnds a i).1,(A.supplyEnds a i).2.1] at e
      rcases e with q|q
      · exact q
      rw [q] at x
      simp only at x
      have := A.P.terminal
      omega
    exact (A.gateDisjoint a j (Fin.ne_of_val_ne l.ne) p n).elim

theorem nextSites (m : ((B.across i).append _ (B.meetsGate i)).visits z) :
    A.priorSite a (i.val+1) z := by
  have w := (A.P.gateOrder i.isLt).2
  rw [Route.append_visits] at m
  rcases m with h|h
  · rcases B.acrossSites i h with ⟨l,r,t⟩|⟨y,j,u,p⟩
    · exact Or.inl ⟨l,r.trans w.le,t⟩
    exact Or.inr ⟨y,j,by omega,p⟩
  have g := (A.supplyBox a i h).2.2
  rcases lt_or_eq_of_le g.1 with y|y
  · exact Or.inr ⟨y,i,Nat.lt_succ_self _,h⟩
  have q := g.2 y
  rw [(A.supplyEnds a i).1,(A.supplyEnds a i).2.1] at q
  have p := (A.P.dockBounds i.isLt.le).1.trans (A.P.gateOrder i.isLt).1
  have := A.P.threshold
  left
  rw [dock] at w ⊢
  rcases q with rfl|rfl <;> simp only <;> omega

end Prefix
end TriAPX.Patch.Single
