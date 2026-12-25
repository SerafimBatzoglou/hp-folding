module
public import TriAPX.SupplyTimes

/-! Invariant after each gate. Above the terminal line the prefix
is bounded on the right by the last terminal. Below it the prefix
is contained in the earlier disks, which may extend farther right. -/
@[expose] public section
namespace TriAPX

namespace Route
variable {X Y : Route} {s : ℤ} {p : Site}

def Shows (X : Route) (s : ℤ) (p : Site) := 0 ≤ s ∧ s ≤ X.len ∧ X.atTime s = p

theorem Shows.keep (m : X.Shows s p) (h : X.Meets Y) : (X.append Y h).Shows s p :=
  ⟨m.1,m.2.1.trans (le_add_of_nonneg_right Y.nonneg),
    (X.earlier Y h m.2.1).trans m.2.2⟩

theorem Shows.add (m : Y.Shows s p) (h : X.Meets Y) : (X.append Y h).Shows (X.len+s) p :=
  ⟨add_nonneg X.nonneg m.1,add_le_add le_rfl m.2.1,(X.later Y h m.1).trans m.2.2⟩

theorem Shows.atOffset {t : ℤ} (m : Y.Shows (s-t) p) (h : X.Meets Y) (d : X.len = t) :
    (X.append Y h).Shows s p := by
  have q := m.add h
  rwa [d,add_sub_cancel] at q

end Route

namespace Patch.Single
open Dimensions
variable (A : Single) (a : Assignment A.v)

def priorSite (i : ℕ) (z : Site) :=
  (0 < z.1 ∧ z.1 ≤ A.P.dock i ∧ -A.P.T ≤ z.2 ∧ z.2 ≤ -1) ∨
  (z.2 < -A.P.T ∧ ∃ j : Fin A.P.N, j.val < i ∧ (A.supplyRun a j).visits z)

structure Prefix (i : ℕ) where
  path : Route
  start : path.start = (c 0 A.P.k,-1)
  finish : path.finish = (A.P.dock i,-A.P.T)
  len : path.len = A.rail.dockTime i
  sites : ∀ {z}, path.visits z → A.priorSite a i z
  marker : ∀ j : Fin A.P.N, j.val < i → ∀ s : ℤ, 0 ≤ s →
    s ≤ Strip.steps (markLabel A.P.count true j) →
    path.Shows (A.rail.supplyTime j+s) (A.P.markAt true false j s)
  gate : ∀ j : Fin A.P.N, j.val < i → ∀ s : ℤ, 0 ≤ s → s ≤ (A.supplyRun a j).len →
    path.Shows (A.rail.enter j+s) ((A.supplyRun a j).atTime s)

def slitDown : A.Prefix a 0 where
  path := (A.P.climb (c 0 A.P.k)).reverse
  start := by rw [Route.reverse_start,(A.P.climbEnds _).2]
  finish := by rw [Route.reverse_finish,(A.P.climbEnds _).1,dock]
  len := A.rail.firstDock.symm
  sites m := by
    rw [Route.reverse_visits] at m
    have u := A.P.climbSites m
    exact Or.inl ⟨A.P.slitPos.1.trans_eq u.1.symm,u.1.le,u.2⟩
  marker _ h := absurd h (by omega)
  gate _ h := absurd h (by omega)

namespace Prefix
variable {A a} {i : ℕ} (B : A.Prefix a i)

theorem attach {r : Route} (e : r.start = (A.P.dock i,-A.P.T))
    (g : ∀ {z : Site}, r.visits z →
      A.P.dock i ≤ z.1 ∧ -A.P.T ≤ z.2 ∧ (z.1 = A.P.dock i → z.2 = -A.P.T)) :
    B.path.Meets r where
  edge := B.finish.trans e.symm
  overlap z m n := by
    obtain ⟨l,u,t⟩ := g n
    rw [B.finish]
    rcases B.sites m with ⟨_,w,_⟩|⟨y,_⟩
    · exact Prod.ext (le_antisymm w l) (t (le_antisymm w l))
    exact (y.not_ge u).elim

end Prefix
end Patch.Single
end TriAPX
