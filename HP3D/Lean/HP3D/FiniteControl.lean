module

public import NPComplete.CookLevin.TM0
public import Mathlib.Data.Fintype.Sets

/-! Restrict a finite-support machine to a finite state type without changing
the tape or the exact number of steps. -/
@[expose] public section
namespace HP3D.Control
open NPComplete.CookLevin Turing.TM0
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_succ)

variable (m : TM0ComputableAux Bool)

abbrev State := {q : m.Λ // q ∈ m.S}

instance initial : Inhabited (State m) := ⟨⟨default,m.supports.1⟩⟩

def finite : Machine (Option Bool) (State m) := fun q a =>
  (m.M q.val a).map fun r => (if h : r.1 ∈ m.S then ⟨r.1,h⟩ else default, r.2)

def project (c : Cfg (Option Bool) (State m)) : Cfg (Option Bool) m.Λ :=
  ⟨c.q.val,c.Tape⟩

theorem one (c : Cfg (Option Bool) (State m)) :
    (step (finite m) c).map (project m) = step m.M (project m c) := by
  obtain ⟨q,T⟩ := c
  simp only [project,step,finite]
  cases h : m.M q.val T.head with
  | none => rfl
  | some r =>
    obtain ⟨q',s⟩ := r
    have mem : q' ∈ m.S := m.supports.2 h q.property
    simp only [Option.map_some,dite_eq_left mem,project]

theorem many {a : Cfg (Option Bool) (State m)} {b : Cfg (Option Bool) m.Λ} {t : ℕ}
    (h : StepsTo (step m.M) (project m a) b t) :
    ∃ c, StepsTo (step (finite m)) a c t ∧ project m c = b := by
  induction t generalizing b with
  | zero => exact ⟨a,rfl,Option.some.inj h⟩
  | succ t ih =>
    obtain ⟨v,hv,last⟩ := NPComplete.CookLevin.TM1to0.stepsTo_succ_iff.mp h
    obtain ⟨u,hu,rfl⟩ := ih hv
    rw [← one] at last
    obtain ⟨c,hc,eq⟩ := Option.map_eq_some_iff.mp last
    exact ⟨c,stepsTo_succ _ hu hc,eq⟩

theorem halt {i o : List (Option Bool)} {k : ℕ} (h : MachineOutputsInTime m.M i o k) :
    MachineOutputsInTime (finite m) i o k := by
  obtain ⟨q,t,le,run,stop⟩ := h
  obtain ⟨⟨r,T⟩,steps,eq⟩ := many m (a:=init i) run
  change (Cfg.mk r.val T) = _ at eq
  cases eq
  refine ⟨r,t,le,steps,?_⟩
  rw [← Option.map_eq_none_iff (f:=project m),one]
  exact stop

noncomputable def bundle {Q : Type} [Fintype Q] [Inhabited Q]
    (m : Machine (Option Bool) Q) : TM0ComputableAux Bool where
  Λ := Q
  ΛDecidableEq := Classical.typeDecidableEq _
  M := m
  S := Finset.univ
  supports := by simpa only [Finset.coe_univ] using univ_supports m

end HP3D.Control
