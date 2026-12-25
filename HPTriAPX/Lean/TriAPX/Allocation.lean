module
public import TriAPX.Roster

/-! Check roles only on the physical rows and columns of the clause.
This constructs both incidence and coverage for Plan.sound. -/
@[expose] public section
namespace TriAPX.Roster
open Finset
variable {w : Word} {v n p d : ℕ} {F : Formula v n} {L : Level w p} {P : Plan w}
  {X : Variables w v} {S : Stripe P} {i : Fin n} (B : Roster F L)

structure Trio (T : Station S) (x : F.Core) : Prop where
  left : B.AtColumn T.L (x,0)
  main : B.AtColumn T.A (x,1)
  right : B.AtColumn T.H (x,2)

def LiteralTrio (T : Station S) (x : Fin v) :=
  ∃ j : ↥F.live, j.val = x ∧ B.Trio T (.inl j)

structure Group {A Z : Station S} {q : ℤ} (G : Run A Z q) (i : Fin n) (b : Fin 2) : Prop where
  large : ∀ j, B.Trio (G.test j) (.inr (i,b,j))
  short : ∀ j, B.RowAt (G.check j).row (i,some (b,j))
  small : ∀ j, B.Trio (G.check j).test (.inr (i,b,j))

structure Allocated (H : ClausePlan P X (F i)) : Prop where
  main : B.RowAt H.row (i,none)
  first : B.LiteralTrio H.A (F i).first.index
  second : B.LiteralTrio H.B (F i).second.index
  third : B.LiteralTrio H.Z (F i).third.index
  ab : B.Group H.ab i 0
  bz : B.Group H.bz i 1

variable {B} {T : Station S} {x : F.Core} (h : F.Bounded d)

theorem Trio.uses (m : B.Trio T x) (own : ∀ j : Fin 3, i ∈ F.clients (x,j)) :
    T.Uses ((B.incidence P h).needs i) :=
  ⟨m.left.uses h (own 0),m.main.uses h (own 1),m.right.uses h (own 2)⟩

theorem LiteralTrio.uses {j : Fin v} (m : B.LiteralTrio T j) (a : j ∈ (F i).vars) :
    T.Uses ((B.incidence P h).needs i) := by
  obtain ⟨k,rfl,t⟩ := m
  exact t.uses h fun _ => mem_filter.mpr ⟨mem_univ i,a⟩

theorem Group.uses {A Z : Station S} {b : Fin 2} {q : ℤ} {G : Run A Z q} (m : B.Group G i b) :
    G.Uses ((B.incidence P h).needs i) := by
  intro j
  have own (a : Fin 3) : i ∈ F.clients (.inr (i,b,j),a) := mem_singleton_self i
  exact ⟨(m.large j).uses h own,(m.short j).uses h,(m.small j).uses h own⟩

theorem Allocated.uses {H : ClausePlan P X (F i)} (m : B.Allocated H) :
    H.Uses ((B.incidence P h).needs i) :=
  ⟨m.main.uses h,m.first.uses h (by simp [Clause.vars]),m.second.uses h (by simp [Clause.vars]),
    m.third.uses h (by simp [Clause.vars]),m.ab.uses h,m.bz.uses h⟩

/-- No density estimate, incidence list or coverage proof is required
from the caller. They follow from the level numbering and occurrence bound. -/
def layout (B : Roster F L) (size : n ≤ P.total)
    (K : ∀ i, ClausePlan P X (F i)) (m : ∀ i, B.Allocated (K i)) : P.Layout X F p d where
  level := L
  incidence := B.incidence P h
  size := size
  positive := h.1
  density := B.density
  clause := K
  uses i := (m i).uses h

include h in
theorem sound (B : Roster F L) (size : n ≤ P.total)
    (K : ∀ i, ClausePlan P X (F i)) (m : ∀ i, B.Allocated (K i)) (f : Fold w) :
    (failures F (P.decode X f)).card*p ≤ (41*deficit f*p+968*n)*d :=
  Plan.sound (B.layout h size K m) f

end TriAPX.Roster
