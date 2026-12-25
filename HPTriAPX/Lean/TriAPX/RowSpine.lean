module
public import TriAPX.SpineTrace

/-! A single self-avoiding route from the first inner foot through
every turn and intervening leg to the last outer foot. -/
@[expose] public section
namespace TriAPX.Patch.Single
variable (A : Single) (a : Assignment A.v) {t : ℕ}

def weave : Spine (A.P.q+2) where
  nonempty := by omega
  piece i _ := A.P.turnPath i
  cut i _ _ := A.leg a (i-1)
  ends i g h := by
    have e := A.legEnds a (t := i-1) (by omega)
    rw [Nat.sub_add_cancel g] at e
    exact ⟨e.1.trans (A.P.turnEnds (t := i-1) (by omega)).2.symm,
      e.2.trans (A.P.turnEnds (t := i) (by omega)).1.symm⟩
  pieces _ _ h g _ m n := A.P.turnsApart (Nat.le_of_lt_succ h) (Nat.le_of_lt_succ g) m n
  cuts i j g h u v _ m n := by
    rcases lt_trichotomy i j with l|l|l
    · exact (A.legDisjoint a (t := i-1) (u := j-1) (by omega) (by omega) m n).elim
    · exact l
    exact (A.legDisjoint a (t := j-1) (u := i-1) (by omega) (by omega) n m).elim
  touch i j g h r _ m n := by
    rcases A.meetTurn a (t := i-1) (u := j) (by omega) (by omega) m n with ⟨e,p⟩|⟨e,p⟩
    · exact Or.inl ⟨by omega,p⟩
    exact Or.inr ⟨by omega,p⟩

def serpent := ((A.weave a).build (A.P.q+1) (by omega)).path

theorem serpentEnds :
    (A.serpent a).start = (A.P.innerFoot 0,-1) ∧
    (A.serpent a).finish = (A.P.outerFoot (A.P.q+1),-1) := by
  let p := (A.weave a).build (A.P.q+1) (by omega)
  exact ⟨p.start.trans (A.P.turnEnds (Nat.zero_le _)).1,
    p.finish.trans (A.P.turnEnds le_rfl).2⟩

theorem serpentParts {z : Site} (m : (A.serpent a).visits z) :
    (∃ t ≤ A.P.q+1, (A.P.turnPath t).visits z) ∨
    (∃ t ≤ A.P.q, (A.leg a t).visits z) := by
  rcases ((A.weave a).build (A.P.q+1) (by omega)).cover z m with
    ⟨i,_,h,k⟩|⟨i,_,_,h,k⟩
  · exact Or.inl ⟨i,h,k⟩
  exact Or.inr ⟨i-1,by omega,k⟩

def serpStart := A.rail.turnStart 0

theorem weaveClock (h : t < A.P.q+2) :
    A.serpStart+(A.weave a).clock t h = A.rail.turnStart t := by
  induction t with
  | zero => exact add_zero _
  | succ t ih =>
    rw [Spine.clock,← add_assoc,← add_assoc,ih]
    change A.rail.turnStart t+(A.P.turnPath t).len+(A.leg a t).len = _
    rw [A.rail.afterTurn,A.legLength,A.rail.afterLeg (by omega)]

theorem weaveLeg (h : t+1 < A.P.q+2) :
    A.serpStart+(A.weave a).between t h = A.rail.legTime t := by
  rw [Spine.between,← add_assoc,A.weaveClock]
  exact A.rail.afterTurn t

theorem serpentLen : A.serpStart+(A.serpent a).len = A.rail.legTime (A.P.q+1) := by
  rw [serpent,Spine.Part.len,← add_assoc,A.weaveClock]
  exact A.rail.afterTurn _

end TriAPX.Patch.Single
