module
public import TriAPX.CellZone

/-! Compute the path through any cell of the positive drawing.
Even a cell with no test uses the common high/low decision. -/
@[expose] public section
namespace TriAPX.Patch
open Formula Dimensions Finset

namespace Dimensions.Cell
variable {P : Dimensions} (W : Cell P)

def straight : Detours :=
  ⟨W.c-P.port,W.c+P.port,W.mid,W.c,0,
    by have := P.terminal; omega,le_rfl,dvd_zero _,by have := P.terminal; omega⟩

def blank : W.Plug where
  path := W.straight.run
  start := W.straight.ends.1
  finish := W.straight.ends.2
  sites g := by
    have := W.heightPos
    have := W.near
    have t := W.straight.sites g
    simp only [straight] at t
    rw [abs_eq_max_neg]
    omega

theorem blankLen : W.blank.path.len = 2*P.port := by
  change W.c+P.port-(W.c-P.port)+0 = _
  ring

end Dimensions.Cell

namespace Single
variable (A : Single) (a : Assignment A.v) (r : A.P.Lane) (j : ℤ)

def window : A.P.Cell := ⟨r,j,decide (j ∈ A.raised a)⟩
def here (u : Request A.n) := (A.lane u).i = r.i ∧ A.cellAt a u = j
instance (u : Request A.n) : Decidable (A.here a r j u) := by unfold here; infer_instance

variable (u : Request A.n) (h : A.here a r j u)
include h

theorem heights :
    (A.window a r j).mid = A.altitude a u ∧ (A.window a r j).height = A.thick a u := by
  have t : (A.window a r j).high = !A.F.skip a u := by
    change decide (j ∈ A.raised a) = _
    rw [←h.2]
    simp [A.high_iff]
  unfold Cell.mid Cell.height
  rw [t]
  change (A.P.height r.i + (if (!A.F.skip a u) then A.P.lift r.i else 0)) = _ ∧ _
  unfold altitude thick
  rw [h.1]
  cases A.F.skip a u <;> simp

def occupied : (A.window a r j).Plug where
  path := A.testRun a u
  start := by
    rw [(A.testEnds a u).1,Cell.portAt,(A.heights a r j u h).1,h.2]
    rfl
  finish := by
    rw [(A.testEnds a u).2,Cell.portAt,(A.heights a r j u h).1,h.2]
    rfl
  sites := by
    intro z p
    obtain ⟨x,y,v,b⟩ := A.testBox a u p
    have e : (A.window a r j).c = A.cellAt a u*A.P.step := by rw [h.2]; rfl
    rw [(A.heights a r j u h).1,(A.heights a r j u h).2,e]
    refine ⟨x,y,v,?_⟩
    intro eq
    have := A.P.terminal
    rcases b eq with l|l
    · rw [l,(A.testEnds a u).1,abs_le]; simp only; omega
    rw [l,(A.testEnds a u).2,abs_le]; simp only; omega

omit h

theorem unique (e : ∃ u, A.here a r j u) :
    ∃! u, u ∈ univ ∧ A.here a r j u := by
  obtain ⟨w,p⟩ := e
  exact ⟨w,⟨mem_univ _,p⟩,fun _ g => A.cellUnique a (g.2.1.trans p.1.symm)
    (g.2.2.trans p.2.symm)⟩

def plug : (A.window a r j).Plug :=
  if p : ∃ u, A.here a r j u then
    A.occupied a r j (choose _ _ (A.unique a r j p)) (choose_property _ _ (A.unique a r j p))
  else (A.window a r j).blank

include h in
theorem plugAt : (A.plug a r j).path = A.testRun a u := by
  have e : ∃ u, A.here a r j u := ⟨u,h⟩
  have z := (choose_property _ _ (A.unique a r j e))
  have t := A.cellUnique a (z.1.trans h.1.symm) (z.2.trans h.2.symm)
  rw [plug,dite_eq_left e]
  exact congrArg (A.testRun a) t

end Single
end TriAPX.Patch
