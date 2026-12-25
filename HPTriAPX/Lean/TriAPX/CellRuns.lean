module
public import TriAPX.AssignedCells

/-! Separate all cell crossings, including blank cells and polar
connectors, and locate the beginning of the disk inside a crossing. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Formula Dimensions
variable (A : Single) (a : Assignment A.v) (r : A.P.Lane) (j : ℤ)

def cross := (A.plug a r j).run
def fee := (A.plug a r j).path.len-2*A.P.port

theorem crossEnds :
    (A.cross a r j).start = (j*A.P.step-Cell.half A.P,A.P.height r.i) ∧
    (A.cross a r j).finish = (j*A.P.step+Cell.half A.P,A.P.height r.i) :=
  (A.plug a r j).ends

theorem crossLength :
    (A.cross a r j).len = 2*Cell.half A.P+2*A.P.lift r.i + A.fee a r j :=
  (A.plug a r j).length

theorem free (h : ¬ ∃ u, A.here a r j u) : A.fee a r j = 0 := by
  rw [fee,plug,dite_eq_right h,Cell.blankLen,sub_self]

theorem charge {u : Request A.n} (h : A.here a r j u) :
    A.fee a r j = Lane.excess A.P (C := A.C) (A.testDisk u) := by
  rw [fee,A.plugAt a r j u h,(A.testSame a u).2.2]
  rfl

theorem crossAt {u : Request A.n} (h : A.here a r j u) {t : ℤ} (l : 0 ≤ t)
    (v : t ≤ (A.C.text (A.testDisk u)).s) :
    (A.cross a r j).atTime (Cell.half A.P-A.P.port+A.P.lift r.i+t) =
      (A.testRun a u).atTime t := by
  have d : t ≤ (A.plug a r j).path.len := by
    rw [A.plugAt a r j u h,(A.testSame a u).2.2]
    exact v
  have k := (A.plug a r j).middle l d
  rw [A.plugAt a r j u h] at k
  exact k

variable {r j} {z : Site}

theorem crossSites (m : (A.cross a r j).visits z) :
    4*|z.1-j*A.P.step| ≤ A.P.step ∧ A.P.height r.i ≤ z.2 ∧
    (|z.1-j*A.P.step| = Cell.half A.P → z.2 = A.P.height r.i) := by
  have p := (A.plug a r j).zone m
  exact ⟨((A.window a r j).range p).1,p.2.2.1,p.2.1⟩

theorem crossSupply (m : (A.cross a r j).visits z) (i : Fin A.P.N) :
    ¬(A.supplyRun a i).visits z := by
  obtain ⟨x,_,y⟩ := (A.window a r j).range ((A.plug a r j).zone m)
  split at y
  · rename_i h
    exact A.clearHigh a i (j := j) (of_decide_eq_true h) x y
  exact A.clearLow a i y

theorem crossAbove {s : A.P.Lane} (lt : r.i < s.i) {v : Site}
    (x : z.1 = v.1) (m : (A.cross a r j).visits z) (n : (A.cross a s j).visits v) :
    v.2 < z.2 := by
  have q := (A.plug a r j).zone m
  unfold Cell.holds at q
  rw [x] at q
  exact (A.window a r j).lower (V := A.window a s j) lt rfl q ((A.plug a s j).zone n)

theorem crossDisjoint {s : A.P.Lane} {k : ℤ} (ne : r.i ≠ s.i ∨ j ≠ k)
    (m : (A.cross a r j).visits z) (n : (A.cross a s k).visits z) : False := by
  have eq := A.P.singleCell (A.crossSites a m).1 (A.crossSites a n).1
  subst k
  rcases lt_or_gt_of_ne (ne.resolve_right (not_not.mpr rfl)) with h|h
  · exact (A.crossAbove a h rfl m n).false
  exact (A.crossAbove a h rfl n m).false

end TriAPX.Patch.Single
