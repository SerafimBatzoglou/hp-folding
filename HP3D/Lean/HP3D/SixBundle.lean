module

public import HP3D.SixTicket

/-! Collect all requests along a single row before assigning any shift. Preserve their two generator counts and realize their summed payment in every assignment. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns
noncomputable section
namespace FaceRows

def along (x : ℤ) (f : ℤ → Gaps → ℕ) : Line → ℕ
  | .last _ => 0
  | .cons c w l => f (x+c.n-1) w + along (x+c.n) f l

def served (gate : ℤ → Bool) (p : Gaps → ℕ) (x : ℤ) (w : Gaps) :=
  if gate x then p w else 0

def restored : Line → ℕ
  | .last _ => 0
  | .cons _ w l => bonds w + restored l

def regular : Line → Prop
  | .last _ => True
  | .cons c w l => Proper c w l.first ∧ regular l

variable {ι : Type} {t : Sample} {F : FaceRows ι t} {s : ℕ}
  {i : ι} {x : ℤ} {l : Line} {gate : ℤ → Bool} {v : Tickets ι s}

def Result (F : FaceRows ι t) (i : ι) (l : Line) (x : ℤ) (v : Tickets ι s) :=
  ∀ (a : ι → Fin s) (D : Finset Site), Full (F.free a) D →
    let y := x + (a i).val
    let z := F.level i
    ∃ u : ℕ, (u:ℝ) = cash v a ∧
      Built l.word (Line.box (F.permit a i) y z l) (pt y l.first.first z)
        (pt (y+l.len-1) l.final.last z) l.cost (Line.kept y z l) D (restored l+u)

def Bundle (F : FaceRows ι t) (i : ι) (l : Line) (x : ℤ) (gate : ℤ → Bool) (v : Tickets ι s) :=
  (∀ j ∈ v, Addressed t j) ∧ weight v = along x (served gate countRun) l ∧
    along x (served gate countHH) l ≤ hhCount v ∧ F.Result i l x v

theorem grow {c : Chunk} {w : Gaps} {b : Tickets ι s}
    (j : ∀ (a : ι → Fin s) D, Full (F.free a) D → ∃ u : ℕ, (u:ℝ) = cash b a ∧
      F.PathAt a i D (x+c.n-1+(a i).val) c w l.first u)
    (tail : F.Result i l (x+c.n) v) : F.Result i (.cons c w l) x (b++v) := by
  intro a D f
  obtain ⟨n,e,h⟩ := j a D f
  obtain ⟨m,t,d⟩ := tail a D f
  let y := x+(a i).val
  rw [show x+c.n+(a i).val=y+c.n by unfold y; omega] at d
  unfold PathAt Line.Fits at h
  rw [show x+c.n-1+(a i).val=y+c.n-1 by unfold y; omega,sub_add_cancel] at h
  have r := ((keep (c.placed y _) D).join h (fun _ => Line.left_touch (s:=l))).join
    d (fun _ => Line.right_touch)
  refine ⟨n+m,by simp [cash,e,t],?_⟩
  dsimp only [Line.word,Line.box,Line.first,Line.final,Line.kept,Line.len,Line.cost,restored]
  rw [Nat.cast_add,← add_assoc (x+(a i).val),show bonds w+restored l+(n+m)=
    (w.length-positives w+n)+(restored l+m) by unfold bonds; omega]
  simpa only [Finset.union_empty,zero_add] using! r

end FaceRows
end

end Tiles

end HP3D.Profile.Runs
