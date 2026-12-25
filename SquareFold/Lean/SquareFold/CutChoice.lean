module

public import SquareFold.CutHistory
public import SquareFold.JointPrice

/-! Closure of the comparison class under the actual word orientations
and the paid-score tie rule. -/
@[expose] public section
namespace SquareFold
open SquareHP Drawing Sweep SquareFold.Units

variable {w : Word}

theorem Sweep.Thin.backwards {f : Fold w} {K : ℕ} (u : Thin f.pos K) :
    Thin (Drawing.backwards f).pos K := by
  intro y
  obtain ⟨s,b,h⟩ := u y
  let flip (i : Idx w) : Idx w :=
    if l : 0 < i.val then ⟨w.length-i.val,by omega⟩ else i
  refine ⟨s.image flip,Finset.card_image_le.trans b,?_⟩
  intro i j e out
  have r : j.rev.val+1=i.rev.val := by rw [Fin.val_rev,Fin.val_rev]; omega
  have no : i.rev ∉ s := by
    intro v
    apply out
    refine Finset.mem_image.mpr ⟨i.rev,v,?_⟩
    apply Fin.ext
    simp only [flip,dite_eq_left (by omega : 0 < i.rev.val)]
    rw [Fin.val_rev]
    omega
  exact (h j.rev i.rev r no).symm

namespace Slim

def blank (w : Word) : Slim w :=
  ⟨line w,fun _ => ⟨∅,by simp,fun _ _ _ _ => Iff.rfl⟩⟩

def restore (rev : Bool) (f : Slim w) : Slim w :=
  ⟨restoreWalk rev f,by
    cases rev
    · exact f.property
    exact f.property.backwards⟩

theorem restore_paid (rev : Bool) (f : Slim w) (t : Finset (Idx w)) :
    paid (restore rev f) t = paid f (readSites rev t) := Drawing.restore_paid rev _ _

def select (c : ℕ) (f g : Slim w) : Slim w :=
  ⟨selectFold c f g,by unfold selectFold; split; exact g.property; exact f.property⟩

theorem select_paid (c : ℕ) (f g : Slim w) :
    paid (select c f g) (selected w c) =
      max (paid f (selected w c)) (paid g (selected w c)) := Units.select_paid _ _ _

def score (c : ℕ) (f : Slim w) := max 2 (paid f (selected w c) : ℤ)

theorem select_score (c : ℕ) (f g : Slim w) :
    score c (select c f g) = max (score c f) (score c g) := Units.select_score c f.val g.val

end Slim
end SquareFold
