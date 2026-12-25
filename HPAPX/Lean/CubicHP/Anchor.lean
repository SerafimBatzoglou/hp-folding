module

public import CubicHP.Step

/-! An exact adjacent pair of programmed triples determines a
    transit in the word. Both ends use absolute middle indices. -/
@[expose] public section
namespace CubicHP.Spell
open Fold
variable {g m n a b q : ℕ} {ss : List Strand} {s : Strand}
  {f : Fold (word g m ss)} {i j : Idx (word g m ss)}

theorem Occurs.event (x : Occurs i n s a) (y : Occurs j n s b)
    (step : b = a+1) (gate : s.gates[a]? = some q) :
    ∃ e : Event g m ss, e.q = q ∧ e.left.val = i.val+1 ∧ e.right.val+1 = j.val := by
  obtain ⟨pre,post,l,r,d,rfl,rfl⟩ := x
  rw [d.gates,List.getElem?_append_right le_rfl,Nat.sub_self] at gate
  cases r with
  | nil => simp at gate
  | cons k r =>
    obtain rfl := Option.some.inj gate
    let e : Event g m ss := ⟨pre,s,post,l,k,r,d.strand,d.gates⟩
    obtain ⟨v,ev,_⟩ := e.right_level.middle
    have occ : Occurs v pre.length s b :=
      ⟨pre,post,l++[k],r,⟨d.strand,e.right_level.gates,ev.trans e.right_level.index⟩,
        rfl,by rw [step,List.length_append]; rfl⟩
    refine ⟨e,rfl,?_,ev.symm.trans (congrArg Fin.val (occ.det y))⟩
    rw [d.index]
    rfl

def outTip {w : Word} (f : Fold w) (i : Idx w) := f.pos i + axisAt f i
def inTip {w : Word} (f : Fold w) (i : Idx w) := f.pos i + -axisAt f i

theorem Occurs.transit (x : Occurs i n s a) (y : Occurs j n s b)
    (step : b = a+1) (gate : s.gates[a]? = some q) (c : f.Ready 53 (f.pos j)) :
    Transit f (outTip f i) q (inTip f j) := by
  obtain ⟨e,rfl,h,l⟩ := x.event y step gate
  have := x.coord
  have := y.coord
  refine ⟨e,rfl,e.left,e.right,.inl ⟨rfl,rfl⟩,?_,?_⟩
  · have eq : f.hi (i.val-2) = f.pos e.left := f.pt_eq (by omega)
    rw [f.hi_mid,f.pt_eq (i := i) (by omega)] at eq
    exact eq.symm
  · have eq : f.lo (j.val-2) = f.pos e.right := f.pt_eq (by omega)
    rw [(y.pose c).lo_mid,f.pt_eq (i := j) (by omega)] at eq
    exact eq.symm

end CubicHP.Spell
