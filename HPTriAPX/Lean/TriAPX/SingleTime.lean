module
public import TriAPX.HostTime

/-! Specialization to the physical catalog shared by the decision word
and every weighted APX batch. The unique physical level has a direct
integer index for each disk. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch

def order (A : Single) : Numbering A.C.Id where
  n := Fintype.card A.F.DiskId
  idx := {
    toFun := fun i => i.2
    invFun := fun j => ⟨A.level,j⟩
    left_inv := by
      rintro ⟨i,j⟩
      have e : i = A.level := Subsingleton.elim (α := Fin 1) _ _
      subst i
      rfl
    right_inv := fun _ => rfl }

variable {U R : Type} (k : U → R) (x : U → Tape) (A : U → Single)

structure Clock : Prop where
  frames : Scan.Frames k x (fun u => (A u).P.frameScale)
  patch : Scan k x (fun u => (A u).rail.J.M.table)
  anchors : Scan k x (fun u => (A u).rail.J.text)
  disks : Scan.Occurrences k x (fun u => (A u).C) (fun u => (A u).U.layout)
    (fun u => order (A u))

variable {k x A}

theorem Clock.write (h : Clock k x A) :
    Fast k x (fun u => binary (Binary.bits (A u).word)) :=
  (Scan.host (fun u => (A u).P.frameScale) (fun u => (A u).rail.J.T)
    (fun u => (A u).C) (fun u => (A u).U.layout) (fun u => (A u).U.valid)
    h.frames h.patch h.anchors h.disks).write

def single (I : Decision.Input) :=
  Source.Ternary.gap.host I.F I.live I.sorted

theorem wordTime {f : U → Word} {t : U → Tape}
    (h : Fast (fun _ => ()) t (fun u => binary (Binary.bits (f u)))) :
    Poly t (binary ∘ Binary.bits) f :=
  Fast.poly (b := binary ∘ Binary.bits) (f := f) () h

theorem Clock.poly {f : U → Single} {t : U → Tape} (h : Clock (fun _ => ()) t f) :
    Poly t (binary ∘ Binary.bits) (fun u => (f u).word) :=
  wordTime (f := fun u => (f u).word) h.write

theorem decision (t : Clock (fun _ => ()) Decision.Input.tape single) :
    Decision.FixedGapHard := by
  apply Decision.of_word_time
  have e : Decision.Input.word = fun i => (single i).word := rfl
  rw [e]
  exact t.poly

end TriAPX.Program
