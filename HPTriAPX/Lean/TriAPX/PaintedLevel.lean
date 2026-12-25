module
public import TriAPX.LocalPalette

/-! Equal physical marker lengths imply equal paint. Restricting
the global list then yields a separate periodic list on each level. -/
@[expose] public section
namespace TriAPX.Level
variable {w : Word} {q : ℕ} (L : Level w q) (C : Coloring L.n)

def Painted := ∀ i j, ∀ x ∈ (L.item i).rootsOf, ∀ y ∈ (L.item j).rootsOf,
  (block w x).card = (block w y).card → C.paint i.val = C.paint j.val

def slice (h : L.Painted C) (j : Fin C.t) : L.Slice C.p where
  localList := {
    n := (C.members j).card
    item i := L.item (C.index j i)
    ordered a b l := L.ordered _ _ (C.increasing j l)
    reserved := by
      intro i t a m e
      rcases L.reserved (C.index j i) t a m e with g|⟨b,ne,g⟩
      · exact Or.inl g
      have u := (L.item (C.index j i)).mem_rootsOf.mpr ⟨t,Or.inl rfl⟩
      have v := (C.equal (h _ b _ u a g e)).1
      obtain ⟨k,rfl⟩ := C.covers (v.symm.trans (C.owner j i))
      exact Or.inr ⟨k,fun eq => ne (congrArg (C.index j) eq),g⟩
    period a b l x u y v e :=
      C.repeatAt l (h (C.index j a) (C.index j b) x u y v e) }
  slot := C.index j
  same _ := rfl

end TriAPX.Level
