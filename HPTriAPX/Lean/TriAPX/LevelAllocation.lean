module
public import TriAPX.MakeClause

/-! Trace every clause station back to the appropriate disk and
anchor roles of its own level, including on the 46 short rows. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Listing.Times
open Formula
variable {v n : ℕ} {P : Dimensions} {F : Formula v n} {I : P.anchors.Insert}
    {C : P.D.Catalog} {B : P.Listing F C} {U : I.Disks C}
    {disk : Fin P.N → C.Id} {var : Fin v → Fin P.N}
    (h : B.Times U disk var) (Y : U.FloorData P.n P.M P.m P.T P.q) (G : P.Supply U disk)

include h in
theorem column (a : F.ColumnId) :
    (B.roles U).AtColumn (G.unit Y (B.pos a)) a := by
  constructor
  · change U.item (disk (B.pos a)) = U.item (B.idOf (.inl a))
    rw [h.gates]
  exact B.toPart.supplyRole (L := U.allDisks.series.level B.level) B.slot a

theorem trio (i : Fin n) (t : Test) :
    (B.roles U).Trio (h.station Y G i t) (F.center i t) :=
  ⟨h.column Y G (F.center i t,0),h.column Y G (F.center i t,1),h.column Y G (F.center i t,2)⟩

theorem live (i : Fin n) (a : Fin 3) :
    (B.roles U).LiteralTrio (h.station Y G i (.inl a)) ((F i).atLit a).index :=
  ⟨F.rootVar i a,rfl,h.trio Y G i (.inl a)⟩

theorem mainRow (i : Fin n) :
    (B.roles U).RowAt ((h.row i).stripe Y) (i,none) := by
  apply B.toPart.rowAt (L := U.allDisks.series.level B.level) B.slot (i,none) rfl rfl
  intro j
  exact ⟨.inl ((B.atTest i).symm j),rfl⟩

theorem shortRow (i : Fin n) (t : Advance) :
    (B.roles U).RowAt (h.verify Y G i t).row (i,some t) := by
  apply B.toPart.rowAt (L := U.allDisks.series.level B.level) B.slot (i,some t) rfl rfl
  intro _
  exact ⟨.inr t,rfl⟩

theorem group (i : Fin n) (b : Fin 2) (p : ℤ) (eq : 200000*(b.val : ℤ)*P.M = p) :
    (B.roles U).Group (h.run Y G i b p eq) i b where
  large j := h.trio Y G i (.inr (b,j))
  short j := h.shortRow Y G i (b,j)
  small j := ⟨h.column Y G (.inr (i,b,j),0),h.column Y G (.inr (i,b,j),1),
    h.column Y G (.inr (i,b,j),2)⟩

theorem allocated (i : Fin n) : (B.roles U).Allocated (h.clause Y G i) :=
  ⟨h.mainRow Y i,h.live Y G i 0,h.live Y G i 1,h.live Y G i 2,
   h.group Y G i 0 _ (phaseZero P.M),h.group Y G i 1 _ (phaseOne P.M)⟩

end TriAPX.Patch.Dimensions.Listing.Times
