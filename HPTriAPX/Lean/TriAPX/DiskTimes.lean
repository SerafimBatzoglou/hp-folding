module
public import TriAPX.RowTable

/-! Translate disk identities into near-to-far times and directions.
Gates are downward. Tests use the half-turn, so an odd row reads the
unreversed disk from right to left in the insert. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Listing
open Formula
variable {v n : ℕ} {P : Dimensions} {F : Formula v n} {C : P.D.Catalog}
    (B : P.Listing F C) (S : P.Rail)

def reading : F.DiskId → ℤ × Bool
  | .inl c => (S.enter (B.pos c),false)
  | .inr (i,.inl t) =>
    ((B.longRow i).start S (B.atTest i t),!(B.main i).forward)
  | .inr (i,.inr t) =>
    ((B.shortRow i t).start S (0 : Fin 1),!(B.brief i t).forward)

theorem mainRead (i : Fin n) (k : Fin 49) :
    B.reading S (B.slot (B.tests i k).2) = ((B.longRow i).start S k,!(B.main i).forward) := by
  change B.reading S (B.slot (B.slot.symm (.inr (i,.inl ((B.atTest i).symm k))))) = _
  rw [Equiv.apply_symm_apply,reading,Equiv.apply_symm_apply]

theorem briefRead (i : Fin n) (t : Advance) (k : Fin 1) :
    B.reading S (B.slot (B.checks i t k).2) =
      ((B.shortRow i t).start S k,!(B.brief i t).forward) := by
  have z : k = 0 := Fin.ext (by omega)
  change B.reading S (B.slot (B.slot.symm (.inr (i,.inr t)))) = _
  rw [Equiv.apply_symm_apply,reading,z]

theorem readRow (a : RowId n) (k : Fin (B.program a).n) :
    let x := (B.program a).x k
    x.1 = B.level ∧ ∃ j : Fin (C.count B.level), x = ⟨B.level,j⟩ ∧
      B.reading S (B.slot j) = ((B.program a).start S k,!(B.program a).r.forward) := by
  rcases a with ⟨i,_|t⟩
  · exact ⟨rfl,(B.tests i k).2,rfl,B.mainRead S i k⟩
  exact ⟨rfl,(B.checks i t k).2,rfl,B.briefRead S i t k⟩

theorem splitDisk (x : F.DiskId) :
    (∃ c, B.idOf x = B.idOf (.inl c)) ∨
    ∃ (a : RowId n) (k : Fin (B.program a).n), B.idOf x = (B.program a).x k := by
  rcases x with c|⟨i,t|t⟩
  · exact Or.inl ⟨c,rfl⟩
  · exact Or.inr ⟨(i,none),B.atTest i t,(B.testId i t).symm⟩
  exact Or.inr ⟨(i,some t),(0 : Fin 1),rfl⟩

end TriAPX.Patch.Dimensions.Listing

namespace TriAPX.Patch.Single
open Formula Dimensions
variable (A : Single)

def role (x : A.C.Id) : A.F.DiskId := A.book.slot x.2
def occ (x : A.C.Id) := A.book.reading A.rail (A.role x)
def first (x : A.C.Id) := (A.occ x).1
def facing (x : A.C.Id) := (A.occ x).2

theorem onlyLevel (x : A.C.Id) : x.1 = A.level := Subsingleton.elim (α := Fin 1) _ _

theorem recover (x : A.C.Id) : A.book.idOf (A.role x) = x := by
  obtain ⟨l,j⟩ := x
  have e : l = A.book.level := Subsingleton.elim (α := Fin 1) _ _
  subst l
  change (⟨A.book.level,A.book.slot.symm (A.book.slot j)⟩ : A.C.Id) = _
  rw [Equiv.symm_apply_apply]

theorem gateRead (i : Fin A.P.N) :
    A.occ (A.gate i) = (A.rail.enter i,false) := by
  let c := A.F.numbering.symm i
  have t : A.book.pos c = i := by
    change (⟨0+(A.F.numbering c).val,_⟩ : Fin A.P.N) = _
    exact Fin.ext ((Nat.zero_add _).trans (congrArg Fin.val (A.F.numbering.apply_symm_apply i)))
  rw [←t,A.allocated]
  change A.book.reading A.rail (A.book.slot (A.book.slot.symm (.inl c))) = _
  rw [Equiv.apply_symm_apply,Listing.reading]

theorem rowRead (a : RowId A.n) (k : Fin (A.book.program a).n) :
    A.occ ((A.book.program a).x k) =
      ((A.book.program a).start A.rail k,!(A.book.program a).r.forward) := by
  obtain ⟨j,e,r⟩ := (A.book.readRow A.rail a k).2
  rw [e]
  exact r

theorem covers (x : A.C.Id) :
    (∃ i, x = A.gate i) ∨
    ∃ (a : RowId A.n) (k : Fin (A.book.program a).n), x = (A.book.program a).x k := by
  have h := A.book.splitDisk (A.role x)
  rw [A.recover] at h
  rcases h with ⟨c,e⟩|p
  · exact Or.inl ⟨A.book.pos c,e.trans (A.allocated c).symm⟩
  exact Or.inr p

end TriAPX.Patch.Single
