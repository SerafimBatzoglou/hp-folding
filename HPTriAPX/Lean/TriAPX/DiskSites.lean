module
public import TriAPX.TestStarts

/-! Test the graph of the entire disk placement using only the gate
and clause enumerations. A disk address uniquely specifies the record. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

def recordsAt (A : Single) (p : ℕ → ℤ → Bool → Prop) :=
  (∃ i : Fin A.P.N, p (A.gate i).2.val (A.rail.enter i) false) ∨
  ∃ i : Fin A.n, (∃ j : Fin 49,
    p (A.book.tests i j).2.val ((A.book.longRow i).start A.rail j) (!(A.book.main i).forward)) ∨
    ∃ t : Advance, p (A.book.checks i t 0).2.val
      ((A.book.shortRow i t).start A.rail (0 : Fin 1)) (!(A.book.brief i t).forward)

theorem records_eq (A : Single) (p : ℕ → ℤ → Bool → Prop) :
    recordsAt A p ↔ ∃ d : A.C.Id, p d.2.val (A.first d) (A.facing d) := by
  have g (i : Fin A.P.N) :
      p (A.gate i).2.val (A.first (A.gate i)) (A.facing (A.gate i)) ↔
      p (A.gate i).2.val (A.rail.enter i) false := by
    rw [Single.first,Single.facing,A.gateRead]
  have r (a : RowId A.n) (j : Fin (A.book.program a).n) :
      let B := A.book.program a
      p (B.x j).2.val (A.first (B.x j)) (A.facing (B.x j)) ↔
      p (B.x j).2.val (B.start A.rail j) (!B.r.forward) := by
    dsimp only
    rw [Single.first,Single.facing,A.rowRead]
  constructor
  · rintro (⟨i,e⟩|⟨i,⟨j,e⟩|⟨t,e⟩⟩)
    · exact ⟨_,(g i).mpr e⟩
    · exact ⟨_,(r (i,none) j).mpr e⟩
    exact ⟨_,(r (i,some t) (0 : Fin 1)).mpr e⟩
  rintro ⟨d,e⟩
  rcases A.covers d with ⟨i,rfl⟩|⟨⟨i,_|t⟩,j,rfl⟩
  · exact .inl ⟨i,(g i).mp e⟩
  · exact .inr ⟨i,.inl ⟨j,(r (i,none) j).mp e⟩⟩
  have z : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst j
  exact .inr ⟨i,.inr ⟨t,(r (i,some t) (0 : Fin 1)).mp e⟩⟩

theorem recordAt (A : Single) (d : A.C.Id) (p : ℤ → Bool → Prop) :
    recordsAt A (fun j a b => j = d.2.val ∧ p a b) ↔ p (A.first d) (A.facing d) := by
  rw [records_eq]
  constructor
  · rintro ⟨e,k,q⟩
    have t : e = d := (order A).idx.injective (Fin.ext k)
    exact t ▸ q
  exact fun q => ⟨d,rfl,q⟩

end TriAPX.Program
