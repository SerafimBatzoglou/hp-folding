module
public import TriAPX.ThresholdTime

/-! Locate disks from their users, with no coloring information.
This avoids circularity when the disk labels depend on these users. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

theorem userDemand {v n : ℕ} (F : Formula v n) (i : Fin n) (r : PerClause) :
    i ∈ F.users (F.demand i r) := by
  rcases r with ⟨t|t,k⟩|t
  · exact mem_filter.mpr ⟨mem_univ _,(F i).var_mem t⟩
  · exact mem_singleton_self _
  exact mem_singleton_self _

theorem sameUser {t : ℕ} (A : Single) (l : Fin A.n → Fin t) (ok : A.F.Independent l)
    (d : Fin (Fintype.card A.F.DiskId)) (j : Fin t) :
    (∃ i, l i = j ∧ ∃ r, (A.book.slot.symm (A.F.demand i r)).val = d.val) ↔
      j = A.F.diskLevel A.book.slot l d := by
  constructor
  · rintro ⟨i,rfl,r,e⟩
    have a : A.F.demand i r = A.book.slot d :=
      A.book.slot.symm_apply_eq.mp (Fin.ext e)
    have b := userDemand A.F i r
    rw [a] at b
    exact (A.F.sameLevel ok b).symm
  intro e
  let u := A.book.slot d
  obtain ⟨r,a⟩ := A.F.demanded (A.F.firstUses u)
  refine ⟨A.F.firstUser u,e.symm,r,?_⟩
  rw [a]
  exact congrArg Fin.val (A.book.slot.symm_apply_apply d)

variable {U R : Type} {k : U → R} {x : U → Tape} {A : U → Single}

theorem demandTime (h : Ready k x (fun u => (A u).F))
    (i : ∀ u, Fin (A u).n) (a : Count k x (fun u => (i u).val)) (r : PerClause) :
    Count k x (fun u => ((A u).book.slot.symm ((A u).F.demand (i u) r)).val) := by
  have c := (Count.const _ _ 95).mul (h.len.pred.sub a)
  rcases r with ⟨t,b⟩|t|⟨b,j⟩
  · have m := h.core (c := fun u => (A u).F.center (i u) t) (h.centerKey (i := i) a t)
    have d := ((Count.const _ _ 3).mul m).add (.const _ _ b.val)
    exact ((Count.const _ _ 95).mul h.len).add (h.columns.pred.sub d)
  · have row₀ := (((Count.const _ _ 0).add ((Count.const _ _ 47).mul a)).add (.const _ _ 0)).succ
    have s := Selects.bit ((row₀.modulo (.const _ _ 2) (fun _ => by decide)).eq (.const _ _ 1))
    exact c.add (s.value (fun f => 46+(testNumber f t).val))
  exact c.add (.const _ _ (45-(23*b.val+j.val)))

end TriAPX.Program
