module

public import FccHP.ClauseCostFamily

/-! The cycle used by the matching gadget increments rank modulo the exact number of occurrences. -/
@[expose] public section
namespace FccHP.ClauseCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Clause
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {F : ∀ s, Formula (v s) (l s)}

def next (F : Formula M N) (x : Occ N) : Fin (Split.Width F (F.name x)) :=
  let i := (Split.number F (F.name x)).symm ⟨x,rfl⟩
  ⟨(i.val+1) % Split.Width F (F.name x),Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem after_eq (F : Formula M N) (x : Occ N) :
    Clause.after F x = Split.label F (F.name x) (next F x) := by
  let z := F.name x
  let i := (Split.number F z).symm ⟨x,rfl⟩
  have e : (Clause.rows F z)[i.val] = x :=
    congrArg Subtype.val ((Split.number F z).apply_symm_apply ⟨x,rfl⟩)
  have h := List.formPerm_pow_apply_getElem (Clause.rows F z) (rows_nodup _ _)
    (n := 1) (i := i.val) i.isLt
  rw [pow_one,e] at h
  exact h

theorem Plan.after (p : Plan src F) (x : ∀ s, Occ (l s))
    (q : Value src (fun s => (Split.var (x s)).val)) :
    Value src (fun s => (Split.var (Clause.after (F s) (x s))).val) := by
  let z := fun s => (F s).name (x s)
  have a := (p.atSlot x q).1
  have r := p.prior (z := z) a q
  have w := p.width (z := z) a
  refine (p.find (z := z) a (fun s => next (F s) (x s))
    (((r.add (constant src 1)).mod w).congr ?_)).congr (fun _ => by rw [after_eq])
  intro s
  rw [rank _ _ _ rfl]
  rfl

end FccHP.ClauseCost
