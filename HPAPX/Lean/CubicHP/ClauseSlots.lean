module

public import CubicHP.ClauseOwners

/-! At each first or second row the choice bit, special position,
    or pair of occurrence index and sign distinguishes up to six triples. -/
@[expose] public section
namespace CubicHP.Clause
open Token
variable {l m : ℕ} {F : Formula l m} {C : Cycle F} {M : Finset (Fin (triples l))}

def rowTag : Token l → Fin 6
  | choice _ b => ⟨b.val,lt_trans b.isLt (by decide)⟩
  | special i => ⟨i.2.val,lt_trans i.2.isLt (by decide)⟩
  | spare i b _ => finProdFinEquiv (i.2,b)

def atRow (f : Occ l → Bit → Occ l) : Token l → Row l
  | choice i b => .inl (f i b)
  | special i => .inr (i.1,0)
  | spare i _ j => .inr (i.1,fill j)

theorem row_unique {f : Occ l → Bit → Occ l}
    (inj : ∀ b, Function.Injective fun i => f i b)
    {t u : Token l} (eq : atRow f t = atRow f u) (tag : rowTag t = rowTag u) : t = u := by
  cases t <;> cases u <;>
    simp only [atRow,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at eq
  · rename_i i b k a
    have e : b = a := Fin.ext (congrArg (fun z : Fin 6 => z.val) tag)
    subst a
    rw [inj _ eq]
  · rw [Prod.ext eq.1 (Fin.ext (congrArg (fun z : Fin 6 => z.val) tag))]
  · exact ((fill_ne _) eq.2.symm).elim
  · exact ((fill_ne _) eq.2).elim
  · simp only [rowTag,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at tag
    rw [Prod.ext eq.1 tag.1,tag.2,fill_inj eq.2]

theorem first_unique {t u : Token l} (eq : first t = first u) (tag : rowTag t = rowTag u) :
    t = u := by
  have rule (v : Token l) : first v = atRow (fun i _ => i) v := by cases v <;> rfl
  rw [rule,rule] at eq
  exact row_unique (fun _ => Function.injective_id) eq tag

theorem second_unique {t u : Token l} (eq : second C t = second C u)
    (tag : rowTag t = rowTag u) : t = u := by
  have rule (v : Token l) : second C v = atRow (step C) v := by cases v <;> rfl
  rw [rule,rule] at eq
  refine row_unique ?_ eq tag
  intro b i j e
  unfold step at e
  split at e
  · exact e
  · exact C.next.injective e

end CubicHP.Clause
