module

public import CubicHP.FormulaReduction

/-! Occurrence splitting. Edge lists are supplied on the occurrence
    sets. Expansion and degree will be separate from the construction. -/
@[expose] public section
namespace CubicHP.Clause

def fiber {l m : ℕ} (F : Formula l m) (v : Fin m) :=
  Finset.univ.filter (fun i => F.var i = v)

structure Edges {l m : ℕ} (F : Formula l m) (e : ℕ) where
  src : Fin e → Occ l
  dst : Fin e → Occ l
  same : ∀ j, F.var (src j) = F.var (dst j)

namespace Edges
variable {l m e : ℕ} {F : Formula l m} (E : Edges F e)

def incident (i : Occ l) := Finset.univ.filter (fun j => E.src j = i ∨ E.dst j = i)
def cut (T : Finset (Occ l)) :=
  Finset.univ.filter (fun j => E.src j ∈ T ∧ E.dst j ∉ T ∨ E.dst j ∈ T ∧ E.src j ∉ T)

structure Expands (D H : ℕ) : Prop where
  degree : ∀ i, (E.incident i).card ≤ D
  small : ∀ T : Finset (Occ l),
    (∀ v, 2*(T ∩ fiber F v).card ≤ (fiber F v).card) → T.card ≤ H*(E.cut T).card

def index : Occ l ≃ Fin (l*3) := finProdFinEquiv
def block : Fin l ⊕ (Fin e × Bit) ≃ Fin (l+e*2) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def original (c : Fin l) : Fin (l+e*2) := block (.inl c)
def extra (l : ℕ) (j : Fin e) (b : Bit) : Fin (l+e*2) := block (.inr (j,b))

def rewriteVar (i : Occ (l+e*2)) : Fin (l*3) :=
  match block.symm i.1 with
  | .inl c => index (c,i.2)
  | .inr (j,_) => index (if i.2 = 0 then E.src j else E.dst j)

def rewriteSign (F : Formula l m) (i : Occ (l+e*2)) : Bit :=
  match block.symm i.1 with
  | .inl c => F.sign (c,i.2)
  | .inr (_,b) => if i.2 = 0 then b else neg b

def splitFormula : Formula (l+e*2) (l*3) := ⟨E.rewriteVar,rewriteSign F⟩

theorem old_var (c : Fin l) (k : Fin 3) :
    E.splitFormula.var (original c,k) = index (c,k) := by
  simp [splitFormula,rewriteVar,original]

theorem old_sign (c : Fin l) (k : Fin 3) :
    E.splitFormula.sign (original c,k) = F.sign (c,k) := by
  simp [splitFormula,rewriteSign,original]

theorem new_var (j : Fin e) (b : Bit) (k : Fin 3) :
    E.splitFormula.var (extra l j b,k) = index (if k = 0 then E.src j else E.dst j) := by
  simp [splitFormula,rewriteVar,extra]

theorem new_sign (j : Fin e) (b : Bit) (k : Fin 3) :
    E.splitFormula.sign (extra l j b,k) = if k = 0 then b else neg b := by
  simp [splitFormula,rewriteSign,extra]

end Edges
end CubicHP.Clause
