module

public import FccHP.ClauseFamily

/-! A permutation on occurrence ports allows loops and repeated
edges. Each port contributes two three-literal implications. -/
@[expose] public section
namespace FccHP.Clause.Split

abbrev Port (l D : ℕ) := Occ l × Fin D
abbrev Wiring (l D : ℕ) := Equiv.Perm (Port l D)

variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

def Local (F : Formula v l) (W : Wiring l D) := ∀ e, F.name (W e).1 = F.name e.1

def count (D l : ℕ) := (1+6*D)*l

def num (l D : ℕ) : Fin l ⊕ (Port l D × Bool) ≃ Fin (count D l) :=
  let e := ((positions l).symm.prodCongr (Equiv.refl (Fin D))).trans finProdFinEquiv
  let w := (e.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  (((Equiv.refl _).sumCongr w).trans finSumFinEquiv).trans (finCongr (by unfold count; ring))

def original (D : ℕ) (k : Fin l) := num l D (.inl k)
def link (e : Port l D) (b : Bool) := num l D (.inr (e,b))

def var (x : Occ l) := (positions l).symm x

def read (F : Formula v l) (W : Wiring l D) (d : Fin 3) :
    Fin l ⊕ (Port l D × Bool) → Occ l × Bool
  | .inl k => ((k,d),F.sign (k,d))
  | .inr (e,b) => if d = 0 then (e.1,!b) else ((W e).1,b)

def build (F : Formula v l) (W : Wiring l D) : Formula (l*3) (count D l) :=
  let entry := fun x : Occ (count D l) => read F W x.2 ((num l D).symm x.1)
  ⟨fun x => var (entry x).1,fun x => (entry x).2⟩

def pull (l : ℕ) (b : Assignment (l*3)) (x : Occ l) := b (var x)
def push (u : Occ l → Bool) (i : Fin (l*3)) := u (positions l i)

@[simp] theorem pull_push (u : Occ l → Bool) : pull l (push u) = u := by
  funext x
  simp [pull,push,var]

theorem cases_clause (k : Fin (count D l)) :
    (∃ i, k = original D i) ∨ (∃ e b, k = link e b) := by
  obtain ⟨i | ⟨e,b⟩,rfl⟩ := (num l D).surjective k
  · exact .inl ⟨i,rfl⟩
  exact .inr ⟨e,b,rfl⟩

end FccHP.Clause.Split
