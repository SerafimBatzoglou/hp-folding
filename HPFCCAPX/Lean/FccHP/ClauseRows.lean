module

public import FccHP.ClauseCycle
public import FccHP.TorusEnds

/-! Explicit numbering of the three parts and all indexed triples. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

abbrev Pair (l : ℕ) := Occ l ⊕ Occ l
abbrev Alt (l : ℕ) := Occ l × Bool
abbrev Row (l : ℕ) := Alt l ⊕ (Occ l ⊕ (Occ l × Bool × Bool))

def pair (l : ℕ) : Pair l ≃ Fin (6*l) :=
  let p := (positions l).symm
  ((p.sumCongr p).trans finSumFinEquiv).trans (finCongr (by omega))

def alt (l : ℕ) : Alt l ≃ Fin (6*l) :=
  (((positions l).symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv).trans (finCongr (by omega))

def index (l : ℕ) : Row l ≃ Fin (21*l) :=
  let b := (finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let p := (positions l).symm
  let f := (p.prodCongr b).trans finProdFinEquiv
  let u := (p.sumCongr f).trans finSumFinEquiv
  (((alt l).sumCongr u).trans finSumFinEquiv).trans (finCongr (by omega))

def choice (x : Occ l) (b : Bool) := index l (.inl (x,b))
def special (x : Occ l) := index l (.inr (.inl x))
def fill (x : Occ l) (d b : Bool) := index l (.inr (.inr (x,d,b)))

def dest (F : Formula v l) (x : Occ l) (b : Bool) := if b then x else after F x
def slot (d : Bool) : Fin 3 := if d then 1 else 2

def data (F : Formula v l) : Row l → Pair l × Pair l × Alt l
  | .inl (x,b) => (.inl x,.inl (dest F x b),(x,!b))
  | .inr (.inl x) => (.inr (x.1,0),.inr (x.1,0),(x,F.sign x))
  | .inr (.inr (x,d,b)) => (.inr (x.1,slot d),.inr (x.1,slot d),(x,b))

def scheme (F : Formula v l) : Torus.Scheme (6*l) (21*l) := fun i d =>
  let z := data F ((index l).symm i)
  if d = 0 then pair l z.1 else if d = 1 then pair l z.2.1 else alt l z.2.2

theorem split_row (i : Fin (21*l)) :
    (∃ x b, i = choice x b) ∨ (∃ x, i = special x) ∨ (∃ x d b, i = fill x d b) := by
  obtain ⟨⟨x,b⟩ | (x | ⟨x,d,b⟩),rfl⟩ := (index l).surjective i
  · exact .inl ⟨x,b,rfl⟩
  · exact .inr (.inl ⟨x,rfl⟩)
  · exact .inr (.inr ⟨x,d,b,rfl⟩)

@[simp] theorem slot_ne_zero (d : Bool) : slot d ≠ 0 := by cases d <;> decide
theorem slot_inj : Function.Injective slot := by decide
@[simp] theorem dest_name (F : Formula v l) (x : Occ l) (b : Bool) :
    F.name (dest F x b) = F.name x := by cases b <;> simp [dest]

end FccHP.Clause
