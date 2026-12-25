module

public import CubicHP.AlphabetReduction

/-! A single bounded-degree family on finite sets. Number each fiber
    in the order of the original occurrence positions. -/
@[expose] public section
namespace CubicHP.Expansion
open Clause
abbrev Port (n d : ℕ) := Fin n × Fin d
abbrev Steps (d : ℕ) := ∀ n, Port n d → Fin n

variable {d n D H : ℕ} (G : Steps d)

def around (i : Fin n) := Finset.univ.filter (fun p : Port n d => p.1 = i ∨ G n p = i)
def crossing (U : Finset (Fin n)) :=
  Finset.univ.filter (fun p : Port n d => p.1 ∈ U ∧ G n p ∉ U)

structure Family (D H : ℕ) : Prop where
  incidence : ∀ n (i : Fin n), (around G i).card ≤ D
  expand : ∀ n (U : Finset (Fin n)), 2*U.card ≤ n → U.card ≤ H*(crossing G U).card

variable {l m : ℕ} (F : Formula l m)

def numbering (v : Fin m) : Fin (fiber F v).card ≃ ↥(fiber F v) :=
  letI := (Edges.index (l := l)).linearOrder
  ((fiber F v).orderIsoOfFin rfl).toEquiv

def point (v : Fin m) (i : Fin (fiber F v).card) : Occ l := (numbering F v i).val

theorem owner (v : Fin m) (i : Fin (fiber F v).card) : F.var (point F v i) = v :=
  (Finset.mem_filter.mp (numbering F v i).property).2

theorem distinct (v : Fin m) : Function.Injective (point F v) :=
  fun _ _ h => (numbering F v).injective (Subtype.ext h)

theorem covered {v : Fin m} (x : Occ l) (h : F.var x = v) :
    ∃ i, point F v i = x :=
  ⟨(numbering F v).symm ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩

end CubicHP.Expansion
