module

public import CubicHP.GluedDegree
public import CubicHP.FaceTree

/-! The two possible local face orientations. Each internal edge
    belongs to one face of each type, indexed by AC edge. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

inductive Cut | ac | ab | bc deriving DecidableEq
def cuts : Finset Cut := {.ac,.ab,.bc}
theorem mem_cuts (c : Cut) : c ∈ cuts := by cases c <;> decide

def ref {g : ℕ} : Cut → EdgeTriple g → Fin g
  | .ac => Prod.fst
  | .ab => fun t => t.2.1
  | .bc => fun t => t.2.2

def forward : Cut → Fin 33 → Fin 33
  | .ac => id
  | .ab => vab
  | .bc => vbc

def back : Cut → Fin 33 → Fin 33
  | .ac => id
  | .ab => viaab
  | .bc => viabc

theorem fb (c : Cut) (i : Fin 33) : forward c (back c i) = i := by
  cases c
  · rfl
  · exact (permutations i).2.1
  · exact (permutations i).2.2.2

theorem bf (c : Cut) (i : Fin 33) : back c (forward c i) = i := by
  cases c
  · rfl
  · exact (permutations i).1
  · exact (permutations i).2.2.1

def U (t : Fin p) (i : Fin 33) := face S t i i i
def V (t : Fin p) (i : Fin 33) := face S t i (vab i) (vbc i)
theorem refU (c : Cut) (t : Fin p) (i : Fin 33) : ref c (U S t i) = edge S t i := by
  cases c <;> rfl
theorem refV (c : Cut) (t : Fin p) (i : Fin 33) :
    ref c (V S t i) = edge S t (forward c i) := by cases c <;> rfl

theorem separate (t : Fin p) (i j : Fin 33) : U S t i ≠ V S t j := by
  intro eq
  simp only [U,V,face,Prod.mk.injEq] at eq
  obtain rfl := (edge_key S eq.1).1
  exact (show ∀ a : Fin 33, a ≠ vab a ∨ a ≠ vbc a by decide) i |>.elim
    (fun h => h (edge_key S eq.2.1).1) (fun h => h (edge_key S eq.2.2).1)

variable {S} {C : Covered S} {P : Finset (EdgeTriple (count p n 27))}
theorem unique (h : (graph C).Packing P) (c : Cut) : Set.InjOn (ref (g := count p n 27) c) ↑P := by
  cases c
  · exact h.ac
  · exact h.ab
  · exact h.bc

theorem orientation (h : (graph C).Packing P) {x} (m : x ∈ P) :
    ∃ t i, (i.val < 27 ∧ x = U S t i) ∨ x = V S t i := by
  obtain ⟨t,i,j,k,tri,rfl⟩ := localize C (h.valid _ m)
  refine ⟨t,i,?_⟩
  rcases classify _ _ _ tri with ⟨a,rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨a,rfl⟩
  · exact .inr rfl

end CubicHP.Patch
