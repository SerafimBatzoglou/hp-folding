module

public import FccHP.ProtectLocator

/-! The error-locator equations N(x)=y(x)E(x) with a separate monic
normalization row. Variables are the two coefficient arrays. -/
@[expose] public section
namespace FccHP.Protect
open Polynomial Coding
variable {K : Type} [Field K] {q t e : ℕ} {f : Fin t → K}
  {number : Fin q ≃ K} {y : Fin q → K}


abbrev Unknown (t e : ℕ) := Fin (t+e) ⊕ Fin (e+1)
abbrev Answer (K : Type) (t e : ℕ) := Unknown t e → K

def num (s : Answer K t e) (j : Fin (t+e)) := s (.inl j)
def den (s : Answer K t e) (j : Fin (e+1)) := s (.inr j)

def normalization (K : Type) [Field K] (t e : ℕ) : Linear.Row K (Unknown t e) :=
  ⟨fun i => if i = .inr (Fin.last e) then 1 else 0,1⟩

def equation (t e : ℕ) (z r : K) : Linear.Row K (Unknown t e) :=
  ⟨Sum.elim (fun j => z^j.val) (fun j => -(r*z^j.val)),0⟩

def equations (number : Fin q ≃ K) (t e : ℕ) (y : Fin q → K) :=
  normalization K t e :: List.ofFn (fun i => equation t e (number i) (y i))

theorem normal_iff (s : Answer K t e) :
    Linear.Holds (normalization K t e) s ↔ den s (Fin.last e) = 1 := by
  simp [Linear.Holds,Linear.plug,normalization,den]

theorem equation_iff (s : Answer K t e) (z r : K) :
    Linear.Holds (equation t e z r) s ↔ value (num s) z = r*value (den s) z := by
  simp only [Linear.Holds,Linear.plug,equation,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    neg_mul,mul_assoc,Finset.sum_neg_distrib,← Finset.mul_sum,← sub_eq_add_neg,sub_eq_zero]
  rfl

theorem equations_iff (s : Answer K t e) :
    Linear.Solution (equations number t e y) s ↔ den s (Fin.last e) = 1 ∧
      ∀ i, value (num s) (number i) = y i*value (den s) (number i) := by
  constructor
  · intro h
    refine ⟨(normal_iff s).mp (h _ List.mem_cons_self),fun i => ?_⟩
    exact (equation_iff _ _ _).mp (h _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  rintro ⟨a,b⟩ r h
  rcases List.mem_cons.mp h with rfl | h
  · exact (normal_iff s).mpr a
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact (equation_iff _ _ _).mpr (b i)

end FccHP.Protect
