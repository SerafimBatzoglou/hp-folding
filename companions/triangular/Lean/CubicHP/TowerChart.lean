module

public import CubicHP.QuadraticStep

/-! Coordinates and a homogeneous polynomial representative, expressed
    as computations over any commutative ring. -/
@[expose] public section
namespace CubicHP.Tower

open Polynomial
variable (F : Type) [Field F]

abbrev Form (E : Type) := ∀ {R : Type}, [CommRing R] → (F →+* R) → E → R → R → R

structure Chart (n : ℕ) where
  E : Type
  [fld : Field E]
  [dec : DecidableEq E]
  [char : CharP E 2]
  embed : F →+* E
  x : E
  ok : Good x
  coords : E ≃ (Fin n → F)
  form : Form F E
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : F →+* R) (ψ : R →+* S)
    (v : E) (r s : R), ψ (form φ v r s) = form (ψ.comp φ) v (ψ r) (ψ s)
  degree : ∀ (v : E) (p q : F[X]) (b : ℕ), p.natDegree ≤ b → q.natDegree ≤ b →
    (form C v p q).natDegree ≤ (n-1)*b
  value : ∀ {R : Type} [Field R] (φ : E →+* R) (v : E) (r : R),
    form (φ.comp embed) v (r * φ x) r = r^(n-1) * φ v

attribute [instance] Chart.fld Chart.dec Chart.char

variable {F} [DecidableEq F] [CharP F 2] {c : F}
def start (good : Good c) : Chart F 1 where
  E := F
  embed := RingHom.id _
  x := c
  ok := good
  coords := (Equiv.funUnique (Fin 1) F).symm
  form := fun φ v _ _ => φ v
  natural _ _ _ _ _ := rfl
  degree _ _ _ _ _ _ := by simp
  value φ v r := by simp

end CubicHP.Tower
