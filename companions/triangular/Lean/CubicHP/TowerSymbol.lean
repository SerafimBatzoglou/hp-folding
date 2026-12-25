module

public import CubicHP.TowerPowers

/-! Number ports by their t binary coordinates. Write the label of the
    port and then the k evaluation labels, with trailing zeros. -/
@[expose] public section
namespace CubicHP.Tower

open Clause
variable {F : Type} [Field F] {n k t w : ℕ}

def flatten (label : F ≃ Assignment t) :
    F × (Fin k → F) ≃ (Fin (t*(k+1)) → Bool) :=
  let bits := label.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)
  let one := (Fin.consEquiv (n := k) (fun _ => F)).trans
    (Equiv.arrowCongr (Equiv.refl _) bits)
  let indices : Fin (k+1) × Fin t ≃ Fin (t*(k+1)) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))
  (one.trans (Equiv.curry _ _ _).symm).trans (Equiv.arrowCongr indices (Equiv.refl _))

def pad {u : ℕ} (_le : u ≤ w) (b : Fin u → Bool) (i : Fin w) : Bool :=
  if h : i.val < u then b ⟨i.val,h⟩ else false

theorem pad_inj {u : ℕ} (le : u ≤ w) : Function.Injective (pad le) := by
  intro a b eq
  funext i
  simpa [pad] using congrFun eq (Fin.castLE le i)

variable (T : Chart F n) (label : F ≃ Assignment t) (width : t*(k+1) ≤ w)
def symbol (x : (Fin n → Bool) × Fin (2^t)) : Fin w → Bool :=
  let point := Witness.points label x.2
  let v := T.initial x.1
  let y : Fin k → F := fun j => T.evaluate (T.power v j.val) point
  pad width (flatten label (point,y))

theorem symbol_ok [DecidableEq F] (s : Finset (Fin n → Bool)) (le : s.card ≤ 2^k) :
    s.card * (2^t-k*(n-1)) ≤ ((s ×ˢ Finset.univ).image (symbol T label width)).card := by
  let : Fintype F := Fintype.ofEquiv _ (Witness.points label)
  let enc := pad width ∘ flatten (k := k) label
  have eq : symbol T label width = enc ∘ (T.table k).raw (Witness.points label) := by
    funext x
    simp only [symbol,Chart.evaluate_eq,enc,Code.PowerTable.raw,Chart.table,Function.comp_apply]
  rw [eq,← Finset.image_image,Finset.card_image_of_injective _
    ((pad_inj width).comp (flatten label).injective)]
  exact (T.table k).image_bound s le (Witness.points label).injective

end CubicHP.Tower
