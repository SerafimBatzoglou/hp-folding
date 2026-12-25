module

public import FccHP.FiniteRealization
public import FccHP.GraphLength
public import FccHP.Boundary
public import FccHP.TapePacking

/-! A single graph word works simultaneously for all packings,
approximate unrestricted folds and admissible choices of scale.
All fields, moduli and packets come from the executable encoder. -/
@[expose] public section
namespace FccHP.Tripartite
open Seven Coding Alphabet
variable {r n g D a b : ℕ}

def allowance (r P g j : ℕ) :=
  200000 * ((j+Nat.sqrt g)*(period (r^4)*P)*cap (r^4) + g*cap (r^4))

theorem reduction_word (G : Tripartite (Fin n) g) (big : Large r)
    (hg : 0 < g) (copies : Copies Finset.univ G.vertex D) :
    let P := packets r (height big n)
    let code := Tape.encode big n
    let w := (G.family code).word big.bits_pos
    2^(2*r) ≤ P ∧ P ≤ max (2^(2*r)) n ∧
    w.length ≤ wordCoeff r * (n+g+1)^2 ∧
    (hs w).card ≤ 10*g*(limit (r^4) P*(cap (r^4)+1)) ∧
    (∀ c, G.Packing c → ∃ witness : Fold w, witness.deficit ≤ allowance r P g (g-c.size)) ∧
    ∀ (f : Fold w) (R T : ℕ), 10^12*radius (r^4) ≤ R → 100*R ≤ T →
      let result := G.decode code big.bits_pos f.coord
      G.Packing result ∧
      (∀ (a b : ℕ), Approx f a b → ∀ c, G.Packing c →
        b*f.deficit ≤ b*allowance r P g (g-c.size) + a*(24*(hs w).card)) ∧
      ∃ bad, Family.Loss (r^4) g R T f bad ∧
        (g-result.size)*P*2^r ≤ 3*(bad*2^r+192*D*g*P) := by
  let P := packets r (height big n)
  let code := Tape.encode big n
  obtain ⟨lo,hi,_,letters⟩ := Tape.bounds G big
  have decode := Tape.packing G big copies
  have hp : 0 < P := (Nat.pow_pos (by decide : 0 < 2)).trans_le lo
  have fill := fun c (h : G.Packing c) => realization hg big.bits_pos hp code h
  refine ⟨lo,hi,word_length_bound _ big hi,letters,fill,?_⟩
  intro f R T h e
  obtain ⟨pack,bd⟩ := decode f R T h e
  refine ⟨pack,?_,bd⟩
  intro a b app c h
  obtain ⟨w,l⟩ := fill c h
  exact (app.budget w).trans (Nat.add_le_add (Nat.mul_le_mul_left b l) le_rfl)

end FccHP.Tripartite
