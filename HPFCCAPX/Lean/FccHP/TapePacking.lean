module

public import FccHP.TapeEncoder

/-! The unrestricted packing and length bounds now refer to a specified executable code. -/
@[expose] public section
namespace FccHP.Tape
open Polynomial Coding
variable {K : Type} [Field K] {x : K} {a b : List K} {n : ℕ}

variable {r i g D : ℕ}

open Seven Tripartite

theorem packing (G : Tripartite (Fin n) g) (big : Large r)
    (copies : Copies Finset.univ G.vertex D)
    (f : Fold ((G.family (encode big n)).word big.bits_pos)) (R T : ℕ)
    (scaleR : 10^12*Alphabet.radius (r^4) ≤ R) (scaleT : 100*R ≤ T) :
    let result := G.decode (encode big n) big.bits_pos f.coord
    G.Packing result ∧
    ∃ bad, Family.Loss (r^4) g R T f bad ∧
      (g-result.size)*packets r (height big n)*2^r ≤
        3*(bad*2^r+192*D*g*packets r (height big n)) :=
  G.coded_packing (rule big) (rootID big) big.bits_pos big (expansive big _)
    copies (fun _ _ eq => root_inj big eq) f R T scaleR scaleT

theorem bounds (G : Tripartite (Fin n) g) (big : Large r) :
    let P := packets r (height big n)
    2^(2*r) ≤ P ∧ P ≤ max (2^(2*r)) n ∧
    ((G.family (encode big n)).word big.bits_pos).length ≤
        10*g*(limit (r^4) P*(2*Alphabet.cap (r^4)+1)+(spacing (r^4) P g-1)) ∧
    (hs ((G.family (encode big n)).word big.bits_pos)).card ≤
        10*g*(limit (r^4) P*(Alphabet.cap (r^4)+1)) := by
  have h := (G.family (encode big n)).bounds big.bits_pos
  exact ⟨packet_lower big n,packet_upper big n,h.1,h.2.1⟩
end FccHP.Tape
