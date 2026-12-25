module

public import FccHP.CodeHeight

/-! Number all vertices and use the first sufficient positive height.
The existential version needs no coding hypothesis. -/
@[expose] public section
namespace FccHP.Tripartite
open Seven Coding
variable {r n g D : ℕ}

def rootID (big : Large r) (i : Fin n) : Symbol r (height big n) :=
  binary (i.castLE (height_ok big n).2)

theorem root_inj (big : Large r) : Function.Injective (rootID (n := n) big) :=
  fun _ _ eq => Fin.ext (congrArg (Fin.val (n := 2^width r (height big n))) (binary_inj eq))

noncomputable def numberedCode (big : Large r) (tower : Stages r) (n : ℕ) :=
  code (rules tower) (rootID (n := n) big)

theorem numbered_packing (G : Tripartite (Fin n) g) (big : Large r) (tower : Stages r)
    (copies : Copies Finset.univ G.vertex D)
    (f : Fold ((G.family (numberedCode big tower n)).word big.bits_pos)) (R T : ℕ)
    (scaleR : 10^12*Alphabet.radius (r^4) ≤ R) (scaleT : 100*R ≤ T) :
    let result := G.decode (numberedCode big tower n) big.bits_pos f.coord
    G.Packing result ∧
    ∃ bad, Family.Loss (r^4) g R T f bad ∧
      (g-result.size)*packets r (height big n)*2^r ≤
        3*(bad*2^r+192*D*g*packets r (height big n)) :=
  G.coded_packing (rules tower) (rootID big) big.bits_pos big (rules_expand tower big _)
    copies (fun _ _ eq => root_inj big eq) f R T scaleR scaleT

theorem graph_packing (G : Tripartite (Fin n) g) (big : Large r)
    (copies : Copies Finset.univ G.vertex D) :
    ∃ (P : ℕ) (c : Fin n → Fin P → Bits (r^4)),
      2^(2*r) ≤ P ∧ P ≤ max (2^(2*r)) n ∧
      ((G.family c).word big.bits_pos).length ≤
        10*g*(limit (r^4) P*(2*Alphabet.cap (r^4)+1)+(spacing (r^4) P g-1)) ∧
      (hs ((G.family c).word big.bits_pos)).card ≤
        10*g*(limit (r^4) P*(Alphabet.cap (r^4)+1)) ∧
      ∀ (f : Fold ((G.family c).word big.bits_pos)) (R T : ℕ),
        10^12*Alphabet.radius (r^4) ≤ R → 100*R ≤ T →
        let result := G.decode c big.bits_pos f.coord
        G.Packing result ∧
        ∃ bad, Family.Loss (r^4) g R T f bad ∧
          (g-result.size)*P*2^r ≤ 3*(bad*2^r+192*D*g*P) := by
  obtain ⟨tower⟩ := stages_exist big
  have stat := (G.family (numberedCode big tower n)).bounds big.bits_pos
  exact ⟨_,numberedCode big tower n,packet_lower big n,packet_upper big n,stat.1,stat.2.1,
    G.numbered_packing big tower copies⟩

end FccHP.Tripartite
