module

public import FccHP.EndpointFlags

/-! The whole decoder bound at arbitrary depth. The expansion
assumption on the specified generators remains to be discharged. -/
@[expose] public section
namespace FccHP.Tripartite
open Seven Coding
variable {r h g D : ℕ} {V : Type} {G : Tripartite V g} {w : Word} {pos : 0 < r^4}
  {fam : Family (r^4) (packets r h) g} {f : Fold w}
  {gen : Rules r} {root : V → Symbol r h}
variable {a : (G.family (code gen root)).Layout pos w}
  {A : Finset (Stream g × Address r h)}

variable [DecidableEq V]

def Named (G : Tripartite V g) (root : V → Symbol r h) :=
  ∀ u v, root (G.vertex u) = root (G.vertex v) → G.vertex u = G.vertex v

theorem coding_bound (big : Large r) (exp : Expansive gen h)
    (copies : Copies Finset.univ G.vertex D) (names : G.Named root)
    (a : (G.family (code gen root)).Layout pos w) (f : Fold w) :
    ∃ W, G.Consistent (code gen root) a f W ∧ W.card*2^r ≤ 192*D*g*packets r h := by
  obtain ⟨A,_,ok,b⟩ := tree gen big h exp Finset.univ (positions a f)
    (root ∘ G.vertex) G.vertex D copies (fun i _ j _ _ eq => names i j eq)
  rw [Finset.card_univ] at b
  exact ⟨_,flags_consistent ok,flag_count b⟩

theorem coded_packing (G : Tripartite V g) (gen : Rules r) (root : V → Symbol r h)
    (pos : 0 < r^4) (big : Large r) (exp : Expansive gen h)
    (copies : Copies Finset.univ G.vertex D) (names : G.Named root)
    (f : Fold ((G.family (code gen root)).word pos)) (R T : ℕ)
    (scaleR : 10^12*Alphabet.radius (r^4) ≤ R) (scaleT : 100*R ≤ T) :
    let result := G.decode (code gen root) pos f.coord
    G.Packing result ∧
    ∃ n, Family.Loss (r^4) g R T f n ∧
      (g-result.size)*packets r h*2^r ≤ 3*(n*2^r+192*D*g*packets r h) := by
  obtain ⟨valid,n,loss,use⟩ := G.deficit_to_packing (code gen root) pos f R T scaleR scaleT
  obtain ⟨_,ok,le⟩ := coding_bound big exp copies names ((G.family (code gen root)).layout pos) f
  have cost := Nat.mul_le_mul_right (2^r) (use _ ok)
  rw [Nat.mul_assoc 3,Nat.add_mul] at cost
  exact ⟨valid,n,loss,cost.trans (Nat.mul_le_mul_left 3 (Nat.add_le_add_left le _))⟩

end FccHP.Tripartite
