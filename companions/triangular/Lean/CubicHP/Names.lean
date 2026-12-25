module

public import CubicHP.CodeSize

/-! Deterministic root names for arbitrary vertex numbers. Use the
    index of the first endpoint occurrence, then expand in port order. -/
@[expose] public section
namespace CubicHP
open Code
namespace Graph
variable {g r : ℕ} (G : Graph g)

def endpoints : List Vertex :=
  (List.finRange g).flatMap fun e =>
    [G.endpoint none e false,G.endpoint none e true,
     G.endpoint (some .AB) e false,G.endpoint (some .AB) e true,
     G.endpoint (some .BC) e false,G.endpoint (some .BC) e true]

theorem endpoints_length : G.endpoints.length = 6*g := by
  simp [endpoints,List.length_flatMap,Nat.mul_comm]

theorem mem_endpoints (x : StreamPacket g 1) : G.vertexAt x ∈ G.endpoints := by
  rcases x with ⟨b,s,e,i⟩
  refine List.mem_flatMap.mpr ⟨e,List.mem_finRange e,?_⟩
  cases b <;> rcases s with _|(_|_) <;> simp [vertexAt]

def label (r : ℕ) (v : Vertex) : Alphabet r (height r g) :=
  fun i => (G.endpoints.idxOf v).testBit i.val

theorem label_inj (h : 4096 ≤ r) (x y : StreamPacket g 1)
    (eq : G.label r (G.vertexAt x) = G.label r (G.vertexAt y)) :
    G.vertexAt x = G.vertexAt y := by
  apply (List.idxOf_inj (G.mem_endpoints x)).mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < bits r (height r g)
  · exact congrFun eq ⟨i,hi⟩
  · have z (p : StreamPacket g 1) : G.endpoints.idxOf (G.vertexAt p) < 2^i := by
      have small := List.idxOf_lt_length_iff.mpr (G.mem_endpoints p)
      rw [endpoints_length] at small
      exact (small.trans (height_ok h g)).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow (z x),Nat.testBit_lt_two_pow (z y)]

def names (γ : Family r) : Vertex → Name (packets r g) (r^4) :=
  cascade γ (height r g) 1 (fun v _ => G.label r v)

theorem names_chain {γ : Family r} (h : 4096 ≤ r) (exp : Valid γ) :
    Chain G (r^4) (packets r g) 1 (2000*K (r^4)) (2^r) (G.names γ) :=
  cascade_chain h exp _ 1 _ (Chain.root (G.label r) (G.label_inj h))

end Graph
end CubicHP
