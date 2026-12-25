module

public import CubicHP.ConstantCost

/-! Exact H count and the total number of nominal triples for the
    graph word. Both hold independently of the packing or the fold. -/
@[expose] public section
namespace CubicHP.Graph
open Spell Build
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)

theorem h_exact (pos : 0 < w) :
    (hs (G.word name)).card = 8*g*weight (idle M w) + 4*g := by
  let Z := Build.zero M w
  have ab (x y : Name M w) := data_cost .AB .AB x y Z Z
  have bc (x y : Name M w) := data_cost .BC .BC x y Z Z
  have ac (x y : Name M w) : weight (supply x y) = weight (supply Z Z) := supply_cost pos x y
  rw [← hCount,word,h_word]
  simp only [strands,List.map_append,List.sum_append,List.map_ofFn,List.map_replicate,
    Function.comp_def,ab,bc,ac,List.ofFn_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  have eq := congrArg (g * ·) (cross_mass Z Z Z pos)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm g 5,Nat.mul_comm g 4] at eq
  rw [Nat.mul_assoc 3 g,Nat.mul_assoc 8 g]
  omega

def triples (s : Strand) := s.gates.length+1

theorem triples_exact :
    ((G.strands name).map triples).sum = 8*g*(K w*M+1) := by
  have a (s : Side) (x z : Name M w) : triples (data s x z) = K w*M+1 := by
    rw [triples,data_length]
  have c (x z : Name M w) : triples (supply x z) = 3*(K w*M+1) := supply_length x z
  have i : triples (idle M w) = K w*M+1 := by rw [triples,idle_length]
  simp only [strands,List.map_append,List.sum_append,List.map_ofFn,List.map_replicate,
    Function.comp_def,a,c,i,List.ofFn_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  rw [Nat.mul_left_comm g 3,Nat.mul_assoc 3 g,Nat.mul_assoc 8 g]
  omega

end CubicHP.Graph
