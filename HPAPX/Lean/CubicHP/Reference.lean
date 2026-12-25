module

public import CubicHP.Occurrence

/-! Supply packet starts at actual return middles, without a
    regularity assumption, including repeated names and equal strands. -/
@[expose] public section
namespace CubicHP.Graph
open Spell
variable {g M w : ℕ} {G : Graph g} {name : Vertex → Name M w}
  {p q : Fin g × Fin M} {j : Idx (G.word name)}

abbrev SupplyRow (G : Graph g) (name : Vertex → Name M w) (e : Fin g) :=
  Row (2*K w) (G.plan name e) (G.acStrand name e).gates

def Reference (G : Graph g) (name : Vertex → Name M w) (p : Fin g × Fin M)
    (j : Idx (G.word name)) :=
  ∃ z : G.SupplyRow name p.1, z.level = K w*p.2.val ∧
    Occurs j (2*g+p.1.val) (G.acStrand name p.1) z.back

theorem Reference.hub (pos : 0 < w) (a : G.Reference name p j) :
    j ∈ hubs g (K w*M) (G.strands name) := by
  obtain ⟨z,_,r⟩ := a
  exact r.hub (G.roles name pos) z.is_return

theorem Reference.unique (a : G.Reference name p j) (b : G.Reference name q j) : p = q := by
  obtain ⟨e,p⟩ := p
  obtain ⟨d,q⟩ := q
  obtain ⟨z,ez,hz⟩ := a
  obtain ⟨y,ey,hy⟩ := b
  obtain ⟨idx,_,eq⟩ := hz.unique hy
  have same : e = d := Fin.ext (Nat.add_left_cancel idx)
  subst d
  have level := ez.symm.trans ((z.same_level y eq).trans ey)
  exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_left (K_pos w) level))

variable (G name)
theorem reference_exists (pos : 0 < w) (p : Fin g × Fin M) :
    ∃ j, G.Reference name p j := by
  have lay : Layout (2*K w) (G.plan name p.1) (G.acStrand name p.1).gates :=
    supply_layout _ _ pos
  have len : (G.plan name p.1).length = K w*M := schedule_length _
  obtain ⟨z,h⟩ := lay.row (i := K w*p.2.val)
    (by rw [len]; exact Nat.mul_le_mul_left _ p.2.isLt.le)
  obtain ⟨j,r⟩ := occurs_at g (K w*M) (G.ac_at name p.1)
    (z.order.2.1.le.trans z.order.2.2)
  exact ⟨j,z,h.symm,r⟩

end CubicHP.Graph
