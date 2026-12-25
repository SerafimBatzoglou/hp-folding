module

public import CubicHP.Spoke

/-! One supply row in an unrestricted fold, with its three actual
    occurrences, two exclusive owners and forward five-lane law. -/
@[expose] public section
namespace CubicHP
open Spell
variable {g m B n : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {gs : List Gate} {ds : List ℕ} {i j k : Idx (word g m ss)}

namespace Row
variable (z : Row B gs ds)

structure Frame (z : Row B gs ds) (f : Fold (word g m ss)) (n : ℕ)
    (i j k : Idx (word g m ss)) : Prop where
  firstAt : Occurs i n ⟨false,ds⟩ z.first
  returnAt : Occurs j n ⟨false,ds⟩ z.back
  thirdAt : Occurs k n ⟨false,ds⟩ z.third
  clear : Clear f (100*B+200) (f.pos j)
  firstSide : Spoke f i j
  thirdSide : Spoke f k j
  distinct : i ≠ k
  next : ∃ q, FiveLane f (f.pos j + -axisAt f j) (-axisAt f j) q

theorem frame (role : Roles B ss) (h : ss[n]? = some ⟨false,ds⟩)
    (hit : Occurs j n ⟨false,ds⟩ z.back) (c : Clear f (100*B+200) (f.pos j)) :
    ∃ i k, z.Frame f n i j k := by
  obtain ⟨i,hi⟩ := occurs_at g m h (z.order.1.le.trans (z.order.2.1.le.trans z.order.2.2))
  obtain ⟨k,hk⟩ := occurs_at g m h z.order.2.2
  have hub := hit.hub role z.is_return
  have p := z.margin (o := origin g m ss n ⟨false,ds⟩) hit.coord c.ready
  obtain ⟨a,b⟩ := z.wings role (at_origin g m h) p
  refine ⟨i,k,hi,hit,hk,c,
    spoke_of_wing a hi.coord hit.coord (hi.leaf rfl z.outer_even.1) hub,
    spoke_of_wing b hk.coord hit.coord (hk.leaf rfl z.outer_even.2) hub,
    ?_,hit.forward role hub c.weaken⟩
  rintro rfl
  exact (z.order.1.trans z.order.2.1).ne (hi.unique hk).2.2

theorem return_near {y : Row B gs ds} {d : ℕ} (lo : y.level ≤ z.level+d)
    (hi : z.level ≤ y.level+d) :
    y.back ≤ z.back+(3*d+4*B) ∧ z.back ≤ y.back+(3*d+4*B) := by
  have := z.bounds
  have := z.order
  have := y.bounds
  have := y.order
  omega

end Row
namespace Graph
variable {g M w : ℕ} {G : Graph g} {name : Vertex → Name M w}
  {p : Fin g × Fin M} {f : Fold (G.word name)} {j : Idx (G.word name)}

theorem Reference.frame (pos : 0 < w) (h : G.Reference name p j)
    (c : Clear f (100000*K w) (f.pos j)) (z : G.SupplyRow name p.1)
    (lo : K w*p.2.val ≤ z.level) (hi : z.level ≤ K w*p.2.val+K w) :
    ∃ i u k, z.Frame f (2*g+p.1.val) i u k ∧ f.pos u ∈ box (286*K w) (f.pos j) := by
  obtain ⟨y,eq,hit⟩ := h
  obtain ⟨u,hu⟩ := occurs_at g (K w*M) (G.ac_at name p.1) (z.order.2.1.le.trans z.order.2.2)
  obtain ⟨a,b⟩ := z.return_near (y := y) (d := K w) (by omega) (by omega)
  have bounds : ∀ q ∈ (G.acStrand name p.1).gates, q ≤ 4 := (supply_rated _ _).range
  have near := hit.near hu f bounds a b
  rw [show 26*(3*K w + 4*(2*K w)) = 286*K w by omega] at near
  have := K_pos w
  obtain ⟨i,k,r⟩ := z.frame (G.roles name pos) (G.ac_at name p.1) hu (c.near near)
  exact ⟨i,u,k,r,near⟩

theorem Survives.frames (pos : 0 < w) (h : G.Survives name f p) :
    ∃ j, G.Reference name p j ∧ Clear f (100000*K w) (f.pos j) ∧
      ∀ t ≤ K w, ∃ z : G.SupplyRow name p.1, ∃ i u k,
        z.level = K w*p.2.val+t ∧ z.Frame f (2*g+p.1.val) i u k ∧
        f.pos u ∈ box (286*K w) (f.pos j) := by
  obtain ⟨_,j,r,c⟩ := h
  refine ⟨j,r,c,?_⟩
  intro t ht
  have lay : Layout (2*K w) (G.plan name p.1) (G.acStrand name p.1).gates :=
    supply_layout _ _ pos
  have lt : K w*p.2.val+t ≤ (G.plan name p.1).length := by
    have le := Nat.mul_le_mul_left (K w) p.2.isLt
    rw [Nat.mul_succ] at le
    rw [plan,supplyPlan,schedule_length]
    omega
  obtain ⟨z,e⟩ := lay.row lt
  have eq : z.level = K w*p.2.val+t := e.symm
  obtain ⟨i,u,k,d,near⟩ := r.frame pos c z (by omega) (by omega)
  exact ⟨z,i,u,k,eq,d,near⟩

end Graph
end CubicHP
