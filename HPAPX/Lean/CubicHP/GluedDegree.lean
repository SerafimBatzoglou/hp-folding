module

public import CubicHP.CornerDegree

/-! Split the incidence count over the at most six copies of a
    boundary vertex. Shared edges only decrease the total. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

def Bounded := ∀ (h : Fin 3) (x : Fin n),
  (Finset.univ.filter (fun i => S i h = x)).card ≤ 6

theorem vertex_key {t u : Fin p} {a b : Fin 3 × Fin 12} (e : vertex S t a = vertex S u b) :
    a = b ∧ corner S t a.2 = corner S u b.2 := by
  have showKey (r : Fin p) (c : Fin 3 × Fin 12) :
      (match vertex S r c with
       | .A x => ((0 : Fin 3),x)
       | .B x => (1,x)
       | .C x => (2,x)) = (c.1,corner S r c.2) := by
    unfold vertex
    have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cases3 c.1 with h|h|h <;> rw [h] <;> rfl
  have eq := (showKey t a).symm
  rw [e,showKey,Prod.mk.injEq] at eq
  exact ⟨Prod.ext eq.1 (corner_key S eq.2).1,eq.2⟩

theorem owners (h : Bounded S) (t : Fin p) (a : Fin 12) :
    ∃ U : Finset (Fin p), U.card ≤ 6 ∧
      ∀ u, corner S t a = corner S u a → u ∈ U := by
  rcases cases_pos (d := 6) a with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨{t},by simp,fun _ e => Finset.mem_singleton.mpr ((corner_key S e).2 i.isLt).symm⟩
  · exact ⟨_,h (part i) (S t (part i)),fun u e =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,((outer_iff S (a := i)).mp e).symm⟩⟩

variable {S}
theorem degree (C : Covered S) (h : Bounded S) : (graph C).degreeBound 36 := by
  intro v
  let T := (streams (count p n 27) 1).filter (fun i => (graph C).vertexAt i = v)
  change T.card ≤ 36
  by_cases empty : T = ∅
  · simp [empty]
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨t,a,rfl⟩ := wraps C x
  have eq := (Finset.mem_filter.mp hx).2
  rw [endpoint] at eq
  obtain ⟨U,size,hit⟩ := owners S h t (coord a).2
  have sub : T ⊆ U.biUnion (fun u => (incidences (coord a)).image (wrap S u)) := by
    intro y hy
    obtain ⟨u,b,rfl⟩ := wraps C y
    have f := (Finset.mem_filter.mp hy).2
    rw [endpoint] at f
    obtain ⟨m,w⟩ := vertex_key S (eq.trans f.symm)
    rw [← m] at w
    exact Finset.mem_biUnion.mpr ⟨u,hit _ w,Finset.mem_image.mpr
      ⟨b,Finset.mem_filter.mpr ⟨mem_streams _,m.symm⟩,rfl⟩⟩
  refine ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans ?_
  have top : (incidences (coord a)).card ≤ 6 := six_inc _ _
  refine (Finset.sum_le_sum (g := fun _ => 6)
    (fun i _ => Finset.card_image_le.trans top)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

end CubicHP.Patch
