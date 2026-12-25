module

public import CubicHP.Ordering

/-! Every packing supplies a disjoint placement of all strand cores
    in compiler order, with every required H plane covered. -/
@[expose] public section
namespace CubicHP.Graph
open Build
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)

theorem groups_perm (σ τ : Equiv.Perm (Fin g)) :
    ((List.finRange g).flatMap fun e => G.groupSources name (e,σ e,τ e)).Perm
      (G.strands name) := by
  have h := scatter (List.finRange g) (fun e => G.dataStrand name .AB (σ e))
    (fun e => G.dataStrand name .BC (τ e)) (G.acStrand name) (idle M w)
  rw [List.length_finRange] at h
  apply h.trans
  refine List.Perm.append (List.Perm.append (List.Perm.append
    (reorder σ (G.dataStrand name .AB)) (reorder τ (G.dataStrand name .BC))) ?_)
    (List.Perm.refl _)
  rw [List.ofFn_eq_map]
  exact List.Perm.refl _

theorem placement (pos : 0 < w) {p : Finset (EdgeTriple g)} (pack : G.Packing p) :
    ∃ ts, Parked g (K w*M) {a | Bound g a} ts ∧ ts.map Placed.source = G.strands name ∧
      ∀ t ∈ p, Covered ts t.1 M w := by
  obtain ⟨σ,τ,align⟩ := pack.permutations
  let key (e : Fin g) : EdgeTriple g := (e,σ e,τ e)
  have one (e : Fin g) := G.group_exists name pos (key e) (key e ∈ p) (pack.valid _)
  choose group park src cov using one
  let order := (List.finRange g).flatMap group
  have ok : Parked g (K w*M) {a | Bound g a} order :=
    (park_many (List.finRange g) region group (fun i _ => park i)
      (fun _ _ _ _ ne => regions ne) (List.nodup_finRange g)).mono (by
        rintro a ⟨i,_,m|⟨k,rfl⟩⟩
        · exact base_bound (e := i) m
        · exact beyond_bound i k)
  have rearrange : (order.map Placed.source).Perm (G.strands name) := by
    simp only [order,List.map_flatMap,src]
    exact G.groups_perm name σ τ
  obtain ⟨ts,perm,h⟩ := lift_order rearrange
  refine ⟨ts,ok.perm perm,h,?_⟩
  intro t ht a ma y my
  have same : key t.1 = t := Prod.ext rfl (Prod.ext (align _ ht).1 (align _ ht).2)
  have hit := cov t.1 (same.symm ▸ ht) a ma y my
  have m : (Letter.H,y,a) ∈ contents order := by
    obtain ⟨s,hs,q⟩ := List.mem_flatMap.mp hit
    exact List.mem_flatMap.mpr ⟨s,List.mem_flatMap.mpr ⟨t.1,List.mem_finRange _,hs⟩,q⟩
  exact (perm.flatMap_right Placed.piece).mem_iff.mp m

end CubicHP.Graph
