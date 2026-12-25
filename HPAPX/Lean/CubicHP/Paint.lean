module

public import CubicHP.MatchingLoss

/-! Given a matching, select all V faces in matched gadgets and
    all U faces elsewhere. No two chosen faces reuse an edge. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

def paint (M : Finset (Fin p)) : Pack p n :=
  Finset.univ.biUnion fun t =>
    if t ∈ M then Finset.univ.image (V S t)
    else (Finset.univ.filter (fun i : Fin 33 => i.val < 27)).image (U S t)

variable {S} {M : Finset (Fin p)}

theorem painted {x} : x ∈ paint S M ↔
    ∃ t i, (t ∈ M ∧ x = V S t i) ∨ (t ∉ M ∧ i.val < 27 ∧ x = U S t i) := by
  constructor
  · intro hx
    obtain ⟨t,_,h⟩ := Finset.mem_biUnion.mp hx
    split at h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨t,i,.inl ⟨by assumption,rfl⟩⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ⟨t,i,.inr ⟨by assumption,(Finset.mem_filter.mp hi).2,rfl⟩⟩
  · rintro ⟨t,i,h⟩
    refine Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,?_⟩
    rcases h with ⟨a,rfl⟩|⟨a,b,rfl⟩ <;> simp only [a,↓reduceIte]
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩,rfl⟩

theorem matched_edge (h : Matching S M) {t u : Fin p} (a : t ∈ M) (b : u ∈ M)
    (i : Fin 33) (e : edge S t i = edge S u i) : t = u := by
  rcases cases_pos (d := 27) i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact (edge_key S e).2 j.isLt
  · exact h (part j) a b ((rim_iff S (a := j)).mp e)

theorem paint_inj (h : Matching S M) (c : Cut) :
    Set.InjOn (ref (g := count p n 27) c) ↑(paint S M) := by
  intro x hx y hy
  obtain ⟨t,i,⟨a,rfl⟩|⟨a,low,rfl⟩⟩ := painted.mp hx <;>
    obtain ⟨u,j,⟨b,rfl⟩|⟨b,small,rfl⟩⟩ := painted.mp hy <;>
    simp only [refU,refV] <;> intro e
  · have eq := congrArg (back c) (edge_key S e).1
    rw [bf,bf] at eq
    subst j
    rw [matched_edge h a b _ e]
  · exact (b ((edge_key S e.symm).2 small ▸ a)).elim
  · exact (a ((edge_key S e).2 low ▸ b)).elim
  · rw [(edge_key S e).1,(edge_key S e).2 low]

theorem paint_packing (C : Covered S) (h : Matching S M) : (graph C).Packing (paint S M) := by
  refine ⟨?_,paint_inj h .ac,paint_inj h .ab,paint_inj h .bc⟩
  intro x hx
  obtain ⟨t,i,⟨_,rfl⟩|⟨_,m,rfl⟩⟩ := painted.mp hx
  · exact global_triangle C _ (active i)
  · exact global_triangle C _ (idle i m)

end CubicHP.Patch
