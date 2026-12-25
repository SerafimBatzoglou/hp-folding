module

public import CubicHP.Park

/-! Combine strand groups on disjoint transverse regions. -/
@[expose] public section
namespace CubicHP.Build
variable {g m : ℕ} {S T : Set Rail} {p q : List Placed}

theorem park_empty : Parked g m S [] := by
  constructor <;> simp [contents,Single]

theorem Parked.append (h : Parked g m S p) (k : Parked g m T q) (dis : Disjoint S T) :
    Parked g m (S ∪ T) (p ++ q) := by
  have ne {a b : Rail} (ha : a ∈ S) (hb : b ∈ T) : a ≠ b :=
    fun e => Set.disjoint_left.mp dis (e ▸ ha) hb
  have tips (f : Placed → Rail) (p1 : (p.map f).Nodup) (q1 : (q.map f).Nodup)
      (p2 : ∀ t ∈ p, f t ∈ S) (q2 : ∀ t ∈ q, f t ∈ T) :
      ((p ++ q).map f).Nodup := by
    rw [List.map_append,List.nodup_append]
    refine ⟨p1,q1,?_⟩
    intro a ha b hb
    obtain ⟨i,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hq,rfl⟩ := List.mem_map.mp hb
    exact ne (p2 i hp) (q2 j hq)
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with a|b
    · exact (h.legal t a).mono Set.subset_union_left
    · exact (k.legal t b).mono Set.subset_union_right
  · rw [contents_append]
    exact h.single.join k.single fun i hi j hj e =>
      ne (h.inside i hi).1 (k.inside j hj).1 (congrArg Prod.snd e)
  · exact tips _ h.starts k.starts (fun t ht => (h.legal t ht).left_mem)
      (fun t ht => (k.legal t ht).left_mem)
  · exact tips _ h.stops k.stops (fun t ht => (h.legal t ht).right_mem)
      (fun t ht => (k.legal t ht).right_mem)
  · intro c hc
    rw [contents_append,List.mem_append] at hc
    rcases hc with u|u
    · exact ⟨.inl (h.inside _ u).1,(h.inside _ u).2⟩
    · exact ⟨.inr (k.inside _ u).1,(k.inside _ u).2⟩
  · intro t ht c hc
    rw [contents_append,List.mem_append] at hc
    rcases List.mem_append.mp ht with a|a <;> rcases hc with u|u
    · exact h.clear _ a _ u
    · have z := (k.inside _ u).1
      exact ⟨fun e => (ne (h.legal _ a).left_mem z e.symm).elim,
        fun e => (ne (h.legal _ a).right_mem z e.symm).elim⟩
    · have z := (h.inside _ u).1
      exact ⟨fun e => (ne z (k.legal _ a).left_mem e).elim,
        fun e => (ne z (k.legal _ a).right_mem e).elim⟩
    · exact k.clear _ a _ u

end CubicHP.Build
