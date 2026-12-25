module

public import CubicHP.Footprint

/-! A triangle fills one complete five-lane stack including both
    caps. The three walks are jointly injective on all letters. -/
@[expose] public section
namespace CubicHP.Build
variable {b : Rail} {x : ℤ} {r u : Crew} {a d n s : List ℕ} {p : Trio}

theorem Installed.distinct (h : Installed b x r u a d n s p) (dis : (r.rails b).Nodup) :
    (u.rails b).Nodup :=
  (List.Perm.cons b h.perm).nodup_iff.mpr dis

theorem Installed.single (h : Installed b x r u a d n s p) (dis : (r.rails b).Nodup) :
    Single p.all := by
  have start := dis
  have stop := h.distinct dis
  simp only [Crew.rails,Crew.arms,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,not_false_eq_true,not_or] at start stop
  apply Single.perm _ h.footprint_perm.symm
  have left : Single (before b r x) :=
    rows_single _ _ (by simp [start.1.2.2.2])
  have right : Single (after b u (finish x n)) :=
    rows_single _ _ (by simp [Ne.symm stop.1.2.2.1])
  have mid := rows_single x (core n) dis
  have first : Single (before b r x ++ rows (r.rails b) x (core n)) := by
    refine left.join mid ?_
    rintro ⟨l,y,c⟩ m ⟨k,z,e⟩ t eq
    have := (before_mem m).2.2
    have := (stack_mem t).2.1
    exact (show y ≠ z by omega) (Prod.mk.inj eq).1
  refine first.join right ?_
  rintro ⟨l,y,c⟩ m ⟨k,z,e⟩ t eq
  have := (after_mem t).2.1
  have yz := (Prod.mk.inj eq).1
  rcases List.mem_append.mp m with m|m
  · have := (before_mem m).2.2
    unfold finish at *
    omega
  · have := (stack_mem m).2.2
    omega

theorem Installed.range (h : Installed b x r u a d n s p) {l : Letter} {y : ℤ} {c : Rail}
    (m : (l,y,c) ∈ p.all) : c ∈ r.rails b ∧ x-4 ≤ y ∧ y ≤ finish x n+4 := by
  have ins := h.footprint_perm.mem_iff.mp m
  simp only [footprint,List.mem_append] at ins
  rcases ins with (m|m)|m
  · obtain ⟨hc,lo,hi⟩ := before_mem m
    refine ⟨?_,lo,by unfold finish; omega⟩
    rcases hc with rfl|rfl <;> simp [Crew.rails,Crew.arms]
  · obtain ⟨hc,lo,hi⟩ := stack_mem m
    exact ⟨hc,by omega,by omega⟩
  · obtain ⟨hc,lo,hi⟩ := after_mem m
    refine ⟨?_,by unfold finish at *; omega,hi⟩
    apply (List.Perm.cons b h.perm).mem_iff.mp
    rcases hc with rfl|rfl <;> simp [Crew.arms]

theorem triangle_walk {M w : ℕ} (A B C : Name M w) (pos : 0 < w)
    (b : Rail) (x : ℤ) (r : Crew) (fit : r.Fits b) (dis : (r.rails b).Nodup) :
    ∃ u p, Installed b x r u (data .AB A B).gates (data .BC B C).gates
      (idle M w).gates (supply A C).gates p ∧ Single p.all := by
  obtain ⟨u,p,h⟩ := (triangle_program A B C pos).install b x r fit
  exact ⟨u,p,h,h.single dis⟩

end CubicHP.Build
