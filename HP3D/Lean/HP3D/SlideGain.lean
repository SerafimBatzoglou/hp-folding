module

public import HP3D.Across

/-! The three families of credits coexist on a single physical sheet. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset Profile
open scoped Classical
noncomputable section

open Way
def faceY (p : Site) : ℤ := p.1+p.2.1-p.2.2

theorem face_site (p : Cell) : faceY (site p) = 2*p 1 := by
  simp only [faceY,site]; omega

variable (s : Slide) (a : Gaps) (r : ℕ)

def same := s.refunds a r ∪ s.upright a r
def other := s.lateral a r flat ∪ s.lateral a r tilt ∪ s.lateral a r high

theorem same_y {e : Bond} (u : e ∈ s.same a r) : faceY e.1 = faceY e.2 := by
  rcases mem_union.mp u with b|b <;> obtain ⟨i,l,rfl⟩ := mem_image.mp b
  · simp only [old,station,upper,face_site,py]
  have c := (s.target_ok (active_ok (deep_ok (tower_mem l).1))).2.2.1
  simp only [Function.comp_apply,old,station,face_site,py,nextZ,c]

theorem other_y {e : Bond} (u : e ∈ s.other a r) : faceY e.1 ≠ faceY e.2 := by
  have t (w : Way) (l : e ∈ s.lateral a r w) : faceY e.1 ≠ faceY e.2 := by
    obtain ⟨i,b,rfl⟩ := mem_image.mp l
    have c := (peer_info (mem_filter.mp b).2.1 w).1
    simp only [Function.comp_apply,old,station,face_site,py,c]; omega
  exact (mem_union.mp u).elim (fun h => (mem_union.mp h).elim (t flat) (t tilt)) (t high)

theorem divided : Separate (s.same a r) (s.other a r) := by
  intro e h
  exact ⟨fun l => s.other_y _ _ l (s.same_y _ _ h),
    fun l => s.other_y _ _ l (s.same_y _ _ h).symm⟩

def extra := 2*(s.tower a r false).card + 2*(s.tower a r true).card +
  (s.facing a r flat).card + (s.facing a r tilt).card + (s.facing a r high).card

theorem other_count : (s.other a r).card =
    (s.facing a r flat).card + (s.facing a r tilt).card + (s.facing a r high).card := by
  rw [other,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨s.lateral_disjoint _ _ (by decide),s.lateral_disjoint _ _ (by decide)⟩),
    card_union_of_disjoint (s.lateral_disjoint _ _ (by decide))]
  simp only [lateral,count_claims _ _ old_inj]

variable {s a r} {B : Finset Site}

theorem full_payment (h : r+s.len ≤ a.length) (u : ∀ k ≤ s.last, s.checked a r k B) :
    4*(s.winners a r).card + s.extra a r ≤ volume (s.deleted a r) +
      volume (B \ s.plane) + 2*links (B \ s.plane) (s.plane \ s.deleted a r) := by
  have p := restored h u
  have v := s.separate_vertical a r
  have z : Directed (s.same a r) (s.deleted a r) :=
    p.indirect.join (vertical_old h) v
  have t := z.with_extra (union_subset (union_subset (lateral_bonds h flat)
    (lateral_bonds h tilt)) (lateral_bonds h high)) (s.divided _ _)
  have b := (vertical_moved h u).volume_le
  rw [same,card_union_of_disjoint v.disjoint] at t
  change 2*((s.refunds a r).card+(s.upright a r).card) + (s.other a r).card ≤ _ at t
  rw [refunds,upright,count_claims _ _ old_inj,count_claims _ _ old_inj,other_count] at t
  rw [outside,count_claims _ _ moved_inj] at b
  have := p.direct
  have := card_filter_add_card_filter_not (s:=s.winners a r) (fun i => upper i ∈ s.deleted a r)
  unfold extra; omega

theorem full_gain (h : r+s.len ≤ a.length) :
    let b := Profile.segment a r s.len
    7*s.len + 2*positives b + 4*(s.winners a r).card + s.extra a r ≤
      2*value 6 b + 18*(s.deleted a r).card + 36*(s.w+s.N) := by
  obtain ⟨B,g,u⟩ := earns_sites h
  have := full_payment h u
  have := loss_identity (s.deleted_sub a r) (keep_all h u) (fun _ e => max_degree e)
  have := s.plane_min
  have := Profile.size h
  unfold credit gain price at g
  dsimp only
  omega

theorem extra_score (h : r+s.len ≤ a.length) :
    let b := Profile.segment a r s.len
    7*(s.len:ℝ) + 2*positives b + s.extra a r ≤
      2*value 6 b + (∑ i ∈ s.grid, s.pay a r i) + 36*s.w + 54*s.N := by
  have t : 7*(s.len:ℝ) + 2*positives (Profile.segment a r s.len) +
      4*(s.winners a r).card + s.extra a r ≤
      2*value 6 (Profile.segment a r s.len) + 18*(s.deleted a r).card + 36*(s.w+(s.N:ℝ)) := by
    exact_mod_cast full_gain h
  dsimp only
  linarith only [sum_pay h,t]

end
end HP3D.Lower.Slide
