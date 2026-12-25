module

public import FccHP.Levels

/-! A long alternating prefix after every unmarked H forces a bend
near each such H. A fixed length of 512 suffices. -/
@[expose] public section
namespace FccHP

variable {x y n : Site} {L : ℕ}

/-- Two independent in-plane steps give an injective L by L square. -/
theorem square_lower (a : n ∈ tilts) {S : Finset Site}
    (inc : ∀ z ∈ box (2*L) x, dot z n = dot x n → z ∈ S) : L*L ≤ S.card := by
  obtain ⟨p,i,q,j,g,k,p1,p2,q1,q2⟩ := tilt_basis a
  let F (v : ℕ × ℕ) := x + (v.1 : ℤ) • p + (v.2 : ℤ) • q
  have bd : (Finset.range L ×ˢ Finset.range L).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn F
    · rintro ⟨r,s⟩ l
      simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at l
      apply inc
      · simp only [F,natCast_zsmul]
        exact box_mono (box_add (along_box i x r) (along_box j _ s)) (by omega)
      · simp only [F,dot_add,dot_zscale,g,k,Int.mul_zero,add_zero]
    · rintro ⟨r,s⟩ _ ⟨t,u⟩ _ eq
      have l := congrArg Prod.fst eq
      have m := congrArg (fun z : Site => z.2.1) eq
      simp [F,p1,p2,q1,q2] at l m
      exact Prod.ext l m
  simpa only [Finset.card_product,Finset.card_range] using bd

namespace Fold
variable {w : Word} {f : Fold w} {R T : ℕ}

theorem flat_capacity (c : f.Clean (30*L+30) x) (h : f.NoBend (30*L+30) x)
    (a : f.Interior x) (b : f.Flat n y) (by' : y ∈ f.black) (e : Adj x y)
    (l : 2 ≤ L) (good : ∀ z ∈ box (2*L) x, z ∉ (prefixSeeds w L).image f.pos) :
    L*L*L ≤ (2*(3*L)+1)*((2*(3*L)+1)*(2*4+1)) := by
  classical
  let I := (hs w).filter fun i => f.pos i ∈ box (2*L) x ∧ dot (f.pos i) n = dot x n
  have lower : L*L ≤ I.card := by
    rw [← Finset.card_image_of_injective I f.unique]
    apply square_lower b.1
    intro z near eq
    have u := a.plane b (adj_symm e) (c.shift (adj_box e)) (h.shift (adj_box e)) near eq.symm
    obtain ⟨i,g,rfl⟩ := Finset.mem_image.mp u.1
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨g,near,eq⟩,rfl⟩
  have launch (i : Idx w) (m : i ∈ I) : Prefix L i := by
    obtain ⟨_,near,eq⟩ := Finset.mem_filter.mp m
    have u := a.plane b (adj_symm e) (c.shift (adj_box e)) (h.shift (adj_box e)) near eq.symm
    obtain ⟨j,k,v⟩ := u.prefix (good _ near)
    exact f.unique k ▸ v
  apply (Nat.mul_le_mul_right _ lower).trans
  rw [← segment_count I launch,← Finset.card_image_of_injective _ f.unique]
  apply levels_bound (x := x) b.1
  intro z m
  obtain ⟨k,t,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨i,v,j⟩ := Finset.mem_biUnion.mp t
  obtain ⟨_,near,eq⟩ := Finset.mem_filter.mp v
  exact prefix_levels c h b by' e l (launch i v) near eq j

/-- Goodness and the absence of inadequate alternating prefixes are
local conditions on the actual fold and word. No slab hypothesis. -/
theorem bend_near (a : f.Interior x) (c : f.Clean 15390 x)
    (good : ∀ z ∈ box 1024 x, z ∉ (prefixSeeds w 512).image f.pos) :
    ∃ y ∈ box 15390 x, f.BendSite y := by
  by_contra! h
  obtain ⟨i,rfl,u⟩ := a.prefix (good _ (box_refl _ _))
  obtain ⟨j,m,b,o⟩ := f.prefix_head u (by decide)
  have e := f.step _ _ m
  have r := adj_box e
  obtain ⟨n,q⟩ := (c.shift (s := 2) r).clear.flat o b (h _ (box_mono r (by omega)))
  have k := flat_capacity (L := 512) c h a q b e (by decide) good
  exact (by decide : ¬ 512*512*512 ≤ (2*(3*512)+1)*((2*(3*512)+1)*(2*4+1))) k

/-- For every binary word, outside an explicit exceptional set, each
unmarked H sees parallel faces throughout the radius-R box. -/
theorem center_parallel {i : Idx w} (a : Center i) (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T)
    (out : f.pos i ∉ f.stripZone ((prefixSeeds w 512).image f.pos) R T) :
    ∃ d ∈ dirs, ∀ z ∈ box R (f.pos i), (f.opps z).Nonempty →
      ∃ e, (e = d ∨ e = -d) ∧ f.Uniform (box (3*T+4) (f.pos i)) z e := by
  obtain ⟨c,g⟩ := stripZone_clean out
  obtain ⟨y,m,b⟩ := bend_near (interior_of_center a c.here) (c.shrink (by omega))
    (fun _ l => g _ (box_mono l (by omega)))
  obtain ⟨d,k,_,l⟩ := nearby_parallel le out (box_mono m lo) b
  exact ⟨d,k,l⟩

end Fold
end FccHP
