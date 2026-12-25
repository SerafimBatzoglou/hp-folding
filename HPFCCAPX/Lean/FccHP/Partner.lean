module

public import FccHP.Interface

/-! Consistent pairing forces the correct central edge even if a
construction starts at a flat point and later encounters a bend. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y d v p q z : Site} {B : Finset Site}

def partner (f : Fold w) (d x : Site) := if x ∈ f.black then x+d else x-d

theorem Paired.hit (a : f.Paired d x) : f.partner d x ∈ f.opps x := by
  unfold partner
  split
  · exact a.1 ‹_›
  · exact a.2 ‹_›

theorem Paired.back (a : f.Paired d x) : f.partner d (f.partner d x) = x := by
  have o := (f.mem_opps.mp a.hit).2
  by_cases b : x ∈ f.black
  · have e : f.partner d x = x+d := by simp [partner,b]
    rw [e] at o ⊢
    have n : x+d ∉ f.black := fun h => o (iff_of_true b h)
    simp [partner,n]
  · have e : f.partner d x = x-d := by simp [partner,b]
    rw [e] at o ⊢
    have m : x-d ∈ f.black := by
      by_contra n
      exact o (iff_of_false b n)
    simp [partner,m]

theorem Paired.center (a : f.Paired d x) (c : f.Clean 3 x)
    (near : ∀ t ∈ f.opps x, f.Paired d t) : f.opps x ⊆ fan x (f.partner d x) := by
  intro t h
  by_cases k : Touch (f.partner d x) t
  · rcases k with e|e
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem (mem_common.mpr ⟨(f.mem_opps.mp h).1,e⟩)
  obtain ⟨u,m,full⟩ := c.clear.separated a.hit h k
  have edge := mark_adj m
  have gu := (c.shift (s := 2) (adj_box edge)).clear
  have one := (gu.bend c.clear (adj_symm edge)).mpr full
  have pair := near u (f.marks_subset x m)
  have eq := pair.hit
  rw [one, Finset.mem_singleton] at eq
  have fixed := pair.back
  rw [eq] at fixed
  rw [fixed,← full]
  exact h

structure Uniform (f : Fold w) (B : Finset Site) (root d : Site) : Prop where
  clean : ∀ x ∈ B, f.Clean 3 x
  pair : ∀ x, f.Reach B root x → f.Paired d x

theorem Uniform.center (h : f.Uniform B z d) (r : f.Reach B z x)
    (margin : box 1 x ⊆ B) : f.opps x ⊆ fan x (f.partner d x) := by
  apply (h.pair _ r).center (h.clean x r.mem)
  exact fun _ o => h.pair _ (r.step (margin (adj_box (f.mem_opps.mp o).1)) o)

/-- A shared neighbor of the two parallel pairs connects them by mixed edges.
One of its two possible colors works through the H side and the other through P. -/
theorem axial_reach (b : Frame d v p q) (r : f.Reach B z x) (margin : box (1+1) x ⊆ B)
    (bx : x ∈ f.black) (by' : x+d ∉ f.black)
    (bu : x+v ∈ f.black) (bt : x+v+d ∉ f.black) : f.Reach B z (x+v) := by
  have mv : x+v ∈ box 1 x := adj_box (adj_add b.axis x)
  have m1 : box 1 x ⊆ B := fun _ h => margin (box_mono h (by decide))
  have u := m1 mv
  have t := margin (box_add mv (adj_box (adj_add b.normal _)))
  have y := m1 (adj_box (adj_add b.normal _))
  have a := m1 (adj_box (adj_add b.up _))
  obtain ⟨l,k⟩ := b.between x
  obtain ⟨xp,yp⟩ := mem_common.mp l
  obtain ⟨up,tp⟩ := mem_common.mp k
  by_cases bp : x+p ∈ f.black
  · have ry := r.step y (f.mem_opps.mpr ⟨adj_add b.normal _,fun e => by' (e.mp bx)⟩)
    have rp := ry.step a (f.mem_opps.mpr ⟨yp,fun e => by' (e.mpr bp)⟩)
    have rt := rp.step t (f.mem_opps.mpr ⟨adj_symm tp,fun e => bt (e.mp bp)⟩)
    exact rt.step u (f.mem_opps.mpr ⟨adj_symm (adj_add b.normal _),fun e => bt (e.mpr bu)⟩)
  · have rp := r.step a (f.mem_opps.mpr ⟨xp,fun e => bp (e.mp bx)⟩)
    exact rp.step u (f.mem_opps.mpr ⟨adj_symm up,fun e => bp (e.mpr bu)⟩)

theorem Uniform.axial (h : f.Uniform B z d) (b : Frame d v p q) (r : f.Reach B z x)
    (margin : box (1+1) x ⊆ B) (bx : x ∈ f.black) :
    x+v ∈ f.black ∧ f.Reach B z (x+v) := by
  have a := (h.pair _ r).1 bx
  have y := adj_box (adj_add b.normal x)
  have by' : x+d ∉ f.black := fun m => (f.mem_opps.mp a).2 (iff_of_true bx m)
  have l := h.center r (fun _ m => margin (box_mono m (by decide)))
  have ry := r.step (margin (box_mono y (by decide))) a
  have k := h.center ry (fun _ m => margin (box_add y m))
  rw [show f.partner d x = x+d by simp [partner,bx]] at l
  rw [show f.partner d (x+d) = x by simp [partner,by']] at k
  have bu : x+v ∈ f.black := by
    by_contra n
    have o := f.mem_opps.mpr (show Adj x (x+v) ∧ f.Opp x (x+v) from
      ⟨adj_add b.axis x,fun e => n (e.mp bx)⟩)
    exact b.orth ((touch_shift x d v).mp (fan_at (l o)))
  have bt : x+v+d ∉ f.black := by
    intro m
    have e := (adj_translate d _ _).mpr (adj_add b.axis x)
    have o := f.mem_opps.mpr (show Adj (x+d) (x+v+d) ∧ f.Opp (x+d) (x+v+d) from
      ⟨e,fun e' => by' (e'.mpr m)⟩)
    have j := touch_symm (fan_at (k o))
    rw [← touch_sub (x+v),add_sub_cancel_left,show x-(x+v) = -v by abel] at j
    exact b.orth' j
  exact ⟨bu,axial_reach b r margin bx by' bu bt⟩

end FccHP.Fold
