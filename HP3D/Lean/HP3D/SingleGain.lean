module

public import HP3D.RepairSites

/-! Apply the two-contact refund to the alternating sheet.
All decisions are on a common index set of nominal stations. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset
open scoped Classical
noncomputable section
variable (s : Slide)

def Gone (a : Gaps) (r : ℕ) (i : Ix) :=
  ¬s.band i.2 ∨ s.Fell a r i.1 i.2

def Saved (a : Gaps) (r : ℕ) (i : Ix) :=
  s.interior i ∧ s.Fell a r i.1 i.2 ∧ s.lookup oneNext a r i.1 i.2

def deleted (a : Gaps) (r : ℕ) := (s.grid.filter (s.Gone a r)).image old
def winners (a : Gaps) (r : ℕ) := s.grid.filter (s.Saved a r)

variable {s} {a : Gaps} {r : ℕ} {i : Ix} {B : Finset Site}

theorem deleted_mem : old i ∈ s.deleted a r ↔ i ∈ s.grid ∧ s.Gone a r i := by
  simp [deleted,old_inj.eq_iff]

theorem deleted_sub (s : Slide) (a : Gaps) (r : ℕ) : s.deleted a r ⊆ s.plane := by
  rw [s.plane_eq]
  exact image_mono old (filter_subset ..)

theorem retained_free (e : s.Saved a r i) : retained i ∉ s.deleted a r := by
  obtain ⟨g,⟨j,l,p,d⟩,_⟩ := e
  have hk : i.1 ≤ s.last := by unfold interior at g; unfold last; omega
  have t := internal hk (inner_ok g) p
  have v : ¬s.Fell a r i.1 (later i.1 i.2) := by
    have y : (s.frame i.1).port (j+1:ℕ) = later i.1 i.2 := by rw [s.next_port,p]; rfl
    rw [fell_at t y,skipped,d]; simp
  intro h
  obtain ⟨⟨k,x⟩,f,w⟩ := mem_image.mp h
  have u := site_injective w
  have b : color k = color i.1 := congrFun u 1
  have c : level k = level i.1 := congrFun u 2
  have q : (x:ℤ) = later i.1 i.2 := congrFun u 0
  have y := (mem_filter.mp f).2
  change ¬s.band x ∨ s.Fell a r k x at y
  rw [unique b c,q] at y
  exact v (y.resolve_left (not_not.mpr (inner_ok g).2))

theorem keep_all (h : r+s.len ≤ a.length)
    (u : ∀ k ≤ s.last, s.checked a r k B) : s.plane \ s.deleted a r ⊆ B := by
  intro z e
  obtain ⟨l,b⟩ := mem_sdiff.mp e
  rw [s.plane_eq] at l
  obtain ⟨i,v,rfl⟩ := mem_image.mp l
  rw [deleted_mem,not_and] at b
  have g := b v
  unfold Gone at g
  push Not at g
  have j := (grid_mem.mp v).1
  exact present h j (u _ j) g.1 g.2

theorem restored (h : r+s.len ≤ a.length) (u : ∀ k ≤ s.last, s.checked a r k B) :
    Restored (s.winners a r) old moved retained upper s.plane B (s.deleted a r) := by
  refine ⟨?_,?_,?_,fun _ l => upper_in (mem_filter.mp l).2.1,
    fun i _ => regular i,fun i _ => recovered i,fun i _ => refund i,
    old_inj.injOn,moved_inj.injOn,fun i _ => different i,fun i _ j _ => no_reverse i j⟩
  · intro i f
    obtain ⟨l,_,v,_⟩ := mem_filter.mp f
    exact deleted_mem.mpr ⟨l,.inr v⟩
  · intro i f
    obtain ⟨l,g,v,d⟩ := mem_filter.mp f
    have j := (grid_mem.mp l).1
    exact mem_sdiff.mpr ⟨(saved_at h j (u _ j) (inner_ok g) v d).1,moved_not _ _⟩
  intro i f
  have e := (mem_filter.mp f).2
  exact mem_sdiff.mpr ⟨retained_in e.1,retained_free e⟩

theorem earns_sites (h : r+s.len ≤ a.length) :
    ∃ B, credit (Profile.segment a r s.len) B ≤ 10*gain 6 (Profile.segment a r s.len) + 176280 ∧
      (∀ k ≤ s.last, s.checked a r k B) := by
  obtain ⟨C,g,u⟩ := alternating h
  obtain ⟨B,e,l⟩ := g.earns
  exact ⟨B,l,fun k v i b => (u k v i b).trans (e k v)⟩

theorem single_gain (h : r+s.len ≤ a.length) :
    let b := Profile.segment a r s.len
    7*s.len + 2*positives b + 4*(s.winners a r).card ≤
      2*value 6 b + 18*(s.deleted a r).card + 36*(s.w+s.N) := by
  obtain ⟨B,g,u⟩ := earns_sites h
  have l := (restored h u).loss (s.deleted_sub _ _) (keep_all h u)
    (fun _ e => max_degree e)
  have := s.plane_min
  have := Profile.size h
  unfold credit gain price at g
  dsimp only
  omega

end
end HP3D.Lower.Slide
