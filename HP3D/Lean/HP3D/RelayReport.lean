module

public import HP3D.RelayLegal

/-! Splitting a pair restores its central H. Only the old single-partner displacement may disappear from the list of credited sites. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

variable {s : Slide} {a : Gaps} {n k i : ℕ} {r : Schedule} {b : Chart} {B : Finset Site}

def atStart (s : Slide) (r : Schedule) (k : ℕ) (x : ℤ) :=
  ∃ i : ℕ, (s.frame k).port i = x ∧ (r k i).first

def restored (s : Slide) (r : Schedule) (z : Ix) := atStart s r z.1 z.2

def retired (s : Slide) (r : Schedule) :=
  (s.grid.filter (restored s r)).image moved

structure Valid (s : Slide) (a : Gaps) (n : ℕ) (r : Schedule) (b : Chart) : Prop where
  old : Legal s a n b
  typed : ∀ k ≤ s.last, Matches (s.localData a n k) (r k) (b k)
  links : Linked s r
  supplied : Supplied s r b
  band : ∀ k i, (r k i).first → s.band ((s.frame k).port i)

theorem Valid.legal (v : Valid s a n r b) : Legal s a n (update r b) :=
  v.supplied.legal v.old v.typed v.links

theorem report (x : ℤ) (p : Pos) (w : Role) :
    Job.report x p w.prior ⊆ Job.report x p w.output ∪
      (if w.first then {site (knob x (p+(1,0)))} else ∅) := by
  cases w <;> simp [Role.prior,Role.output,Role.first,Job.report,Duo.more]

theorem restored_at (h : n+s.len ≤ a.length) (v : Valid s a n r b) (q : Release.pays s (update r b) B)
    (hk : k ≤ s.last) {x : ℤ} (e : atStart s r k x) : station k x ∈ B := by
  obtain ⟨i,p,g⟩ := e
  have d := (v.typed k hk).forward i g
  have y := Role.pair_second d
  have t := ((v.typed k hk).typed i (Role.change_first g)).1
  rw [s.local_len h hk] at t
  have u : update r b k (i+1) ≠ .off := by
    rw [update,act,Role.edit,ite_eq_right (Role.change_second y)]
    rcases y with y|y <;> rw [y] <;> decide
  apply q k hk (i+1) t
  have w := Job.holds u (color k) (pathAt s k (i+1))
  rwa [path_start,s.at_end,p] at w

theorem previous_reports (v : Valid s a n r b) (q : Release.pays s (update r b) B) :
    Release.pays s b (B ∪ retired s r) := by
  intro k g i d
  refine Subset.trans ?_ (union_subset_union (q k g i d) (Subset.refl (retired s r)))
  by_cases e : r k i = .keep
  · rw [update,act,Role.edit,ite_eq_left e]
    exact subset_union_left
  have p := ((v.typed k g).typed i e).2
  rw [update,act,Role.edit,ite_eq_right e,p]
  refine (report _ _ _).trans (union_subset_union (Subset.refl _) ?_)
  split
  next u =>
    have z := v.band k i u
    let x := ((s.frame k).port i).toNat
    have h : (x:ℤ) = (s.frame k).port i := Int.toNat_of_nonneg (by unfold band at z; omega)
    rw [singleton_subset_iff]
    refine mem_image.mpr ⟨(k,x),mem_filter.mpr ⟨grid_mem.mpr ⟨g,?_⟩,⟨i,h.symm,u⟩⟩,?_⟩
    · change x < s.w
      unfold band at z; omega
    simp [moved,displaced,later,knob,pathAt,axis_plus (face k),h]
  exact empty_subset _

end Relay
end
end HP3D.Lower.Patch
