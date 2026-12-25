module
public import TriAPX.SkipPath

/-! Counting retained indices gives exact step time. Orient the
clock from the left endpoint, in either backbone order. -/
@[expose] public section
namespace TriAPX.Skips
open Finset
variable {w : Word} {f : Fold w} {l r i j : Idx w} (K : Skips f l r)

def prior (i : Idx w) := K.keep.filter (· < i)
def rank (i : Idx w) : ℤ := (K.prior i).card
def elapsed (i j : Idx w) := |K.rank j-K.rank i|

theorem monotone (lt : i ≤ j) : K.rank i ≤ K.rank j := by
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨m,t⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨m,lt_of_lt_of_le t lt⟩

theorem last (hi : i ∈ K.keep) (lt : i < j) :
    ∃ a ∈ K.keep, i ≤ a ∧ a < j ∧ ∀ t ∈ K.keep, a < t → j ≤ t := by
  have m : i ∈ K.prior j := mem_filter.mpr ⟨hi,lt⟩
  obtain ⟨a,ha,best⟩ := exists_max_image (K.prior j) id ⟨i,m⟩
  obtain ⟨v,e⟩ := mem_filter.mp ha
  exact ⟨a,v,best _ m,e,fun t ht u =>
    le_of_not_gt fun no => u.not_ge (best t (mem_filter.mpr ⟨ht,no⟩))⟩

theorem tick (hi : i ∈ K.keep) (lt : i < j)
    (gap : ∀ t ∈ K.keep, i < t → j ≤ t) : K.rank j = K.rank i + 1 := by
  have eq : K.prior j = insert i (K.prior i) := by
    ext t
    simp only [prior,mem_filter,mem_insert]
    constructor
    · rintro ⟨m,b⟩
      rcases lt_trichotomy t i with l|e|r
      · exact .inr ⟨m,l⟩
      · exact .inl e
      exact (b.not_ge (gap t m r)).elim
    rintro (rfl|⟨m,b⟩)
    · exact ⟨hi,lt⟩
    exact ⟨m,b.trans lt⟩
  rw [rank,eq,card_insert_of_notMem (by simp [prior]),Int.natCast_add,Int.natCast_one,rank]

theorem forward {j : Idx w} (hi : i ∈ K.keep) (hj : j ∈ K.keep) (le : i ≤ j) :
    gauge (f.pos j-f.pos i) ≤ K.rank j - K.rank i := by
  rcases le.eq_or_lt with eq|lt
  · rw [eq,sub_self,sub_self,show gauge 0 = 0 by decide +kernel]
  obtain ⟨a,m,h,k,gap⟩ := K.last hi lt
  have one := gauge_dir (K.unit m hj k gap)
  have before := forward hi m h
  have := K.tick m k gap
  have := gauge_triangle (f.pos j) (f.pos a) (f.pos i)
  omega
termination_by j.val
decreasing_by exact k

theorem distance (hi : i ∈ K.keep) (hj : j ∈ K.keep) :
    gauge (f.pos j-f.pos i) ≤ K.elapsed i j := by
  rw [elapsed,abs_eq_max_neg]
  rcases le_total i j with e|e
  · exact (K.forward hi hj e).trans (le_max_left ..)
  rw [gauge_flip]
  have := K.forward hj hi e
  omega

theorem between {a b : Idx w} (ord : (a = l ∧ b = r) ∨ (a = r ∧ b = l))
    (hi : i ∈ K.keep) : 0 ≤ K.elapsed a i ∧ K.elapsed a i ≤ K.elapsed a b := by
  have := K.monotone (K.bounds hi).1
  have := K.monotone (K.bounds hi).2
  rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [elapsed,abs_eq_max_neg] <;> omega

theorem speed {a : Idx w} (ord : a = l ∨ a = r) (hi : i ∈ K.keep) (hj : j ∈ K.keep) :
    gauge (f.pos j-f.pos i) ≤ |K.elapsed a j - K.elapsed a i| := by
  apply (K.distance hi hj).trans
  have := K.monotone (K.bounds hi).1
  have := K.monotone (K.bounds hi).2
  have := K.monotone (K.bounds hj).1
  have := K.monotone (K.bounds hj).2
  rcases ord with rfl|rfl <;> simp only [elapsed,abs_eq_max_neg] <;> omega

end TriAPX.Skips
