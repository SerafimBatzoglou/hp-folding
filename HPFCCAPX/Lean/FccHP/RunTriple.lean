module

public import FccHP.RunClock

/-! The middle pass reverses in the middle lane. The only extra
bonds are the two PP turns of the excursion. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits : ℕ} {pos : 0 < bits}
  {p d s t n e : ℕ} {u v a b c z : ℤ} {xs ys : List (Tag (period bits))}

theorem strand_back {q k M : ℕ} (L : Alphabet q k M) (xs : List (Tag q)) :
    L.strand (backwards xs) = (L.strand xs).reverse := by
  induction xs with
  | nil => simp [backwards]
  | cons a xs ih =>
    rw [backwards,List.reverse_cons,List.map_append,List.map_singleton,strand_append,
      strand_cons,strand_nil,List.append_nil,L.visit_flip,strand_cons,List.reverse_append]
    rw [← ih]; rfl

def line3 (a b c : ℤ) : Lanes := fun _ z => z = a ∨ z = b ∨ z = c
def beside (a b : ℤ) := a+1=b ∨ b+1=a

theorem run_three (first : Run pos u d s e a a xs (lane a))
    (second : Run pos u d s e b b xs (lane b))
    (third : Run pos u d s e c c xs (lane c))
    (ab : beside a b) (bc : beside b c) (ac : a ≠ c) :
    Run pos u d s e a c (xs ++ backwards xs ++ xs) (line3 a b c) := by
  obtain ⟨I,i,A⟩ := first
  obtain ⟨J,j,B⟩ := second
  obtain ⟨K,k,C⟩ := third
  have right : Near (leave pos u d e a) (leave pos u d e b) := by
    rcases ab with h|h
    · rw [← h]; exact (board pos).turn_finish _ _ _
    · rw [← h]; exact adj_symm ((board pos).turn_finish _ _ _)
  have left : Near (enter pos u d s b) (enter pos u d s c) := by
    rcases bc with h|h
    · rw [← h]; exact (board pos).turn_start _ _ _
    · rw [← h]; exact adj_symm ((board pos).turn_start _ _ _)
  have atLane (v) (x) (l : Region u d s e (lane v) x) : x.2.2 = v := by
    obtain ⟨_,_,_,_,eq,rfl⟩ := l
    exact eq
  have sep : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro x m n
    have := atLane _ _ ((i x).mp m)
    have := atLane _ _ ((j x).mp n)
    unfold beside at ab
    omega
  have dis : Disjoint (I∪J) K := by
    apply Finset.disjoint_left.mpr
    intro x m n
    have := atLane _ _ ((k x).mp n)
    unfold beside at bc
    rcases Finset.mem_union.mp m with m|m
    · have := atLane _ _ ((i x).mp m); omega
    · have := atLane _ _ ((j x).mp m); omega
  refine ⟨I∪J∪K,?_,?_⟩
  · intro x
    rw [Finset.mem_union,Finset.mem_union,i,j,k]
    constructor
    · rintro ((⟨t,z,l,r,h,e'⟩|⟨t,z,l,r,h,e'⟩)|⟨t,z,l,r,h,e'⟩)
      · exact ⟨t,z,l,r,.inl h,e'⟩
      · exact ⟨t,z,l,r,.inr (.inl h),e'⟩
      · exact ⟨t,z,l,r,.inr (.inr h),e'⟩
    · rintro ⟨t,z,l,r,h|h|h,e'⟩
      · exact .inl (.inl ⟨t,z,l,r,h,e'⟩)
      · exact .inl (.inr ⟨t,z,l,r,h,e'⟩)
      · exact .inr ⟨t,z,l,r,h,e'⟩
  · rw [strand_append,strand_append,strand_back]
    exact (A.join B.reverse sep right).join C dis left

end FccHP.Stack
