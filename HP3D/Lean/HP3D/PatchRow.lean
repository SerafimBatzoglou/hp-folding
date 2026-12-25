module

public import HP3D.Jobs

/-! A row tiled by single-gap and paired jobs. A middle station
not listed in a job's stock remains available to another row. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Job

def domain (y : ℤ) (p : Path) (b : Jobs) (i n : ℕ) :=
  {c | ∃ k, i ≤ k ∧ k ≤ n ∧ c ∈ (b k).block y (p k)}

def exclusive (p : Path) (b : Jobs) (n : ℕ) :=
  ∀ i ≤ n, ∀ j ≤ n, ∀ t, (b i).has (p i) t → (b j).has (p j) t → i = j

variable {y : ℤ} {p : Path} {a : Gaps} {b : Jobs} {i j n : ℕ}

theorem no_overlap (h : valid y) (e : exclusive p b n) (u : i < j) (v : j ≤ n) :
    ∀ c ∈ insert (start y (p j)) ((b i).block y (p i)),
      c ∈ domain y p b j n → c = start y (p j) := by
  rintro c (f|l) ⟨k,r,s,d⟩
  · exact f
  obtain ⟨t,lt,a⟩ := owns l
  obtain ⟨w,lw,c⟩ := owns d
  obtain rfl := (conflict h h a c).2
  have := e _ (u.le.trans v) _ s _ lt lw
  omega

theorem Plan.chain (h : Plan a b) (g : valid y) (v : linear p)
    (e : exclusive p b a.length) (i : ℕ) (l : i ≤ a.length) (f : b i ≠ off) :
    ∃ B, Placed (slice a i a.length) (domain y p b i a.length)
      (start y (p i)) (start y (p a.length)) (7*(a.length-i)) B ∧
      ∀ k, i ≤ k → k ≤ a.length → report y (p k) (b k) ⊆ B := by
  rcases l.eq_or_lt with rfl|lt
  · have t : start y (p a.length) ∈ domain y p b a.length a.length :=
      ⟨_,le_rfl,le_rfl,Job.begins f _ _⟩
    have u : Wire (domain y p b a.length a.length)
        (start y (p a.length)) (start y (p a.length)) (span []) 0 := by
      refine ⟨_,Trace.zero t,?_,steps_any _ _⟩
      intro i hi j hj _
      have : span [] = 0 := rfl
      omega
    simp only [slice,Nat.sub_self,List.take_zero,Nat.mul_zero]
    refine ⟨_,endpoints [] u,?_⟩
    intro k v w
    rw [le_antisymm w v,h.last,report]; simp
  obtain ⟨j,r,s,w,idle,u⟩ := h.step g v lt f
  obtain ⟨B,q,z⟩ := h.chain g v e j s w
  have d := u.append q (no_overlap g e r s)
  rw [slice_add _ r.le s] at d
  refine ⟨_,d.mono ?_ (by omega) (Subset.refl _),?_⟩
  · rintro c ((rfl|m)|⟨k,lo,hi,m⟩)
    · exact ⟨_,r.le,s,Job.begins w _ _⟩
    · exact ⟨_,le_rfl,lt.le,m⟩
    exact ⟨k,r.le.trans lo,hi,m⟩
  intro k a1 a2
  rcases a1.eq_or_lt with rfl|u1
  · exact subset_union_left
  rcases lt_or_ge k j with u2|u2
  · simp [idle k u1 u2,report]
  exact (z _ u2 a2).trans subset_union_right
termination_by a.length-i
decreasing_by omega

theorem Plan.assemble (h : Plan a b) (g : valid y) (v : linear p)
    (e : exclusive p b a.length) :
    ∃ B, Placed a (domain y p b 0 a.length) (start y (p 0)) (start y (p a.length))
      (7*a.length) B ∧ ∀ k ≤ a.length, report y (p k) (b k) ⊆ B := by
  obtain ⟨B,d,u⟩ := h.chain g v e 0 (Nat.zero_le _) h.first
  simp only [slice,List.drop_zero,Nat.sub_zero,List.take_length] at d
  exact ⟨_,d,fun k => u k (Nat.zero_le _)⟩

end
end HP3D.Lower.Patch
