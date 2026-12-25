module
public import TriAPX.Stops

/-! The orientation cannot change at any of the six stops.
Control the distance from the center even on the wrapping part. -/
@[expose] public section
namespace TriAPX.Stops
open Finset
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

theorem oriented (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) :
    (∀ i, W.dir (i+1) = W.dir i + 1) ∨
    (∀ i, W.dir i = W.dir (i+1) + 1) := by
  have lock : ∀ i j k : Ray, i ≠ k → NextRay i j → NextRay j k →
      (j = i+1 ↔ k = j+1) := by decide +kernel
  let F := fun i : Ray => W.dir (i+1) = W.dir i+1
  have step (i : Ray) : F i ↔ F (i+1) := by
    have ne : W.dir i ≠ W.dir (i+1+1) := fun e =>
      (show ∀ j : Ray, j ≠ j+1+1 by decide +kernel) i (W.dir.injective e)
    exact lock _ _ _ ne (W.neighbors s per i) (W.neighbors s per (i+1))
  have a : F 0 ↔ F 1 := step 0
  have b : F 0 ↔ F 2 := a.trans (step 1)
  have c : F 0 ↔ F 3 := b.trans (step 2)
  have e : F 0 ↔ F 4 := c.trans (step 3)
  have f : F 0 ↔ F 5 := e.trans (step 4)
  have same (i) : F 0 ↔ F i := by
    fin_cases i
    · rfl
    · exact a
    · exact b
    · exact c
    · exact e
    exact f
  by_cases t : F 0
  · exact .inl (fun i => (same i).mp t)
  exact .inr (fun i => (W.neighbors s per i).resolve_left (mt (same i).mpr t))

def liftTime (n : ℕ) : ℤ :=
  if n < W.time 0 then (n : ℤ) + C.len else n

/-- A sample of the circuit comes from an actual part. Its two
distances to the witnesses are bounded separately by the elapsed
time and by the time remaining. -/
def OnPart (n : ℕ) (i : Ray) (t : ℤ) :=
  W.liftTime n = (W.time i : ℤ) + t ∧ 0 ≤ t ∧ t ≤ W.gap i ∧
  gauge (C.p n-C.p (W.time i)) ≤ t ∧
  gauge (C.p n-C.p (W.time (i+1))) ≤ W.gap i-t

theorem locate {n : ℕ} (hn : n < C.len) : ∃ i t, W.OnPart n i t := by
  have wrap : W.gap 5 = (W.time 0 : ℤ) - W.time 5 + C.len := by
    rw [gap,ite_eq_left rfl,show (5+1 : Ray) = 0 by decide]
  by_cases lo : n < W.time 0
  · refine ⟨5,(n : ℤ)+C.len-W.time 5,?_⟩
    rw [OnPart,liftTime,ite_eq_left lo,wrap,show (5+1 : Ray) = 0 by decide]
    have a := C.travel (W.bound 5).le le_rfl
    rw [C.loop,gauge_flip] at a
    have b := C.travel (Nat.zero_le n) hn.le
    rw [gauge_flip] at b
    have c := C.travel lo.le (W.bound _).le
    have := gauge_triangle (C.p n) (C.p 0) (C.p (W.time 5))
    have := W.bound 5
    omega
  by_cases hi : W.time 5 ≤ n
  · refine ⟨5,(n : ℤ)-W.time 5,?_⟩
    rw [OnPart,liftTime,ite_eq_right lo,wrap,show (5+1 : Ray) = 0 by decide]
    have a := C.travel hn.le le_rfl
    rw [C.loop] at a
    have b := C.travel (Nat.zero_le _) (W.bound 0).le
    have c := C.travel hi hn.le
    rw [gauge_flip] at c
    have := gauge_triangle (C.p n) (C.p 0) (C.p (W.time 0))
    omega
  let T := univ.filter fun i => W.time i ≤ n
  have ne : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  obtain ⟨i,m,top⟩ := exists_max_image T W.time ne
  have low := (mem_filter.mp m).2
  have e : i ≠ 5 := fun t => hi (t ▸ low)
  have high : n ≤ W.time (i+1) := by
    by_contra! bad
    exact (W.forward e).not_ge (top _ (mem_filter.mpr ⟨mem_univ _,bad.le⟩))
  refine ⟨i,(n : ℤ)-W.time i,?_⟩
  rw [OnPart,liftTime,ite_eq_right lo,gap,ite_eq_right e]
  have a := C.travel low hn.le
  rw [gauge_flip] at a
  have := C.travel high (W.bound _).le
  omega

theorem passes {n : ℕ} (hn : n < C.len) : ∃ i : Ray,
    gauge (C.p (W.time i) - C.p n) +
    gauge (C.p n - C.p (W.time (i+1))) ≤ W.gap i := by
  obtain ⟨i,t,_,_,_,l,r⟩ := W.locate hn
  rw [gauge_flip] at l
  exact ⟨i,by omega⟩

include W in
theorem inner_clear (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) :
    Disjoint C.rim (ball (C.center R) (R-10000*d)) := by
  apply disjoint_left.mpr
  intro x hx small
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  rw [mem_ball] at small
  obtain ⟨i,hi⟩ := W.passes (mem_range.mp hn)
  have := s.sizes
  have t := hi.trans (W.upper (by omega) per i)
  have p := ((W.point i).detour (W.point (i+1)) (W.distinct i) (C.p n)).1
  omega

end TriAPX.Stops
