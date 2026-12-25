module

public import CubicHP.Climb

/-! Injectivity and steps along an arm for arbitrary even spacings.
Different clocks can be used on the two arms. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave
variable {b : Bool} {a a' : ℕ → ℕ} {n m i j k : ℕ}

theorem separate (a a' : ℕ → ℕ) (n m i j : ℕ) :
    climb false a n i ≠ climb true a' m j := by
  unfold climb climbAt
  split_ifs <;> intro e <;> exact Bool.false_ne_true (ray_unique e).1

namespace Rhythm
variable (r : Rhythm b a n)
include r

theorem simple (u : i ≤ a n) (v : j ≤ a n) (e : climb b a n i = climb b a n j) :
    i = j := by
  obtain ⟨_,h,l⟩ := r.found u
  obtain ⟨_,w,t⟩ := r.found v
  have p : previous a (level a n i) ≤ i := by
    rw [previous]
    split <;> [omega; exact (l (by omega)).le]
  have q : previous a (level a n j) ≤ j := by
    rw [previous]
    split <;> [omega; exact (t (by omega)).le]
  unfold climb climbAt at e
  split_ifs at e <;> obtain ⟨_,c,k,z⟩ := ray_unique e <;> try contradiction
  · rw [k] at p z
    omega
  rw [k] at h z
  omega

theorem step (u : i < a n) : Adj (climb b a n i) (climb b a n (i+1)) := by
  let k := level a n i
  obtain ⟨h,v,p⟩ := r.found u.le
  change k ≤ n at h
  change i ≤ a k at v
  change 0 < k → a (k-1) < i at p
  rcases v.eq_or_lt with e|e
  · have w : k < n := by
      by_contra! z
      rw [show k = n by omega] at e
      omega
    rw [e,r.at_anchor h,r.after_anchor w]
    exact bend b k
  have x : b = false ∨ 0 < k := by
    have t := r.start
    cases b
    · exact .inl rfl
    right
    by_contra! z
    rw [show k = 0 by omega] at e
    simp at t
    omega
  have same := r.atLevel h (j := i+1) e (fun z => lt_trans (p z) (by omega))
  have hp : previous a k ≤ i := by
    rw [previous]
    split <;> [omega; exact (p (by omega)).le]
  have even := (r.gap h x).2
  have endEven := r.even _ h
  change Adj (climbAt b a k i) (climbAt b a (level a n (i+1)) (i+1))
  rw [same,climbAt,climbAt]
  simp only [atBend,x,true_and]
  split_ifs
  · rw [show i+1-previous a k = i-previous a k+1 by omega]
    exact along _ _ _ _
  · rw [show a k+1-(i+1) = i-previous a k by omega]
    exact cross _ _ _
  · omega
  rw [show a k+1-i = (a k+1-(i+1))+1 by omega]
  exact adj_symm (along _ _ _ _)

theorem run : Weave.Run (climb b a n) (a n) :=
  ⟨fun _ u _ v => r.simple u v,fun _ l => r.step l⟩

theorem inside (u : j ≤ a n) :
    Home (climb b a n j) ∨ Outside false false false (climb b a n j) := by
  obtain ⟨_,_,_⟩ := r.found u
  rw [climb,climbAt]
  split
  · rename_i h
    apply ray_inside
    intro y _
    exact h.1.resolve_left (by simp [y])
  exact ray_inside (by simp)

theorem low (u : j ≤ a n) (v : b = true ∨ 0 < j) : Z (climb b a n j) < 0 := by
  obtain ⟨_,e,p⟩ := r.found u
  rw [climb,climbAt]
  split
  · rename_i h
    rw [ray_z,previous]
    split
    · have := h.1
      rcases v with v|v
      · simp [*] at *
      omega
    have := p (by omega)
    omega
  rw [ray_z]
  omega

omit r in
theorem start_out {a : ℕ → ℕ} {n : ℕ} (q : Rhythm false a n) :
    climb false a n 0 = (0,0,0) := by
  rw [climb,q.atLevel (k := 0) (by omega) (by omega) (by omega),climbAt,
    ite_eq_left ⟨.inl rfl,Nat.zero_le _⟩]
  rfl

omit r in
theorem start_in {a : ℕ → ℕ} {n : ℕ} (q : Rhythm true a n) :
    climb true a n 0 = (0,2,-1) := by
  have z : a 0 = 0 := q.start
  rw [← z,q.at_anchor (Nat.zero_le _)]
  rfl

end Rhythm
end CubicHP.Ratio.Single
