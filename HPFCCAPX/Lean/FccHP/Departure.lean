module

public import FccHP.Barrier

/-! The first two sites of a piece at a bend are the central pair.
The third must be on an adjacent row with no bend. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N k n : ℕ} {x y : Site}

theorem path_of_tip (g : f.RegularBox x N k) (m : y ∈ box (3*N+4) x)
    (t : Site) (h : f.marks y = {t}) (len : 1 ≤ k) :
    ∃ i : Idx w, f.pos i = y ∧ LongTip k i ∧ f.prefixPath i 1 = t := by
  obtain ⟨i,rfl,o⟩ := single_tip h
  have a := (g i m).length o
  have l := (f.arm_path a).edge 0 (by omega)
  rw [prefix_start,h,Finset.mem_singleton] at l
  exact ⟨i,rfl,a,l⟩

namespace Panel
variable (a : f.Panel N) {z j : ℤ} {p : ℕ → Site}

theorem base_near (sz : Small N z) (sj : Small N j) :
    a.base z j ∈ box (3*N+2) a.origin :=
  a.frame.grid_box _ sz sj (a.slope.control a.start sz)

theorem outer_near (sz : Small N z) (sj : Small N j) :
    a.outer z j ∈ box (3*N+3) a.origin :=
  box_mono (box_add (a.base_near sz sj) (adj_box (adj_add a.frame.normal _))) (by omega)

theorem bend_path (g : f.RegularBox a.origin N k) (len : 1 ≤ k) (bend : a.BendRow z)
    (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N) :
    ∃ i : Idx w, LongTip k i ∧ a.Pair z j (f.prefixPath i 0) ∧
      a.Pair z j (f.prefixPath i 1) := by
  have m : Small N z := by unfold Small; omega
  have n : Small N j := by unfold Small; omega
  rcases bend with h|h
  · obtain ⟨i,l,o,t⟩ := path_of_tip g (box_mono (a.outer_near m n) (by omega))
      _ (a.peak_mark sz sj h) len
    exact ⟨i,o,.inr ((f.prefix_start i).trans l),.inl t⟩
  · obtain ⟨i,l,o,t⟩ := path_of_tip g (box_mono (a.base_near m n) (by omega))
      _ (a.valley_mark sz sj h) len
    exact ⟨i,o,.inl ((f.prefix_start i).trans l),.inr t⟩

theorem depart (sz : -(N : ℤ)+1 < z ∧ z < (N : ℤ)-1)
    (sj : -(N : ℤ)+1 < j ∧ j < (N : ℤ)-1)
    (walk : f.MarkedPath n p) (len : 5 ≤ n)
    (s : a.Pair z j (p 0)) (t : a.Pair z j (p 1)) :
    (¬ a.BendRow (z+1) ∧ p 1 = a.up z j ∧
      (p 2 = a.down (z+1) j ∨ p 2 = a.down (z+1) (j-1))) ∨
    (¬ a.BendRow (z-1) ∧ p 1 = a.down z j ∧
      (p 2 = a.up (z-1) j ∨ p 2 = a.up (z-1) (j+1))) := by
  have no (r u : ℤ) (m : -(N : ℤ) < r ∧ r < N) (l : -(N : ℤ) < u ∧ u < N)
      (e : a.Pair r u (p 2)) := a.no_internal_bend m l walk (by decide) (by omega) e
  have e : p 2 ∈ f.opps (p 1) := walk.alternating 1 (by omega)
  rcases a.step (by omega) (by omega) t e with q|⟨h,q⟩|⟨h,q⟩
  · have b : p 0 ≠ p 1 := fun u => by
      have := walk.simple 0 (by omega) 1 (by omega) u
      omega
    have m : p 0 ≠ p 2 := fun u => by
      have := walk.simple 0 (by omega) 2 (by omega) u
      omega
    have l := Adj.ne (f.mem_opps.mp e).1
    rcases s with s|s <;> rcases t with t|t <;> rcases q with q|q <;>
      first | exact (b (s.trans t.symm)).elim | exact (m (s.trans q.symm)).elim | exact (l (t.trans q.symm)).elim
  · refine .inl ⟨?_,h,q⟩
    rcases q with q|q
    · exact no _ j (by omega) (by omega) (q.symm ▸ a.down_pair _ _)
    · exact no _ (j-1) (by omega) (by omega) (q.symm ▸ a.down_pair _ _)
  · refine .inr ⟨?_,h,q⟩
    rcases q with q|q
    · exact no _ j (by omega) (by omega) (q.symm ▸ a.up_pair _ _)
    · exact no _ (j+1) (by omega) (by omega) (q.symm ▸ a.up_pair _ _)

theorem no_three (g : f.RegularBox a.origin N k) (len : 3 ≤ k) (wide : 2 ≤ N)
    (sz : -(N : ℤ)+1 < z ∧ z < (N : ℤ)-1)
    (mid : a.BendRow z) (left : a.BendRow (z-1)) (right : a.BendRow (z+1)) : False := by
  obtain ⟨i,r,h,l⟩ := a.bend_path (j := 0) g (by omega) mid (by omega) (by omega)
  rcases a.depart sz (by omega) (f.arm_path r) (by omega) h l with t|t
  · exact t.1 right
  · exact t.1 left

end Panel
end FccHP.Fold
