module

public import CubicHP.WristRun

/-! The depth-one extra arm for tipped branches, with exact extra
time at the corner just beyond the last outgoing primary. -/
@[expose] public section
namespace CubicHP.Ratio.Single.Spare
open Weave

variable {u v : ℕ → ℕ} {n e i j : ℕ} (s : Spare n u v e) (a : u 0 = 2)
include s

theorem end_return : land n e v (bottom n e v) = anchor true (low n e v) :=
  s.returnRun.at_anchor le_rfl

theorem joins : Adj (launch n e u v (peak n e v)) (land n e v (bottom n e v)) := by
  rw [s.launch_peak,s.end_return]
  exact across s.reaches.2.2

theorem exit : bonus n e u v (v 0) = (0,2,-1) := by
  rw [bonus,ite_eq_right (by have := s.length; omega),Nat.sub_self]
  exact s.returnRun.start_in

theorem late (l : i ≤ n) : bonus n e u v (v i) = anchor true i := by
  have := s.reverse l le_rfl
  have := s.peak_before
  rw [bonus,ite_eq_right (by omega)]
  have w := s.returnRun.at_anchor (l.trans s.reaches.2.1)
  rwa [extend,ite_eq_left l] at w

include a

theorem early (l : i ≤ n) : bonus n e u v (u i) = anchor false i := by
  have := s.out.mono l le_rfl
  have := s.advance
  rw [bonus,ite_eq_left (by omega),s.launch_anchor a l]

theorem extra : bonus n e u v e = ray false true (n+1) 1 := by
  rw [bonus,ite_eq_left s.advance.2.le,s.launch_extra a]

theorem separate (l : i ≤ peak n e v) (j : ℕ) : launch n e u v i ≠ land n e v j := by
  obtain ⟨_,_,_,_,q⟩ := s.launch_site a l
  rw [q,land,climb,climbAt]
  split <;> intro bad <;> exact Bool.false_ne_true (ray_unique bad).1

theorem simple (l : i ≤ v 0) (r : j ≤ v 0) (w : bonus n e u v i = bonus n e u v j) :
    i = j := by
  have := s.length
  unfold bonus at w
  split_ifs at w with x y y
  · exact s.launch_simple a x y w
  · exact False.elim (s.separate a x _ w)
  · exact False.elim (s.separate a y _ w.symm)
  have b : v 0-i ≤ bottom n e v := by omega
  have c : v 0-j ≤ bottom n e v := by omega
  have := s.returnRun.simple b c w
  omega

theorem step (l : i < v 0) : Adj (bonus n e u v i) (bonus n e u v (i+1)) := by
  have := s.length
  unfold bonus
  split_ifs with x y y
  · exact s.launch_step a y
  · rw [show i = peak n e v by omega,show v 0-(peak n e v+1) = bottom n e v by omega]
    exact s.joins
  · omega
  rw [show v 0-i = v 0-(i+1)+1 by omega]
  exact adj_symm (s.returnRun.step (show v 0-(i+1) < bottom n e v by omega))

theorem raised : Raised (bonus n e u v) (v 0) := by
  refine ⟨⟨fun _ l _ r => s.simple a l r,fun _ l => s.step a l⟩,?_,s.exit,?_,?_⟩
  · rw [bonus,ite_eq_left (Nat.zero_le _)]; rfl
  · intro i p _
    rw [bonus]
    split
    · obtain ⟨_,_,z,f,q⟩ := s.launch_site a (i := i) (by assumption)
      rw [q,ray_z]
      have := f p
      omega
    exact s.returnRun.low (show v 0-i ≤ bottom n e v by have := s.length; omega) (.inl rfl)
  intro i _
  rw [bonus]
  split
  · obtain ⟨_,_,_,_,q⟩ := s.launch_site a (i := i) (by assumption)
    rw [q]
    exact ray_inside (by simp)
  exact s.returnRun.inside (show v 0-i ≤ bottom n e v by have := s.length; omega)

end CubicHP.Ratio.Single.Spare
