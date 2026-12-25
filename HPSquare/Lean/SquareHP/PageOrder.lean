module

public import SquareHP.Pages
public import SquareHP.Spacers

/-! With long tails contacts on one page respect the order on the first
    block and the reverse order on the second. -/
@[expose] public section
namespace SquareHP

theorem Fold.page_order {w : Word} (f : Fold w) (cap : Capped w) (tail : Tailed w)
    {i j k l : Idx w} (hi : i ∈ hs w) (hk : k ∈ hs w)
    (a : j ∈ f.mates i) (b : l ∈ f.mates k)
    (same : f.onLeft i j ↔ f.onLeft k l)
    (ik : i.val < k.val) (kj : k.val < j.val) (ne : j ≠ l) :
    l.val < j.val := by
  rcases lt_or_gt_of_ne (mt Fin.ext ne) with jl|lj
  · have h := f.two_pages cap tail hi hk a b ik kj jl
    exact False.elim (iff_not_self (same.symm.trans h))
  · exact lj

namespace Spacers
variable {a b : ℕ} (s : Spacers a b)

theorem tailed {L : ℕ} (n : 0 < a+b)
    (core : s.tick (a+b-1) + 1 ≤ s.lead + L)
    (pre : L^2 < s.lead) (post : L^2 < s.gap (a+b-1)) :
    Tailed s.word := by
  intro i hi j hj _
  obtain ⟨r,rfl⟩ := (s.letters i).mp hi
  obtain ⟨t,rfl⟩ := (s.letters j).mp hj
  rw [s.rank_val, s.rank_val, s.length]
  have h := s.mono (Nat.zero_le r.val)
  rw [s.tick_zero] at h
  have z := s.mono (show t.val ≤ a+b-1 by omega)
  have e := s.next (a+b-1)
  rw [Nat.sub_add_cancel n] at e
  have := Nat.pow_le_pow_left (show s.tick t.val + 1 - s.tick r.val ≤ L by omega) 2
  omega

theorem ordered (tail : Tailed s.word) (f : Fold s.word)
    {i j k l : Fin (a+b)} (u : s.rank j ∈ f.mates (s.rank i))
    (v : s.rank l ∈ f.mates (s.rank k))
    (same : f.onLeft (s.rank i) (s.rank j) ↔ f.onLeft (s.rank k) (s.rank l))
    (ik : i < k) (ka : k.val < a) (aj : a ≤ j.val) (ne : j ≠ l) : l < j := by
  apply s.rank_lt.mp
  exact f.page_order s.capped tail (s.marked i) (s.marked k) u v same
    (s.rank_lt.mpr ik) (s.rank_lt.mpr (show k < j from ka.trans_le aj)) (fun eq => ne (s.injective eq))

end Spacers
end SquareHP
