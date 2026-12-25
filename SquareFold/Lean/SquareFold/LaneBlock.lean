module

public import SquareFold.LaneTurn

/-! An interval may be impossible by rotation or by weight.
A surviving interval has one fixed leading rank, a residual block
with known counts, and a known suffix in increasing rank order. -/
@[expose] public section
namespace SquareFold.Lane
open Circle Circle.Orbit

variable {m t k x h : ℕ} {c : Fin (2*m) → Bool} {g : Fin (2*m) → ℕ}

theorem Range.rotate (hk : k ≤ 2*m) (pos : 0 < h) (small : h ≤ 2*m)
    (lt : cycle (2*m) h (upper k x-1) < lower k x ∨
          cycle (2*m) h (2^(2*m)-1-lower k x) < lower k x) :
    Range m t (lower k x) (upper k x) := by
  intro col gap _ can lo hi
  let d : Fin (2*m) := ⟨2*m-h,by omega⟩
  have e : 2*m-d.val = h := by dsimp [d]; omega
  have u := top_bound lo hk
  have p := Nat.two_pow_pos (2*m)
  rcases lt with l | l
  · have q := (can.1 d).trans (cyc_bound d (by omega : upper k x-1 < 2^(2*m)) (high_bits lo hi))
    rw [e] at q; omega
  have q := (can.2 d).trans (cyc_bound d
    (by omega : 2^(2*m)-1-lower k x < 2^(2*m)) (low_bits lo hi))
  rw [e] at q; omega

theorem reserved (hm : 0 < m) (hk : 1 ≤ k) (u : k ≤ 2*m) (v : valid m 0 c g)
    (can : Least c) (lo : lower k x ≤ key c) (hi : key c < upper k x) :
    ∃ s : List Bool, List.ofFn c = true :: (s ++ word (2*m-k) x) ∧
      s.count true + 1 + weight (2*m-k) x = m ∧ s.count false + s.count true + 1 = k := by
  have cc := counts v lo hi u
  dsimp only at cc
  have q := List.take_append_drop k (List.ofFn c)
  rw [known lo hi u] at q
  have z := first_one (by omega : 1 < 2*m) (c := c) (by rw [v.2.1]; exact hm) can
  have len : 0 < ((List.ofFn c).take k).length := by simp; omega
  have hd : ((List.ofFn c).take k)[0]? = some true := by
    rw [List.getElem?_eq_getElem len,List.getElem_take,List.getElem_ofFn,z]
  cases eq : (List.ofFn c).take k with
  | nil => simp [eq] at hd
  | cons b s =>
    rw [eq] at q cc
    simp [eq] at hd
    subst b
    simp only [List.count_cons_self,List.count_cons_of_ne (by decide : true ≠ false)] at cc
    exact ⟨s,q.symm,cc.1,by omega⟩

theorem Range.dead (hm : 0 < m) (hk : 1 ≤ k) (u : k ≤ 2*m)
    (bad : m ≤ weight (2*m-k) x ∨ k + weight (2*m-k) x < m) :
    Range m t (lower k x) (upper k x) := by
  intro col gap v can lo hi
  obtain ⟨s,_,a,b⟩ := reserved hm hk u v can lo hi
  omega

end SquareFold.Lane
