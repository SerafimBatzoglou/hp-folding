module

public import SquareFold.LaneWindow

/-! Simultaneous cyclic and exchanged-color comparisons. -/
@[expose] public section
namespace SquareFold.Lane
variable {m d x y n i h : ℕ} {f : ℕ → ℕ}

def wrap (n d x h : ℕ) :=
  let z := roll n x h
  (z ||| (z >>> d)) &&& broadcast n (2^d-1)

theorem mask_limit (s : d ≤ 56) : 2^d-1 < 2^64 :=
  (Nat.sub_le ..).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem mask_width (s : d ≤ 56) : 2^d-1 < R :=
  (mask_limit s).trans (by decide)

theorem wrap_ok (s : d ≤ 56) (p : Bounded n x f (2^d-1)) (r : Bounded n h (read h) 63) :
    Bounded n (wrap n d x h) (fun j => cycle d (read h j) (f j)) (2^d-1) := by
  have t := roll_ok p.view r.view (fun j hj => (p.bound j hj).trans_lt (mask_limit s))
    (fun j hj => Nat.lt_succ_of_le (r.bound j hj))
  have l := broadcast_view n ((mask_width s).trans (space.trans bank))
  have msk : 2^d-1 < 2^(128-d) :=
    (mask_limit s).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · have q := (t.band l).bor (t.mask_shr (d := d) l (fun _ _ => msk))
    rw [wrap,Nat.and_or_distrib_right]
    apply q.map
    intro j _
    rw [← Nat.and_or_distrib_right,Nat.and_two_pow_sub_one_eq_mod]; rfl
  intro j _
  simp only [cycle]
  have := Nat.mod_lt ((f j <<< read h j) ||| ((f j <<< read h j) >>> d)) (Nat.two_pow_pos d)
  omega

namespace Window
variable {w : Window} {t : ℕ}

def skips (w : Window) (n m h : ℕ) :=
  let a := w.start n
  let b := broadcast n (2^(2*m)-1) - a
  let top := broadcast n (2*m)
  if fits n 6 h then
    (nonzero n h &&& (gt n h top ^^^ ones n)) &&&
      (gt n a (wrap n (2*m) (w.highEnd n) h) ||| gt n a (wrap n (2*m) b h))
  else 0

theorem Good.skip (p : w.Good n m) (hi : i < n) (ok : on (w.skips n m h) i) :
    Range m t (w.lo i) (w.hi i) := by
  rw [skips] at ok
  split at ok
  · rename_i v
    have r := Bounded.six v
    have s := mask_width p.small
    have l := p.lowerView
    have top := Bounded.const n (le_refl (2^(2*m)-1)) (s.trans (space.trans bank))
    have b := top.minus l l.bound
    have y := wrap_ok p.small p.highView r
    have z := wrap_ok p.small b r
    rw [on_and,on_and,on_or,r.nz hi,invert hi,r.gt_iff (Bounded.const n p.small) hi,
      l.gt_iff y hi s s,l.gt_iff z hi s s] at ok
    exact Range.rotate (p.size i hi) (Nat.pos_of_ne_zero ok.1.1) (Nat.le_of_not_lt ok.1.2) ok.2
  exact (off_zero ok).elim

end Window
end SquareFold.Lane
