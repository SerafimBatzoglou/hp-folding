module

public import CubicHP.StackBucket

/-! The exact order isomorphism of the reduction and its inverse both have uniform single-tape machines. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Ratios
variable {A : ℕ} (pa : 0 < A) (q d : ℕ)

include pa in
theorem interpolate_fast :
    Fraction request (fun r => interpolate (Ratios.levels q d A) (coord A r)) := by
  have t := coordinate A
  have l := Fraction.nat (levels_fast t.floor q d A)
  have h := Fraction.nat (levels_fast t.floor.succ q d A)
  have rem := t.sub (Fraction.nat t.floor) (fun u => Nat.floor_le (t.nonneg u))
  have step := h.sub l (fun _ => (Ratios.slope (levels_inc q d pa) _).le |> sub_nonneg.mp)
  exact l.add (rem.mul step)

include pa in
theorem invert_fast :
    Fraction request (fun r => invert (Ratios.levels q d A) (coord 1 r)) := by
  have t := coordinate 1
  have i := bucket_fast t q d A
  have l := Fraction.nat (levels_fast i q d A)
  have h := Fraction.nat (levels_fast i.succ q d A)
  have rem := t.sub l (fun u => (brackets (levels_inc q d pa) rfl (t.nonneg u)).1)
  have step := h.sub l (fun _ => sub_nonneg.mp (Ratios.slope (levels_inc q d pa) _).le)
  exact (Fraction.nat i).add (rem.div step (fun _ => Ratios.slope (levels_inc q d pa) _))

theorem ratio_fast : Fast id request (fun r => request (ratioIso q d pa r)) := by
  apply Fraction.encode
  have h := (Fraction.one request).div (interpolate_fast pa q d)
    (fun u => positive (levels_inc q d pa) (coord_pos pa u))
  exact (Fraction.one request).add h

theorem reverse_fast : Fast id request (fun r => request ((ratioIso q d pa).symm r)) := by
  apply Fraction.encode
  have h := (Fraction.const request A).div (invert_fast pa q d)
    (fun u => (Ratios.right (levels_inc q d pa) rfl (coord_pos (A := 1) (by decide) u)).1)
  exact (Fraction.one request).add h

theorem ratio_machine : Computes request request (ratioIso q d pa) :=
  Fast.computes (ratio_fast pa q d)

theorem reverse_machine : Computes request request (ratioIso q d pa).symm :=
  Fast.computes (reverse_fast pa q d)

end CubicHP.Machine.Stack
