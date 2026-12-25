module

public import SquareHP.ReadCoordinates

/-! Read times, the wall margin and cumulative center displacement. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

namespace Described
variable {i j l r : U → ℕ} {A : U → Instance} (d : Described k x A)
include d

theorem originTime (a : Count k x l) (b : Count k x j) :
    Count k x (fun u => (A u).plan.originTime (l u) (j u)) := by
  let c := Count.const k x
  have t := divN (a.add (c 2)) 2
  have e := (c 29).add ((c 33).mul b)
  have h := (d.size.base.add (e.mul (d.size.pitch a))).succ
  exact d.program.spaced.tick (pickN (lessN t (c 11)) ((d.size.start t).add h)
    ((d.size.start t.succ).sub h.succ))

theorem length : Count k x (fun u => (A u).word.length) := by
  apply (Count.len d.write).congr
  intro u
  rw [binary_length,bits,List.length_map]

theorem nominal (a : Count k x i) (b : Count k x j) :
    Signed k x (fun u => (A u).plan.nominal (i u) (j u)) := by
  have z := Signed.sum_range (b.sub a) (fun u v => (A u).plan.spanZ (i u+v)) (by
    intro V f y t src idx
    have h := d.take f src
    have n := (liftN a f src).add idx
    have e := Count.const (fun v => k (f v)) y 10
    exact (Signed.ofN (h.z e n)).add (Signed.ofN (h.z e n.succ)))
  exact z.congr fun _ => by rw [Size.Plan.nominal,Finset.sum_Ico_eq_sum_range]

omit d in
theorem quotient {n : U → ℕ} {b : U → ℤ} (a : Count k x n) (m : Signed k x b)
    (p : ∀ u, 0 < b u) : Signed k x (fun u => (n u : ℤ) / b u) := by
  have t : ∀ u, 0 < (b u).toNat := fun u => by have := p u; omega
  apply (Signed.ofN (a.div m.pos t)).congr
  intro u
  rw [Int.natCast_ediv,Int.toNat_of_nonneg (p u).le]

theorem error : Signed k x (fun u => (A u).error) := by
  have b := (Signed.const k x 4).mul d.size.K
  have h := quotient d.S b (fun u =>
    mul_pos (by decide) (lt_of_lt_of_le (by decide) (A u).s.large_K))
  exact (Signed.const k x 300).mul h

end Described
end SquareHP.Binary.IO
