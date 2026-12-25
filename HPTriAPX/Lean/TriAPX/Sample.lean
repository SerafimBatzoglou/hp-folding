module
public import TriAPX.Oriented

/-! Lattice times on each of the six parts, including the last part
across index zero. The endpoint of one is the next one's start. -/
@[expose] public section
namespace TriAPX
open Finset

namespace Circuit
variable (C : Circuit)

theorem period (t : ℤ) : C.atTime (t+C.len) = C.atTime t := by
  simp [atTime]

theorem on_rim (t : ℤ) : C.atTime t ∈ C.rim := by
  have := C.pos
  have := Int.emod_lt_of_pos t (show 0 < (C.len : ℤ) by omega)
  exact mem_image_of_mem C.p (mem_range.mpr (show (t%C.len).toNat < C.len by omega))

theorem at_step (t : ℤ) : Adj (C.atTime t) (C.atTime (t+1)) := by
  have := C.pos
  have p : 0 < (C.len : ℤ) := by omega
  have a := Int.emod_nonneg t p.ne'
  have b := Int.emod_lt_of_pos t p
  have h := C.step (t%C.len).toNat (by omega)
  rw [atTime,atTime,←Int.emod_add_emod]
  by_cases e : t%C.len + 1 = C.len
  · rw [e,Int.emod_self,Int.toNat_zero]
    rw [show (t%C.len).toNat + 1 = C.len by omega,C.loop] at h
    exact h
  rw [Int.emod_eq_of_lt (show 0 ≤ t%C.len+1 by omega) (by omega),
    show (t%C.len+1).toNat = (t%C.len).toNat + 1 by omega]
  exact h

end Circuit

namespace Stops
variable {C : Circuit} {R d : ℤ} (W : Stops C R d)

def duration (i : Ray) : ℕ := (W.gap i).toNat
def sample (i : Ray) (t : ℕ) := C.atTime ((W.time i : ℤ) + t)

theorem duration_eq (i : Ray) : (W.duration i : ℤ) = W.gap i :=
  Int.toNat_of_nonneg ((gauge_nonneg _).trans (W.chord i))

theorem sample_zero (i : Ray) : W.sample i 0 = C.p (W.time i) := by
  rw [sample,Int.natCast_zero,add_zero,C.at_index (W.bound i)]

theorem sample_end (i : Ray) : W.sample i (W.duration i) = W.sample (i+1) 0 := by
  rw [sample,sample,W.duration_eq,gap,←add_assoc,add_sub_cancel,Int.natCast_zero,add_zero]
  split
  · exact C.period _
  rw [add_zero]

theorem sample_at {n : ℕ} {i : Ray} {t : ℤ} (hn : n < C.len) (h : W.OnPart n i t) :
    W.sample i t.toNat = C.p n := by
  rw [sample,Int.toNat_of_nonneg h.2.1,←h.1,liftTime]
  split
  · rw [C.period,C.at_index hn]
  exact C.at_index hn

theorem sample_rim (i : Ray) (t : ℕ) : W.sample i t ∈ C.rim := C.on_rim _

theorem sample_step (i : Ray) (n : ℕ) : Adj (W.sample i n) (W.sample i (n+1)) := by
  rw [sample,sample,Int.natCast_succ,←add_assoc]
  exact C.at_step _

theorem sample_dist (i : Ray) {a b : ℕ} (le : a ≤ b) :
    gauge (W.sample i b - W.sample i a) ≤ (b : ℤ) - a := by
  induction le with
  | refl => simp [gauge]
  | @step n _ ih =>
    have := gauge_dir (W.sample_step i n)
    have := gauge_triangle (W.sample i (n+1)) (W.sample i n) (W.sample i a)
    rw [Nat.succ_eq_add_one]
    omega

end Stops
end TriAPX
