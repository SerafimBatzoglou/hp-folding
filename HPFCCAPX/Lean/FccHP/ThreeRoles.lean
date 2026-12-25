module

public import FccHP.BorrowRun

/-! SEVEN Section 2. Check all three legal donor configurations
with the exact words of the compiler. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits : ℕ} {pos : 0 < bits}
  {p d s t n e : ℕ} {u v a b c z : ℤ} {xs ys : List (Tag (period bits))}

abbrev TestTile (pos : 0 < bits) (u v : ℤ) (p s : ℕ) (l m r : Role) :=
  Trio pos u v (origin bits p+s) (origin bits p+(s+18))
    (testWord pos s l) (testWord pos s m) (testWord pos s r)

theorem no_swap (pos : 0 < bits) (u v : ℤ) (p s : ℕ) :
    TestTile pos u v p s .outer .central .outer := by
  refine ⟨_,_,_,?_,
    outside pos u p s (b := v+1) (c := v) (by unfold beside; omega)
      (by unfold beside; omega) (by omega),
    central_run pos u (v+3) p s,
    outside pos u p s (b := v+5) (c := v+6) (by unfold beside; omega)
      (by unfold beside; omega) (by omega)⟩
  intro j z
  unfold line3 lane
  omega

theorem swap_left (pos : 0 < bits) (u v : ℤ) (p s : ℕ) :
    TestTile pos u v p s .donor .borrower .outer := by
  refine ⟨_,_,_,?_,
    donate_run pos u p s (b := v+1) (c := v) (by unfold beside; omega)
      (by unfold beside; omega) (by omega),
    borrow_run pos u p s (b := v+2) (c := v+1) (by unfold beside; omega)
      (by unfold beside; omega) (by omega),
    outside pos u p s (b := v+5) (c := v+6) (by unfold beside; omega)
      (by unfold beside; omega) (by omega)⟩
  intro j z
  unfold Section line3 lane
  split <;> omega

theorem swap_right (pos : 0 < bits) (u v : ℤ) (p s : ℕ) :
    TestTile pos u v p s .outer .borrower .donor := by
  refine ⟨_,_,_,?_,
    outside pos u p s (b := v+1) (c := v) (by unfold beside; omega)
      (by unfold beside; omega) (by omega),
    borrow_run pos u p s (b := v+4) (c := v+5) (by unfold beside; omega)
      (by unfold beside; omega) (by omega),
    donate_run pos u p s (b := v+5) (c := v+6) (by unfold beside; omega)
      (by unfold beside; omega) (by omega)⟩
  intro j z
  unfold Section line3 lane
  split <;> omega

theorem test_trio (pos : 0 < bits) (u v : ℤ) (p s : ℕ) (A B C : Bool) (t : Test) :
    TestTile pos u v p s (abRole A B t) (acRole A C t) (bcRole B C t) := by
  cases t with
  | A i | B i | C i =>
    cases i <;> cases A <;> cases B <;> cases C <;>
      simp only [abRole,acRole,bcRole,Bool.not_true,Bool.not_false] <;>
      first | exact no_swap pos u v p s | exact swap_left pos u v p s | exact swap_right pos u v p s

end FccHP.Stack
