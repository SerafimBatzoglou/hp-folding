module

public import FccHP.RunTriple

/-! Trace the outside strands. Each outer uses its assigned three
lanes except when it donates the two inner lanes of a test. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits : ℕ} {pos : 0 < bits}
  {p d s t n e : ℕ} {u v a b c z : ℤ} {xs ys : List (Tag (period bits))}

abbrev Local (pos : 0 < bits) (u : ℤ) (p s e : ℕ) (a b : ℤ)
    (xs : List (Tag (period bits))) (P : Lanes) :=
  Run pos u 0 (origin bits p+s) (origin bits p+e) a b xs P

theorem sweep (pos : 0 < bits) (u : ℤ) (p : ℕ) (lt : s < e)
    (ab : beside a b) (bc : beside b c) (ac : a ≠ c) :
    Local pos u p s e a c (excursion pos s e) (line3 a b c) :=
  run_three (run_single pos u a p lt) (run_single pos u b p lt) (run_single pos u c p lt)
    ab bc ac

theorem beside.swap (h : beside a b) : beside b a := h.symm

theorem outside (pos : 0 < bits) (u : ℤ) (p s : ℕ)
    (ab : beside a b) (bc : beside b c) (ac : a ≠ c) :
    Local pos u p s (s+18) a a (testWord pos s .outer) (line3 a b c) := by
  have l := sweep pos u p (by omega : s < s+12) ab bc ac
  have r := sweep pos u p (by omega : s+12 < s+18) bc.swap ab.swap ac.symm
  refine (l.append r).change ?_
  intro j _ _ v
  unfold merge line3
  split <;> omega

def Section (t : ℕ) (P Q : Lanes) : Lanes :=
  fun j v => if t+3 ≤ j ∧ j < t+9 then P j v else Q j v

theorem donate_run (pos : 0 < bits) (u : ℤ) (p s : ℕ)
    (ab : beside a b) (bc : beside b c) (ac : a ≠ c) :
    Local pos u p s (s+18) a a (testWord pos s .donor)
      (Section (origin bits p+s) (lane c) (line3 a b c)) := by
  have f := sweep pos u p (by omega : s < s+3) ab bc ac
  have g := f.append (run_single pos u c p (by omega : s+3 < s+9))
  have h := g.append (sweep pos u p (by omega : s+9 < s+12) bc.swap ab.swap ac.symm)
  have i := h.append (sweep pos u p (by omega : s+12 < s+15) ab bc ac)
  have j := i.append (sweep pos u p (by omega : s+15 < s+18) bc.swap ab.swap ac.symm)
  refine j.change ?_
  intro k _ _ v
  unfold merge Section line3 lane
  split_ifs <;> omega

end FccHP.Stack
