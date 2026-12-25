module

public import FccHP.LaneBlock

/-! The center takes the two released lanes for precisely the
same rows. At the ends of every test it is back on its own lane. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits : ℕ} {pos : 0 < bits}
  {p d s t n e : ℕ} {u v a b c z : ℤ} {xs ys : List (Tag (period bits))}

theorem borrow_run (pos : 0 < bits) (u : ℤ) (p s : ℕ)
    (ab : beside a b) (bc : beside b c) (ac : a ≠ c) :
    Local pos u p s (s+18) a a (testWord pos s .borrower)
      (Section (origin bits p+s) (line3 a b c) (lane a)) := by
  have f := run_single pos u a p (by omega : s < s+3)
  have g := f.append (sweep pos u p (by omega : s+3 < s+6) ab bc ac)
  have h := g.append (sweep pos u p (by omega : s+6 < s+9) bc.swap ab.swap ac.symm)
  have j := h.append (run_single pos u a p (by omega : s+9 < s+18))
  refine j.change ?_
  intro k _ _ v
  unfold merge Section line3 lane
  split_ifs <;> omega

theorem central_run (pos : 0 < bits) (u v : ℤ) (p s : ℕ) :
    Local pos u p s (s+18) v v (testWord pos s .central) (lane v) :=
  run_single pos u v p (by omega : s < s+18)

def Partition (v : ℤ) (P Q R : Lanes) :=
  ∀ (j : ℕ) (z : ℤ),
    ((P j z ∨ Q j z ∨ R j z) ↔ v ≤ z ∧ z < v+7) ∧
    ¬(P j z ∧ Q j z) ∧ ¬(P j z ∧ R j z) ∧ ¬(Q j z ∧ R j z)

def Trio (pos : 0 < bits) (u v : ℤ) (s e : ℕ)
    (X Y Z : List (Tag (period bits))) :=
  ∃ P Q R, Partition v P Q R ∧
    Run pos u 0 s e (v+2) (v+2) X P ∧
    Run pos u 0 s e (v+3) (v+3) Y Q ∧
    Run pos u 0 s e (v+4) (v+4) Z R

theorem Trio.join {X Y Z X' Y' Z' : List (Tag (period bits))}
    (l : Trio pos u v s t X Y Z) (r : Trio pos u v t e X' Y' Z') :
    Trio pos u v s e (X++X') (Y++Y') (Z++Z') := by
  obtain ⟨_,_,_,h,aL,aC,aR⟩ := l
  obtain ⟨_,_,_,g,bL,bC,bR⟩ := r
  refine ⟨_,_,_,?_,aL.append bL,aC.append bC,aR.append bR⟩
  intro j z
  unfold merge
  split
  · exact h j z
  · exact g j z

end FccHP.Stack
