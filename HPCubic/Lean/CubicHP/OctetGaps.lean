module

public import CubicHP.OctetSamples

/-! Prove the prescribed gaps one at a time from the actual positions
in each secondary run. Each left endpoint also has to be an H. -/
@[expose] public section
namespace CubicHP.Ratio

namespace Elastic

def Span (H : ℕ → Prop) (a b : ℕ) (s : Spec) :=
  H a ∧ a+2 ≤ b ∧ b = a+(s.1+s.2*(2*((b-a-s.1)/2)))

def Chain (H : ℕ → Prop) (t : Clock) (i : ℕ) : List Spec → Prop
  | [] => True
  | s::ss => Span H (t i) (t (i+1)) s ∧ Chain H t (i+1) ss

theorem Chain.data {H : ℕ → Prop} {t : Clock} {i : ℕ} {gs : List Spec}
    (h : Chain H t i gs) : Fits t i gs ∧ ∀ j < gs.length, H (t (i+j)) := by
  induction gs generalizing i with
  | nil => simp [Fits]
  | cons s gs ih =>
    obtain ⟨n,k⟩ := s
    rw [Chain] at h
    obtain ⟨fit,marks⟩ := ih h.2
    rw [Fits]
    refine ⟨⟨h.1.2,fit⟩,?_⟩
    intro j a
    cases j with
    | zero => exact h.1.1
    | succ j =>
      rw [show i+j.succ = i+1+j by omega]
      exact marks j (Nat.lt_of_succ_lt_succ a)

theorem Chain.stamps {H : ℕ → Prop} {d : ℕ} {t : Clock} {gs : List Spec}
    (s : t 0 = 0) (e : t gs.length = d) (h : Chain H t 0 gs) : Stamps H d t gs :=
  ⟨s,e,by simpa using h.data.2,h.data.1⟩

end Elastic

namespace Octet
open Elastic

def Enough (n : ℕ) (tight : Prop) (m : ℕ) := m ≤ n ∨ (m = n+1 ∧ ¬tight)

namespace Block
variable {H : ℕ → Prop} {t : ℕ → ℕ} {n stop s k m : ℕ} {direct : Prop}
    (r : Block H t stop n direct)
include r

theorem sep (p : 0 < s) (l : s ≤ k) (u : k ≤ n) :
    t s + 2*(k-s) ≤ t k := by
  induction k, l using Nat.le_induction with
  | base => omega
  | succ k l ih =>
    have := ih (by omega)
    have := (r.sec k (by omega) (by omega)).1
    have := (r.sec _ (by omega) u).1
    have := r.inc k (k+1) (by omega) u
    omega

theorem lead (s : ℕ) (p : 2 ≤ s) (u : s ≤ n) : Span H (t 0) (t s) (2*s-1,1) := by
  have := r.even
  have := (r.sec s (by omega) u).1
  have := r.inc 0 1 (by omega) (by omega)
  have := r.sep (s := 1) (by omega) (by omega) u
  refine ⟨r.start,by omega,?_⟩
  simp only [one_mul]; omega

theorem mid (s k : ℕ) (p : 0 < s) (l : s < k) (u : k ≤ n) :
    Span H (t s) (t k) (2*(k-s),1) := by
  have a := r.sec s p (by omega)
  have := (r.sec k (by omega) u).1
  have := r.sep p l.le u
  refine ⟨a.2,by omega,?_⟩
  simp only [one_mul]; omega

theorem tail (s m : ℕ) (p : 0 < s) (l : s < m) (u : Enough n direct m) :
    Span H (t s) stop (2*(m-s)+1,1) := by
  unfold Enough at u
  have a := r.sec s p (by omega)
  have := (r.sec n (by omega) le_rfl).1
  have := r.term
  have := r.last
  have := r.sep p (by omega) (le_refl n)
  have v : t s + (2*(m-s)+1) ≤ stop := by
    rcases u with h|⟨h,q⟩
    · omega
    have := r.spare (by omega) q
    omega
  refine ⟨a.2,by omega,?_⟩
  simp only [one_mul]; omega

theorem exactTwo (h : stop = t 0+2) : Span H (t 0) stop (2,0) := by
  exact ⟨r.start,h.ge,by simp [h]⟩

theorem longMiddle (h : stop ≠ t 0+2) : Span H (t 0) stop (4,1) := by
  have := r.even
  have := r.term
  have := r.last
  have : t 0 ≤ t n := by
    rcases Nat.eq_zero_or_pos n with e|l
    · rw [e]
    exact (r.inc _ _ l le_rfl).le
  refine ⟨r.start,by omega,?_⟩
  simp only [one_mul]; omega

end Block
end Octet
end CubicHP.Ratio
