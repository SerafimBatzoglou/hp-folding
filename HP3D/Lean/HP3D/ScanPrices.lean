module

public import HP3D.Flow

/-! A one-bit potential accounts for the difference between the
two scans, including on intervals crossing alternating components. -/
@[expose] public section
namespace HP3D.Profile
open Scan Finset

def backward : Test := fun a i => long a i && used (Scan.right a) i
def backwardsMiss : Test := fun a => miss a (Scan.right a)

namespace Joint

def w (j : Symbol) : ℕ := if j.val = 1 ∨ j.val = 10 ∨ j.val = 12 then 1 else 0
def paidF (b : Label) := decide (b.kind = 2) && (b.fl || b.fr)
def paidB (b : Label) := decide (b.kind = 2) && (b.bl || b.br)
def unit (b : Bool) : ℕ := if b then 1 else 0

theorem check : ∀ (i j : Symbol), arc i j = true →
    w i + unit (paidF (Scan.read i)) = w j + unit (paidB (Scan.read i)) := by
  decide +kernel

def pot (a : Gaps) (i : ℕ) := w (path a (i+1))

theorem bounded (a : Gaps) (i : ℕ) : pot a i ≤ 1 := by unfold pot w; split <;> omega

theorem cap_two (n : ℕ) : cap n = 2 ↔ 2 ≤ n := by
  rw [Fin.ext_iff]; simp only [cap]; omega

theorem local_eq (a : Gaps) (i : ℕ) :
    pot a i + unit (matched a i) = pot a (i+1) + unit (backward a i) := by
  have h := check _ _ (path_arc a (i+1))
  rw [read_step] at h
  simpa only [pot,paidF,paidB,matched,backward,long,mark,used,cap_two] using h

theorem interval (a : Gaps) (s n : ℕ) :
    pot a s + count matched a s n = pot a (s+n) + count backward a s n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have t := local_eq a (s+n)
    rw [count,count,sum_range_succ,sum_range_succ,← add_assoc s]
    unfold count at ih
    unfold unit at t
    omega

theorem same (L : Limit) : L.rate matched = L.rate backward := by
  have eq := graph.potential L (fun j => (w j : ℝ))
  have t := (Avg.test L matched).sub (Avg.test L backward)
  have h : Avg L (fun a i => indicator matched a i - indicator backward a i) 0 := by
    apply eq.congr
    intro a i
    change (pot a (i+1) : ℝ) - pot a i = _
    have g : (pot a i : ℝ) + unit (matched a i) =
        pot a (i+1) + (unit (backward a i) : ℝ) := by exact_mod_cast local_eq a i
    simp only [unit,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at g
    unfold indicator
    linarith
  exact sub_eq_zero.mp (t.unique h)

theorem same_missed (L : Limit) : L.rate missed = L.rate backwardsMiss := by
  have h : L.rate backwardsMiss + L.rate backward = L.rate long := by
    apply ((Avg.test L backwardsMiss).add (Avg.test L backward)).unique
    apply (Avg.test L long).congr
    intro a i
    cases u : used (Scan.right a) i <;> simp [indicator,long,backward,backwardsMiss,miss,u]
  linarith only [L.split_long,h,same L]

end Joint
end HP3D.Profile
