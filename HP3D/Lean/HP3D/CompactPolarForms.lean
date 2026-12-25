module

public import HP3D.CompactRowSum

/-! Polarization of cubics with at least two factors supported on a fixed set of coordinates. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Polar
open HP3D.Wide AuditRow
open Dual (amount)
/-- A linear form with multiplicities. -/
def coeff (i : ℕ) : Dual.Form → ℤ
  | [] => 0
  | (w,j)::t => (if i = j then w else 0) + coeff i t

def inside (S : Finset ℕ) (z : ℕ → ℝ) (a : Dual.Form) :=
  ∑ i ∈ S, z i*(coeff i a:ℝ)

def supported (S : Finset ℕ) (a : Dual.Form) : Bool := a.all fun p => decide (p.2 ∈ S)

/-- Each term with an outside variable has two placements with that variable last.
A term with all variables in S has six. -/
def liftLast (S : Finset ℕ) (z : ℕ → ℝ) (i : ℕ) := if i ∈ S then z i else 3*z i

variable {S : Finset ℕ} {z : ℕ → ℝ} {a b c : Dual.Form}

theorem inside_cons (w : ℤ) (j : ℕ) (a : Dual.Form) :
    inside S z ((w,j)::a) = (if j ∈ S then z j*w else 0)+inside S z a := by
  simp [inside,coeff,mul_add,sum_add_distrib,mul_ite]

theorem total (h : supported S a) : inside S z a = amount z a := by
  induction a with
  | nil => simp [inside,coeff,amount]
  | cons p a ih =>
    obtain ⟨w,j⟩ := p
    simp only [supported,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [inside_cons,ite_eq_left h.1,ih h.2,amount,mul_comm (z j)]

theorem lifted (a : Dual.Form) :
    amount (liftLast S z) a = 3*amount z a - 2*inside S z a := by
  induction a with
  | nil => simp [amount,inside,coeff]
  | cons p a ih =>
    obtain ⟨w,j⟩ := p
    rw [amount,amount,ih,inside_cons]
    by_cases h : j ∈ S <;> simp only [liftLast,h,ite_true,ite_false] <;> ring

/-- Use a list of indices in the executable checker. -/
def close (d : List ℕ) (a : Dual.Form) := a.all fun p => d.contains p.2

theorem closed {d : List ℕ} (h : close d a) : supported d.toFinset a := by
  simpa [close,supported,List.all_eq_true] using h

structure Term where
  w : ℤ
  a : Dual.Form
  b : Dual.Form
  c : Dual.Form

def eval (z : ℕ → ℝ) : List Term → ℝ
  | [] => 0
  | t::r => t.w*amount z t.a*amount z t.b*amount z t.c + eval z r

def fits (d : List ℕ) (ts : List Term) :=
  ts.all fun t => close d t.a && close d t.b

theorem append (z : ℕ → ℝ) (ts us : List Term) :
    eval z (ts ++ us) = eval z ts + eval z us := by
  induction ts <;> simp [eval, *,add_assoc]

end Polar
end
end HP3D.Profile.Compact
