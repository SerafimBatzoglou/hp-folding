module

public import HP3D.CompactVectorFast

/-! Handle one auxiliary coordinate at a time when the mixed tensor has many columns. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Vector
open HP3D.Wide

open HP3D.Wide.Tensor

def bill (n c : ℕ) (x : ℕ → ℝ) (f : ℕ → Form) (u : List Use) (v : ℕ → ℝ) :=
  (u.map fun r => -(c:ℝ)*Tensor.value n x (f r.2.1)*Tensor.value n x (f r.2.2)*v r.1).sum

def extra (z : ℕ → ℝ) (d : Matrix) := fun i => amount z i d

def part (n : ℕ) (x z : ℕ → ℝ) (g : ℕ → Table) : Matrix → ℝ
  | [] => 0
  | (l,_)::d => Mixed.polynomial n 1 x (fun _ => z l) (g l) + part n x z g d

def each (k n c : ℕ) (f : ℕ → Form) (u : List Use) (g : ℕ → Table) (d : Matrix) :=
  d.all fun a => Mixed.certify k n 1
    (g a.1 ++ fees c f (fun i _ => a.2 i) u)

variable {k n c : ℕ} {x z : ℕ → ℝ} {f : ℕ → Form} {u : List Use} {g : ℕ → Table}

theorem bill_cons (l : ℕ) (v : Form) (d : Matrix) :
    bill n c x f u (extra z ((l,v)::d)) =
      Mixed.polynomial n 1 x (fun _ => z l) (fees c f (fun i _ => v i) u) +
      bill n c x f u (extra z d) := by
  induction u with
  | nil => simp [bill,Mixed.polynomial,fees]
  | cons a u ih =>
    simp only [bill,Mixed.polynomial,fees,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Mixed.monomial,show Tensor.value 1 (fun _ => z l) (fun _ => v a.1) = z l * (v a.1:ℝ)
      by simp [Tensor.value]]
    simp only [extra,amount,Int.cast_neg,Int.cast_natCast]
    ring

theorem portions {d : Matrix} (test : each k n c f u g d)
    (nn : ∀ i, 0 ≤ x i) (pos : ∀ i, 0 ≤ z i) :
    0 ≤ part n x z g d + bill n c x f u (extra z d) := by
  induction d with
  | nil =>
    simp [part,bill,extra,amount]
  | cons a d ih =>
    obtain ⟨l,v⟩ := a
    rw [each,List.all_cons,Bool.and_eq_true] at test
    have h := Mixed.verified test.1 nn (y:=fun _ => z l) (fun _ => pos l)
    rw [Mixed.append] at h
    rw [part,bill_cons]
    rw [add_add_add_comm]
    exact add_nonneg h (ih test.2)

theorem join (z : ℕ → ℝ) (i : ℕ) (d e : Matrix) :
    amount z i (d++e) = amount z i d + amount z i e := by
  induction d with
  | nil => simp [amount]
  | cons a d ih =>
    obtain ⟨l,v⟩ := a
    rw [List.cons_append,amount,ih,amount,add_assoc]

end Vector

end
end HP3D.Profile.Compact
