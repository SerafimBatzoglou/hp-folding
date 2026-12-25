module

public import HP3D.CompactReduction

/-! Kernel-checkable linear bounds on the compact circulation. The graph potentials may be supplied in any unsigned digit width because adding a constant does not change a difference. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

namespace Dual

abbrev Form := List (ℤ × ℕ)

def read (w d : ℕ) (u : VertexId) := (d >>> (w*u.val)) % (2^w)

def raw (j : ArcId) : Form → ℤ
  | [] => 0
  | (a,i)::l => (if bit i j then a else 0) + raw j l

def amount (z : ℕ → ℝ) : Form → ℝ
  | [] => 0
  | (a,i)::l => a*z i + amount z l

theorem mean (p : ArcId → ℝ) (l : Form) :
    amount (col p) l = ∑ j, p j * raw j l := by
  induction l with
  | nil => simp [raw,amount]
  | cons x l ih =>
    obtain ⟨a,i⟩ := x
    rw [amount,ih,col,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [raw]
    cases bit i j <;> simp
    ring

structure Bound where
  terms : Form
  w : ℕ
  d : ℕ

def Bound.ok (b : Bound) (n : ℕ) :=
  if e : n<2621 then
    let j : ArcId := ⟨n,e⟩
    decide ((read b.w b.d (dst j):ℤ) - read b.w b.d (src j) ≤ raw j b.terms)
  else false

def Bound.check (b : Bound) := (List.range 2621).all b.ok

theorem Bound.arc {b : Bound} (c : b.check) (j : ArcId) :
    (read b.w b.d (dst j):ℤ) - read b.w b.d (src j) ≤ raw j b.terms := by
  obtain ⟨n,e⟩ := j
  have q := List.all_eq_true.mp c n (List.mem_range.mpr e)
  rw [ok,dite_eq_left e] at q
  exact of_decide_eq_true q

theorem Bound.sound {b : Bound} (c : b.check) {p : ArcId → ℝ} (h : Flow p) :
    0 ≤ amount (col p) b.terms := by
  rw [mean,← h.balance (fun u => (read b.w b.d u:ℝ))]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (h.nonneg j)
  exact_mod_cast arc c j

end Dual

end
end HP3D.Profile.Compact
