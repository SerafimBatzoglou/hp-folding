module

public import HP3D.FixedPolynomial

/-! Convert families of priced cases to signed terms, proving that enumeration introduces neither omissions nor repetition. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

open Scene Lower.Patch
namespace Mask
open Expr

namespace Poly

variable {α : Type}

def pack (l : List α) (t : α → Bool → Polynomial) :=
  l.flatMap (fun c => t c false ++ t c true)

theorem sum_flat (w : Values) (l : List α) (t : α → Polynomial) :
    value w (l.flatMap t) = (l.map (fun c => value w (t c))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,join,ih,List.map_cons,List.sum_cons]

theorem pack_eq [DecidableEq α] (w : Values) (l : List α) (t : α → Bool → Polynomial)
    (s : Finset α) (k : ℝ) (f : α → Bool → ℝ) (nd : l.Nodup) (set : l.toFinset = s)
    (read : ∀ c ∈ s, ∀ i, value w (t c i) = 2*k*f c i) :
    value w (pack l t) = total (fun i => k * ∑ c ∈ s, f c i) := by
  rw [pack,sum_flat,← List.sum_toFinset _ nd,set,total,← mul_add,← sum_add_distrib,
    ← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [join,read x hx,read x hx,mul_add]

def bonus (i : Bool) (x y : ℕ) (guard : Option ℕ) : Polynomial :=
  [(10,[(i,x),(!i,y)] ++ guard.toList.map fun z => (i,z))]

def extra (w : Values) (i : Bool) (x y : ℕ) (guard : Option ℕ) :=
  w i x * w (!i) y * (match guard with | some z => w i z | none => 1)

theorem bonus_eq (w : Values) (i : Bool) (x y : ℕ) (g : Option ℕ) :
    value w (bonus i x y g) = 2 * 5 * extra w i x y g := by
  cases g <;> simp [bonus,value,mono,extra] <;> ring_nf
  simp

end Poly

end Mask
end Local
end
end HP3D.Profile
