module

public import HP3D.CompactVectorSeparate

/-! Precompute both orders of a product of two forms before multiplying by each column entry. -/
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

def duo (k n : ℕ) (a b : Form) :=
  Tensor.combine (Tensor.stack k 1 a n) (Tensor.stack k (1*n) b n)

def both (k n : ℕ) (a b : Form) := (duo k n a b).plus (duo k n b a)

def debt (k n c : ℕ) (f : ℕ → Form) (v : Form) : List Use → Block
  | [] => ⟨0,0⟩
  | r::u => ((both k n (f r.2.1) (f r.2.2)).times (-(c:ℤ)*v r.1)).plus (debt k n c f v u)

def quick (k n c : ℕ) (f : ℕ → Form) (u : List Use) (g : ℕ → Table) (d : Matrix) :=
  d.all fun a =>
    ((dot (Mixed.store k n 1) ((g a.1).flatMap Mixed.orbit)).plus
      (debt k n c f a.2 u)).check k (n*n)

theorem entry_eq (k n : ℕ) (a b : Form) (v c : ℤ) (x : Block) :
    ((Mixed.store k n 1 (a,b,fun _ => v)).times c).plus
      (((Mixed.store k n 1 (b,a,fun _ => v)).times c).plus x) =
    ((both k n a b).times (c*v)).plus x := by
  simp [Mixed.store,both,duo,Tensor.combine,Tensor.stack,Block.times,Block.plus,Int.natAbs_mul]
  constructor <;> ring

theorem debt_eq (k n c : ℕ) (f : ℕ → Form) (v : Form) (u : List Use) :
    dot (Mixed.store k n 1) ((fees c f (fun i _ => v i) u).flatMap Mixed.orbit) =
      debt k n c f v u := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    rw [fees,List.map_cons,List.flatMap_cons]
    change ((Mixed.store k n 1 (f r.2.1,f r.2.2,fun _ => v r.1)).times (-(c:ℤ))).plus
      (((Mixed.store k n 1 (f r.2.2,f r.2.1,fun _ => v r.1)).times (-(c:ℤ))).plus
        (dot (Mixed.store k n 1) ((fees c f (fun i _ => v i) u).flatMap Mixed.orbit))) = _
    rw [ih,entry_eq,debt]

theorem add_dot (k n : ℕ) (p q : Table) : dot (Mixed.store k n 1) (p++q) =
    (dot (Mixed.store k n 1) p).plus (dot (Mixed.store k n 1) q) := by
  induction p with
  | nil => simp [dot,Block.plus]
  | cons a p ih =>
    obtain ⟨j,c⟩ := a
    simp only [List.cons_append,dot,ih,Block.plus,add_assoc]

theorem quick_sound {k n c : ℕ} {f : ℕ → Form} {u : List Use} {g : ℕ → Table} {d : Matrix}
    (h : quick k n c f u g d) : each k n c f u g d := by
  apply List.all_eq_true.mpr
  intro a ha
  simp only [Mixed.certify,Mixed.test,List.flatMap_append,add_dot,debt_eq,mul_one]
  exact List.all_eq_true.mp h a ha

end Vector

end
end HP3D.Profile.Compact
