module

public import HP3D.CompactVectorTransfer

/-! Split a graph matrix and recover the contribution at each remaining label. -/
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

theorem separate (z : ℕ → ℝ) (i : ℕ) (d : Matrix) (p : ℕ → Bool) :
    amount z i (d.filter (fun r => p r.1) ++ d.filter (fun r => !(p r.1))) =
      amount z i d := by
  rw [join]
  induction d with
  | nil => simp [amount]
  | cons a d ih =>
    obtain ⟨l,v⟩ := a
    cases h : p l <;> simp [h,amount,← ih,add_assoc,add_left_comm]

def subtotals (n : ℕ) (x z : ℕ → ℝ) (g : ℕ → Table) (ls : List ℕ) :=
  (ls.map fun l => Mixed.polynomial n 1 x (fun _ => z l) (g l)).sum

theorem recount (n : ℕ) (x z : ℕ → ℝ) (g : ℕ → Table) (d : Matrix) :
    part n x z g d = subtotals n x z g (labels d) := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    obtain ⟨l,v⟩ := a
    rw [part,ih]
    rfl

theorem more (n : ℕ) (x z : ℕ → ℝ) (g : ℕ → Table) (a b : List ℕ) :
    subtotals n x z g (a++b) = subtotals n x z g a + subtotals n x z g b := by
  simp [subtotals]

theorem each_split {k n c m : ℕ} {f : ℕ → Form} {u : List Use} {g : ℕ → Table} {d : Matrix}
    (a : each k n c f u g (d.take m)) (b : each k n c f u g (d.drop m)) :
    each k n c f u g d := by
  unfold each at *
  rw [← List.take_append_drop m d,List.all_append,a,b]
  rfl

end Vector

end
end HP3D.Profile.Compact
