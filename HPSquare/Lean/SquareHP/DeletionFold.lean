module

public import SquareHP.DeletionBits

/-! Use the verified stack countdown to simulate a right fold exactly. -/
@[expose] public section
namespace SquareHP.Binary.IO.Deletion
open CubicHP.Machine CubicHP.Machine.Stack Sweep
variable {U R : Type} {k : U → R} {x : U → Tape}

abbrev Step := ℕ → Finset ℕ → Finset ℕ

def suffix (n : ℕ) (t : Step) (D : Finset ℕ) : ℕ → Finset ℕ
  | 0 => D
  | j+1 => t (n-(j+1)) (suffix n t D j)

theorem suffix_eq (n : ℕ) (t : Step) (D : Finset ℕ) (j : ℕ) (le : j ≤ n) :
    suffix n t D j = (List.range' (n-j) j).foldr t D := by
  induction j with
  | zero => simp [suffix]
  | succ j ih =>
    rw [suffix,ih (by omega),List.range'_succ,List.foldr_cons]
    rw [show n-(j+1)+1 = n-j by omega]

theorem suffix_end (n : ℕ) (t : Step) (D : Finset ℕ) :
    suffix n t D n = (List.range n).foldr t D := by
  rw [suffix_eq n t D n le_rfl,Nat.sub_self,List.range_eq_range']

variable {D : U → Finset ℕ} {n : U → ℕ}

theorem rightFold (a : Count k x n) (pos : ∀ u, 0 < n u) (t : U → Step)
    (base : Fast k x (fun u => mask (n u) (D u)))
    (step : ∀ (V : Type) (g : V → U) (z : V → Tape) (i : V → ℕ) (E : V → Finset ℕ),
      Fast (fun v => k (g v)) z (fun v => x (g v)) → Count (fun v => k (g v)) z i →
      (∀ v, i v < n (g v)) → Fast (fun v => k (g v)) z (fun v => mask (n (g v)) (E v)) →
      Fast (fun v => k (g v)) z (fun v => mask (n (g v)) (t (g v) (i v) (E v)))) :
    Fast k x (fun u => mask (n u) ((List.range (n u)).foldr (t u) (D u))) := by
  let s := fun u j => mask (n u) (suffix (n u) (t u) (D u) j)
  have length : RangeBound k x n s := by
    intro r
    obtain ⟨P,e⟩ := a.bound r
    refine ⟨P,fun u h j _ => ?_⟩
    rw [show (s u j).length = n u from mask_size _ _]
    exact e u h
  have advance : Advance k x n s := by
    have src := Advance.source k x n s
    have i := (liftN a Sigma.fst src).sub (Advance.index k x n s).succ
    exact step (Visit n) Sigma.fst _ _ (fun v => suffix (n v.1) (t v.1) (D v.1) v.2.val)
      src i (fun v => Nat.sub_lt (pos v.1) (Nat.succ_pos _)) (Advance.state k x n s)
  apply (Fast.fold (a := s) a base length advance).congr
  intro u
  simp only [s,suffix_end]

end SquareHP.Binary.IO.Deletion
