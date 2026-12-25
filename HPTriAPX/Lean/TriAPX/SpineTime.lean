module
public import TriAPX.CutTime

/-! Compute a socket by tallying full visits and intervening cuts,
then traversing just the first margin of the requested visit. -/
@[expose] public section

theorem TriAPX.Spine.clock_sum {n : ℕ} (S : Spine n) (i : ℕ) (t : i < n) :
    (∑ j : Fin i, ((S.piece j.val (by omega)).len +
      (S.cut (j.val+1) (by omega) (by omega)).len)) = S.clock i t := by
  induction i with
  | zero => simp [Spine.clock]
  | succ i ih =>
    rw [Fin.sum_univ_castSucc,Spine.clock]
    simp only [Fin.val_castSucc,Fin.val_last,ih (by omega),add_assoc]

namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Slots

namespace RackData
variable {U R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ} {T : U → ℤ}
  {A : ∀ u, Outer (n u) (T u)} (h : RackData k x A)
include h

theorem mark (a : Count k x i) (b : ∀ u, i u < 8*n u) :
    Signed k x (fun u => ((A u).rack.unit (i u) (b u)).j) := by
  have m := h.label U id x (fun u => ⟨strip (n u) (i u),in_range (b u)⟩)
    (Fast.refl _ _) (Visit.stripAt h.size a)
  exact (Signed.nat m).congr fun u =>
    Int.toNat_of_nonneg ((A u).rack.unit (i u) (b u)).label.le

theorem margin (a : Count k x i) (b : ∀ u, i u < 8*n u) (o : Bool) :
    Signed k x (fun u => ((A u).rack.unit (i u) (b u)).margin (rear (n u) (i u)) o) :=
  Visit.margin (M := fun u => (A u).rack.unit (i u) (b u)) h.size h.pitch
    (Visit.stripAt h.size a) (h.mark a b) (Visit.back h.size a) o

theorem visit (a : Count k x i) (b : ∀ u, i u < 8*n u) :
    Signed k x (fun u => ((A u).rack.visit (i u) (b u)).len) := by
  have m := ((Signed.const _ _ 4).mul (h.mark a b)).add (.const _ _ 8)
  exact (((h.margin a b false).add m).add (h.margin a b true)).congr fun u =>
    (Mount.length _ _).symm

theorem clock (a : Count k x i) (b : ∀ u, i u < 8*n u) :
    Signed k x (fun u => (A u).spine.clock (i u) (b u)) := by
  have t := Signed.sum a (fun u j =>
    ((A u).rack.visit j.val (lt_trans j.isLt (b u))).len +
    ((A u).cut (j.val+1) (by omega) (by have := b u; omega)).len)
    (fun _ f _ j src idx =>
      ((h.pull src).visit idx (fun w => lt_trans (j w).isLt (b (f w)))).add
        ((h.pull src).cut idx.succ (fun _ => by omega)
          (fun w => by have := b (f w); omega)))
  exact t.congr fun u => (A u).spine.clock_sum _ (b u)

theorem core : Signed k x (fun u => (A u).core.len) := by
  have a := ((Count.const _ _ 8).mul h.size).pred
  have b : ∀ u, 8*n u-1 < 8*n u := fun u => by have := (A u).live; omega
  exact ((h.clock a b).add (h.visit a b)).congr fun u => (A u).spine.all.len.symm

theorem socket (a : Count k x i) (b : ∀ u, i u < 8*n u) :
    Signed k x (fun u => (A u).socket (i u) (b u)) :=
  (h.clock a b).add (h.margin a b false)

end RackData
end TriAPX.Program
