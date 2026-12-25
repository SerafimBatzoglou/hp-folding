module

public import FccHP.PackingDecoder

/-! The references of consecutive packets on one strand occur
exactly one packet length apart. No spacer term enters this bound. -/
@[expose] public section
namespace FccHP
open Seven
variable {g p bits : ℕ} {V : Type}

open Alphabet
variable {n m o e d : ℕ} {pos : 0 < bits} {w : Word}
  {A : EdgeGroup bits g p}

theorem offsets_step (o : ℕ) (parts : Fin n → Word) (i j : Fin n)
    (next : i.val+1 = j.val) :
    offsets 0 o parts j = offsets 0 o parts i + (parts i).length := by
  induction n generalizing o with
  | zero => exact i.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp at next
    | succ j =>
      rw [Fin.val_succ] at next
      rw [offsets,offsets]
      cases i using Fin.cases with
      | zero =>
        have eq : j.val = 0 := by simpa using next.symm
        have ne := j.isLt
        let z : Fin n := ⟨0,by omega⟩
        have e : j = z := Fin.ext eq
        rw [e]
        cases n with
        | zero => omega
        | succ n => rfl
      | succ i =>
        rw [Fin.val_succ] at next
        exact ih _ (fun v => parts v.succ) i j (by omega)

theorem Fold.backbone_box (f : Fold w) (x y : Idx w) (n : ℕ) (dist : x.val+n = y.val) :
    f.pos y ∈ box n (f.pos x) := by
  induction n generalizing y with
  | zero =>
    rw [show y = x by exact Fin.ext (by omega)]
    exact box_refl _ _
  | succ n ih =>
    let z : Idx w := ⟨x.val+n,by omega⟩
    exact box_add (ih z rfl) (adj_box (f.step z y (by dsimp [z]; omega)))

theorem Seven.packet_bound (pos : 0 < bits) (act : Actions bits) :
    (printed pos act).length ≤ radius bits := by
  have len := (seven bits pos).strand_length (packet pos act)
  have visits := (packet_span (pos := pos) act).size
  have lo : 0 < cap bits := by unfold cap base; omega
  refine len.trans ((Nat.mul_le_mul (show (packet pos act).length ≤ 2 * period bits by
    unfold period; omega) (show 2 * cap bits + 1 ≤ 3 * cap bits by omega)).trans ?_)
  rw [show 2*period bits*(3*cap bits) = 6*(period bits*cap bits) by
    rw [show 6 = 2*3 by decide]; ac_rfl,radius,Nat.mul_assoc (10^8) (period bits) (cap bits)]
  exact Nat.mul_le_mul_right _ (by decide : 6 ≤ 10^8)

theorem Seven.Placed.step (h : Placed pos w o e d A) (f : Fold w) (a : Fin g)
    (i j : Fin p) (next : i.val+1 = j.val) :
    f.pos (h.ref (a,j)) ∈ box (radius bits) (f.pos (h.ref (a,i))) := by
  have size := packet_bound pos (A a i)
  refine box_mono (f.backbone_box _ _ _ ?_) size
  change firstMiddle pos (A.address pos o d (a,i)) + (printed pos (A a i)).length =
    firstMiddle pos (A.address pos o d (a,j))
  have eq : A.address pos o d (a,j) = A.address pos o d (a,i) + (printed pos (A a i)).length :=
    offsets_step _ (fun k => printed pos (A a k)) i j next
  unfold firstMiddle
  omega

end FccHP
