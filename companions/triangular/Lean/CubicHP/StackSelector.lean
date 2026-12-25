module

public import CubicHP.StackFlags

/-! Assemble the complete list of selector gates on the original paired source bits. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open Computability BinarySource
variable {T : Task} (H : Hardware T)
    {a : U → Tape} {d t s w m c : U → ℕ} {b : U → Bool → Bool}

theorem branch_price (time : Count k x t) (score : Count k x s) (width : Count k x w)
    (cut : Fast k x (fun u => encodeNat (c u))) :
    Count k x (fun u => branchSize H (t u) (s u) (w u) (c u)) :=
  ((size H.first (.const k x 0) time).add (.const k x 4)).add
    (digit_count width cut (size H.second width score))

theorem split_selector (src : Tape) (d t s w c : ℕ) (b : Bool → Bool) (m : ℕ)
    (ρ : Fin (bits d) → ℕ) :
    let v := Wires.Layout.branch H (n := d) src t s w c b
    let p := branchSize H t s w c
    (selector H src d t s w c b m ρ).rows =
      (List.finRange (d+1)).flatMap (leftRows flagVar v p m ρ) ++
        (v 0 (indexBlock p m (d+1)) ρ).rows ++
      (List.finRange (d+1)).reverse.flatMap (rightRows flagVar p m ρ) := by
  let v := Wires.Layout.branch H (n := d) src t s w c b
  apply select_rows flagVar v (v 0)
  · exact fun i j => branch_count H _ _ _ _ _ _ i j _
  · exact fun j => branch_count H _ _ _ _ _ _ 0 j _
  · intro j
    rw [← branch_count H src t s w c b (0 : Fin (d+1)) j ρ]
    exact join_out _ _ _ _ _

theorem selector_rows (src : Fast k x a) (len : Count k x d)
    (time : Count k x t) (score : Count k x s) (width : Count k x w)
    (cut : Fast k x (fun u => encodeNat (c u))) (endBit : ∀ p, Fast k x (fun u => [b u p]))
    (base : Count k x m) :
    Rows k x (fun u => (selector H (a u) (d u) (t u) (s u) (w u) (c u) (b u)
      (m u) Wires.Layout.slot).rows) := by
  have price := branch_price H time score width cut
  have deflt := branch_fast H src len time score width cut endBit (fun _ => 0)
    (.const k x 0) (index_fast price base len.succ)
  simp only [split_selector]
  refine Rows.append (Rows.append (Rows.all len.succ ?_) (Rows.of_emit deflt))
    (Rows.back len.succ ?_)
  · intro W g z i r j
    have addr := flag_address (count_from len r) i j
    have h := branch_fast H (r.trans (src.pull g)) (count_from len r)
      (count_from time r) (count_from score r) (count_from width r)
      (r.trans (cut.pull g)) (b := fun v => b (g v))
      (fun v => r.trans ((endBit v).pull g)) i j
      (index_fast (count_from price r) (count_from base r) j)
    apply left_rows (j := i)
    · exact addr
    · exact h
  · intro W g z i r j
    apply right_rows (j := i)
    · exact flag_address (count_from len r) i j
    · exact count_from len.succ r
    · exact count_from price r
    · exact count_from base r
    · exact j

end CubicHP.Machine.Stack.Pins
