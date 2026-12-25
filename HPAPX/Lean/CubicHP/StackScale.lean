module

public import CubicHP.StackLongDivision

/-! The scaled quotient program uses only a bounded remainder and carry in unary. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Scale

open NPComplete.CookLevin Computability Polynomial
variable {U R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

theorem combine_fast {d c q r v : U → ℕ}
    (D : Count k x d) (C : Count k x c) (Q : Fast k x (fun u => encodeNat (q u)))
    (R : Count k x r) (V : Count k x v) (p : ∀ u, 0 < d u) :
    Fast k x (fun u => combine (d u) (c u) (q u) (r u) (v u)) := by
  have a := ((Count.const k x 2).mul R).add V
  have l := (a.sub C).div D p
  have b := a.sub (D.mul l)
  exact (plus_fast (twice_fast Q) l).pair b

theorem scaled {d c : U → ℕ} {y : U → Tape} (M : Count k x m)
    (D : Count k x d) (C : Count k x c) (Y : Fast k x y)
    (p : ∀ u, 0 < d u) (h : ∀ u, c u ≤ 1) :
    Fast k x (fun u => encodeNat (quot (d u) (c u) (m u * Wires.value (y u)))) := by
  let w := fun u => (y u).length
  let s := fun u => record (m u) (d u) (c u) (y u)
  let v := fun z : Visit w => prefixValue (m z.1) (y z.1) z.2.val
  have W := Count.len Y
  have start : Fast k x (fun u => s u 0) := by
    apply (Fast.const _ _ (pairBits (encodeNat 0) (unary 0))).congr
    intro u
    simp [s,record,prefixValue,Wires.value,output,quot,rem]
  have space : RangeBound k x w s := by
    have Z := ((Count.const k x 2).mul
      (W.mul (((Count.const _ _ 1).add ((Count.const _ _ 2).mul D)).add M))).succ.add D
    intro r
    obtain ⟨P,le⟩ := Z.bound r
    refine ⟨P,fun u e j hj => ?_⟩
    apply le_trans _ (le u e)
    simp only [s,record,output,pairBits_length,unary_length]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((width (p u) (h u)
      (m u) (y u) hj).trans (Nat.mul_le_mul_right _ hj))) 1) (small (p u) (h u) _)
  have step : Advance k x w s := by
    let key := tag k w
    let inp := fun z : Visit w => argument x s z.1 z.2.val
    have i := Advance.index k x w s
    have t := Advance.state k x w s
    have Q : Fast key inp (fun z => encodeNat (quot (d z.1) (c z.1) (v z))) := t.first
    have R : Count key inp (fun z => rem (d z.1) (c z.1) (v z)) := t.second
    have L := W.atStep (s := s) w
    have bit := ((Y.atStep (s := s) w).discard (L.sub i.succ)).inspect (fun o => o.getD false)
    have E := Count.choose bit (M.atStep (s := s) w) (Count.const _ _ 0)
    have A := combine_fast (D.atStep (s := s) w) (C.atStep (s := s) w) Q R E
      (fun z => p z.1)
    exact ((L.sub i).pos.guard A t).congr fun z => advance_out (p z.1) (h z.1) _ _ _
  apply (Fast.fold W start space step).first.congr
  intro u
  simp [prefixValue]

end CubicHP.Machine.Stack.Scale
