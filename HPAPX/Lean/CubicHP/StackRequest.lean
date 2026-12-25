module

public import CubicHP.StackBinary

/-! Decode the numerator and denominator as unrestricted computations on the ratio parameter. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Computability Ratios

variable {U R : Type} {x : U → Tape} {n : U → ℕ}

theorem Scan.fast {k : U → R} {s : U → Scan} (h : Fast k x (fun u => (s u).pack)) :
    Fast k x (fun u => (s u).step.pack) := by
  have t : Count k x (fun u => (s u).total) := h.second.first
  have w : Count k x (fun u => (s u).weight) := h.second.second
  have updated := Count.choose (h.first.inspect (fun a => a.getD false)) (t.add w) t
  exact h.first.tail.pair (Fast.pair updated (w.add w))

theorem Fast.value {w : U → Tape} (h : Fast id x w) :
    Count id x (fun u => Wires.value (w u)) := by
  let n := fun u => (w u).length
  let s := fun u i => (Scan.read (w u) i).pack
  have start : Fast id x (fun u => s u 0) :=
    h.pair (Fast.const _ _ (pairBits (unary 0) (unary 1)))
  have next : Advance id x n s := by
    apply (Scan.fast (s := fun v : Visit n => Scan.read (w v.1) v.2.val)
      (Advance.state id x n s)).congr
    intro u
    simp only [s,Scan.read_next]
  have c := Fast.fold (Count.len h) start (individual x n s) next
  have d : Count id x (fun u => (Scan.read (w u) (n u)).total) := c.second.first
  exact d.congr fun _ => Scan.result _

theorem read_nat (h : Fast id x (fun u => encodeNat (n u))) : Count id x n :=
  h.value.congr fun _ => Wires.value_nat _

theorem numerator : Count id request (fun r => r.val.num.toNat) :=
  read_nat (Fast.refl id request).first

theorem denominator : Count id request (fun r => r.val.den) :=
  read_nat (Fast.refl id request).second

end CubicHP.Machine.Stack
