module

public import FccHP.PacketComparison

/-! Different central packet occurrences cannot consume the same
outer occurrence. Compare the intrinsic reverse lookup at a B
test, with no relation required between the geometric charts. -/
@[expose] public section
namespace FccHP.Fold
open Seven
variable {w : Word} {f : Fold w} {q k M n R T bits : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {tag : ℕ → Tag q} {O : Type}
  {a c : Bits bits} {label : O → Outer bits}
  {S : ℕ → Idx w → Prop} {F : O → ℕ → Idx w → Prop}
  {borrow : Tests w bits} {give : O → Tests w bits}

namespace Schedule
variable {a' c' : Bits bits} {S' : ℕ → Idx w → Prop}
  {borrow' : Tests w bits} {i j : Idx w} {l r l' r' : O}
  (data : f.Schedule L tag i a c label S F borrow give)
  (data' : f.Schedule L tag j a' c' label S' F borrow' give)
  (apart : Apart (108*bits) S S')
include data data' apart

theorem exclusive_B {giveOne : Tests w bits} {z : Fin bits} {b : Bool}
    (p : f.Pays L tag borrow giveOne z (.B b))
    (p' : f.Pays L tag borrow' giveOne z (.B b)) : False := by
  have mem := (data.request z (.B b) trivial).2.2.1
  have mem' := (data'.request z (.B b) trivial).2.2.1
  have e := (Exchange.borrower p p').1
  rw [e] at mem
  exact apart _ (cut_inside z (.B b)) _ mem mem'

theorem no_reuse (pos : 0 < bits)
    (p : Comparison a c label (fun z t x => f.Pays L tag borrow (give x) z t) l r)
    (p' : Comparison a' c' label (fun z t x => f.Pays L tag borrow' (give x) z t) l' r') :
    l ≠ l' ∧ l ≠ r' ∧ r ≠ l' ∧ r ≠ r' := by
  let z : Fin bits := ⟨0,pos⟩
  have ab : (label l).offers z (.B ((label l).second z)) := by simp [Outer.offers,p.ab,left]
  have bc : (label r).offers z (.B (!(label r).first z)) := by simp [Outer.offers,p.bc,right]
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    exact data.exclusive_B data' apart (p.spentAB z _ ab) (p'.spentAB z _ ab)
  · rintro rfl
    exact Bool.noConfusion (p'.bc.symm.trans p.ab)
  · rintro rfl
    exact Bool.noConfusion (p.bc.symm.trans p'.ab)
  · rintro rfl
    exact data.exclusive_B data' apart (p.spentBC z _ bc) (p'.spentBC z _ bc)

end Schedule
end FccHP.Fold
