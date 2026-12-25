module

public import FccHP.HalvePlan

/-! Emit the ceiling binary logarithm of a unary input. The branch test is computed from the current residual. -/
@[expose] public section
namespace FccHP.Halve
open Orbit Series Scan NPComplete.CookLevin
open Format (Data unaries)
variable {n m k i : ℕ}

open Series

def seed (x : Data × Data) := output 0 (val x.2)
def tick (x : Data × Data) := output x.1.length (half (val x.2))

theorem initial : Nonempty plan.Start := by
  have p := write ((const home 0).widen (by decide : 0 ≤ 5))
    ((((lengths home).2.sub (const home 1))).widen (by decide : _ ≤ 5))
  obtain ⟨w⟩ := Series.compile (F := seed) p (by decide) (by decide)
  refine ⟨Keep.retype w.unary id (fun _ => rfl) ?_⟩
  intro a
  exact (marked a 0 (Nat.zero_le _)).symm

theorem update : Nonempty plan.Round := by
  have q := (((lengths home).2.sub (const home 1)).add (const home 1)).divConst
    (show 0 < 2 by decide)
  have h := write ((lengths home).1.widen (by decide : _ ≤ 5)) (q.widen (by decide : _ ≤ 5))
  obtain ⟨w⟩ := Series.machine (F := tick) h (by decide) (by decide)
  let r := fun z : plan.Point => (unaries z.2.val,unaries (left (val z.1) z.2.val))
  refine ⟨Keep.retype w r (fun _ => rfl) ?_⟩
  rintro ⟨a,i⟩
  change tick (unaries i.val,unaries (left (val a) i.val)) =
    frame (state a) (Nat.clog 2 (val a)) (i.val+1)
  rw [marked _ _ i.isLt]
  have hh (n : ℕ) : (unaries n).length = n+1 := Format.length_nat n
  simp only [tick,val,hh,Nat.add_sub_cancel,left]

def result (a : Data) := unaries (Nat.clog 2 (val a))

theorem machine : Nonempty (TM0ComputableInPolyTime id id result) := by
  obtain ⟨p⟩ := initial
  obtain ⟨q⟩ := update
  let g := fun a => (result a,unaries (left (val a) (Nat.clog 2 (val a))))
  let m : TM0ComputableInPolyTime id Machine.pair g :=
    Keep.retype (plan.machine p q) id (fun _ => rfl) (fun _ => rfl)
  exact ⟨m.comp Stream.first.machine⟩
end FccHP.Halve
