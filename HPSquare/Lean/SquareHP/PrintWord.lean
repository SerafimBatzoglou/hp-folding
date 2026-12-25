module

public import SquareHP.PrintSlots

/-! Complete word printer from an arbitrary accessible matching instance. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

namespace Described
variable {i j l r : U → ℕ} {A : U → Instance} (d : Described k x A)
include d

theorem S : Count k x (fun u => (A u).plan.S) := by
  have a := divN d.size.guards 2
  have b := (a.add d.size.anchor).pred
  have t := count_range (b.sub a)
    (fun u i => (A u).plan.listStep 4 2 ((A u).s.guards/2+i)) (by
      intro V f z i src idx
      exact (d.take f src).listStep (Count.const _ _ 4) (Count.const _ _ 2)
        ((liftN a f src).add idx))
  apply (((Count.const k x 400).mul d.Z).add t).congr
  intro u
  rw [Size.Plan.S,Size.Plan.coreSteps,Finset.sum_Ico_eq_sum_range]
  rfl

theorem connecting (a : Count k x r) : Count k x (fun u => (A u).plan.bridge (r u)) :=
  let c := Count.const k x
  let t := fun m n =>
    (d.S.add ((c 2).mul (((c 50).mul d.Z).add ((c m).mul d.size.w)))).add
      ((c 2).mul ((c n).mul d.Z))
  pickN (a.eq (c 0)) ((c 3).mul d.S) (pickN (a.eq (c 1)) (d.S.pow 2)
    (pickN (a.eq (c 9)) (t 2000 25) (pickN (a.eq (c 15)) (t 4000 75) d.S)))

theorem intra (a : Count k x r) (b : Count k x i) :
    Count k x (fun u => (A u).plan.intra (r u) (i u)) :=
  let c := Count.const k x
  let t := fun m => d.listStep (c m) (a.sub (c m)) b
  pickN (intervalT a 4 8) (t 4) (pickN (intervalT a 10 14) (t 10)
    (pickN (intervalT a 16 20) (t 16) (pickN (b.eq d.size.base) (d.connecting a) (c 118))))

theorem program : Programmed k x (fun u => (A u).plan.program) :=
  ⟨d.size,d.S,fun _ f _ _ _ src a b => (d.take f src).intra a b⟩

theorem write : Fast k x (fun u => binary (bits (A u).word)) := d.program.spaced.print

end Described
end SquareHP.Binary.IO
