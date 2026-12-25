module

public import FccHP.NetBoot

/-! Assemble the complete schedule from three loop nests. Time and space dimensions are polynomial functions of the input length. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {P : Source.Problem} (A : Algorithm P) (C : Context S)

open Polynomial

theorem params :
    Params C (fun s => A.cap (C.u s))
      (fun s => radius (limit (C.u s) (A.cap (C.u s))) (Flat.time A (C.u s))) := by
  refine ⟨polynomial C A.length,?_,fun _ => Nat.le_add_right _ _⟩
  refine (polynomial C (A.L + Polynomial.C 2 * A.T)).congr ?_
  intro s
  simp only [Algorithm.L,Algorithm.T,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_one]
  rfl

theorem steps : Num C 2 (fun s => Flat.time A (C.u s)) := by
  refine (polynomial C A.T).congr ?_
  intro s
  simp only [Algorithm.T,Algorithm.L,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_one]
  rfl

theorem width : Num C 2 (fun s => limit (C.u s) (A.cap (C.u s))+Flat.time A (C.u s)) := by
  refine (polynomial C (A.L + A.T)).congr ?_
  intro s
  simp only [Algorithm.T,Algorithm.L,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_one]
  rfl

theorem columns : Columns C 27 64 (fun s => Flat.nodes A (C.u s)) := by
  have p := params A C
  have j := steps A C
  have a := Net.boot A.index p
  have b := run A.index p j
  have c := readout A.index p j (width A C)
  exact (a.append b (by decide)).append c (by decide)
end FccHP.Net
