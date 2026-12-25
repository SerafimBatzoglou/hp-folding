module

public import CubicHP.StackFast

/-! Hardwire a fixed rational request and discharge the machine interface from four programs. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial Ratios

def prepend : Tape → Code
  | [] => .skip
  | b::x => prepend x ;;ₛ .put .data b

theorem prepend_run (x y : Tape) :
    Acts (prepend x) y (x ++ y) (2*x.length+1) := by
  induction x with
  | nil => exact Acts.skip _
  | cons b x ih =>
    have h : Acts (.put .data b) (x ++ y) (b :: (x ++ y)) 1 :=
      fun f => ⟨1,le_rfl,put_data _ _ f _ _⟩
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih.seq h

variable {U V : Type} {a : U → Tape} {b : V → Tape}
  {f : Factor → U → V}

def given (a : U → Tape) (z : Factor × U) := pairBits (request z.1) (a z.2)

theorem fix (h : Fast Prod.fst (given a) (fun z => b (f z.1 z.2))) (r : Factor) :
    Poly a b (f r) := by
  have e : Fast (fun _ : U => r) a (fun u => given a (r,u)) := by
    let x := pairBits (request r) []
    refine ⟨prepend x,fun _ => ⟨C (2*x.length+1),fun u _ => ?_⟩⟩
    rw [eval_C]
    have eq : given a (r,u) = x ++ a u := by simp [given,x,pairBits]
    dsimp only
    rw [eq]
    exact prepend_run _ _
  exact Fast.poly r (e.trans (h.pull (fun u => (r,u))))

/-- A stack implementation contract for all six fields of the reduction. -/
structure Implementation {T : Task} (F : Maps T) : Prop where
  ratio : Fast id request (fun r => request (F.ratio r))
  inverse : Fast id request (fun r => request (F.ratio.symm r))
  target : Fast Prod.fst (given T.enc) (fun z => binary (F.target z.1 z.2))
  solution : Fast Prod.fst (given T.pair) (fun z => binary (F.solution z.1 z.2.1 z.2.2))

theorem effective {T : Task} {F : Maps T} (h : Implementation F) : F.Effective where
  ratio := h.ratio.computes
  inverse := h.inverse.computes
  target := Fast.computes h.target
  solution := Fast.computes h.solution
  target_time := fix (f := F.target) h.target
  solution_time := fix (f := fun r (q : T.Query) => F.solution r q.1 q.2) h.solution

theorem sufficient (h : ∀ (T : Task) (A : T.Approximation) (H : Hardware T),
    Implementation (H.reduction A)) : APXHard :=
  Hardware.of_effective fun T A H => effective (h T A H)

end CubicHP.Machine.Stack
