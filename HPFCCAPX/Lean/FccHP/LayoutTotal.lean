module

public import FccHP.LayoutSlot

/-! A closed expression for the exact gate count, independent of the original instance bits. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

def initGates (r d k : ℕ) := (r+r+1)*d+(k+1)*(d*extra k)

theorem total (u : Data) (idx : Cell D ≃ Fin d) (h : limit u k ≤ r) :
    (boot idx u k r).bank.n = initGates r d k := by
  have e : Fintype.card (Cell D) = d := Fintype.card_congr idx |>.trans (Fintype.card_fin _)
  have c (j : Fin (k+1)) :
      (∑ x : Pins D r, if slot u r j = x.1 then extra k else 0) = d*extra k := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [e]
  unfold boot Bus.layer
  rw [Bus.grow_size]
  change 0 + (∑ i, (first (D := D) u k ((address idx r).symm i)).cost) = _
  rw [zero_add,Equiv.sum_comp (address idx r).symm (fun i => (first u k i).cost)]
  simp only [first_cost u h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp [c,initGates,Pins,Axis,e]

def gates (k d L T : ℕ) :=
  let r := radius L T
  initGates r d k + T * layerCost r d + (L+T+1)*(1+d*(1+1))

theorem gates_eq {P : Source.Problem} (A : Algorithm P) (u : Data) :
    (A.input u).n = gates (A.cap u) A.alphabet (limit u (A.cap u))
      (A.evaluator.time.eval (limit u (A.cap u))) := by
  change (outputs A.index u (A.cap u) (limit u (A.cap u))
    (A.evaluator.time.eval (limit u (A.cap u)))).bank.n = _
  rw [finalCost,total _ _ (by unfold Source.radius; omega)]
  rfl

end FccHP.Layout
