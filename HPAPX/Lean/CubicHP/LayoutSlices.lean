module

public import CubicHP.LayoutGroups

/-! Emit the shrinking update layers in reverse radius order at absolute starting offsets. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Sim
variable {M : Computer} (E : Enumeration M) {n : ℕ}

def slice (n i stop : ℕ) (p : Rates) : List Row :=
  let m := stop - updates E n (i+1)
  let r := n+i
  (layer E.next (E.pins r) m
    (number E p (m - total E p (r+1))) (fun _ => 0)).rows

def slices (n t stop : ℕ) (p : Rates) :=
  (List.finRange t).reverse.flatMap (fun i =>
    slice E n i.val stop (if i.val+1 = t then p else later E))

theorem slices_succ (n t stop : ℕ) (p : Rates) :
    slices E n (t+1) stop p =
      slice E n t stop p ++ slices E n t stop (later E) := by
  rw [slices,List.finRange_succ_last,List.reverse_append,List.reverse_singleton,
    ← List.map_reverse,List.singleton_append,List.flatMap_cons,List.flatMap_map]
  simp only [Fin.val_last,ite_true,slices,ite_self,Fin.val_castSucc]
  apply congrArg (_ ++ ·)
  apply List.flatMap_congr
  intro i _
  rw [ite_eq_right (by omega : ¬i.val+1=t+1)]

theorem sliced (w : Pin M n) (t m : ℕ) (p : Rates) :
    let start := m + total E p (n+t)
    (observe E w t start (number E p m)).rows =
      slices E n t (start + updates E n t) p := by
  induction t generalizing m p with
  | zero => rfl
  | succ t ih =>
    let a := m + total E p (n+t.succ)
    let b := total E (later E) (n+t)
    have h := prices_later (n := n+t) E
    have main := ih a (later E)
    change (observe E w t (a+b) (number E (later E) a)).rows =
      slices E n t (a+b+updates E n t) (later E) at main
    dsimp only
    rw [slices_succ,observe]
    simp only [before,front,layer_size,h.whole E,h.locations E]
    rw [main]
    have eq : a+b+updates E n t = a+updates E n t.succ := by
      rw [updates]
      unfold b
      omega
    rw [eq]
    apply congrArg (· ++ _)
    rw [slice]
    rw [Nat.add_sub_cancel,show m + total E p (n+(t+1)) - total E p (n+t+1) = m from Nat.add_sub_cancel _ _]
    exact layer_data _ _ _ _ _ _

theorem device_rows {d : ℕ} (start : Fin d) (a : Pattern d) (w : Pin M n)
    (t m : ℕ) (ρ : Fin d → ℕ) :
    (device E start a w t m ρ).rows =
      (layer (initial M start a) (E.pins (n+t)) m ρ (fun _ => ρ start)).rows ++
      slices E n t (m+windowSize E n t) first := by
  have h := prices_initial (M := M) (n := n+t) start a
  simp only [device,before,front,layer_size,h.whole E,h.locations E]
  rw [sliced,windowSize,Nat.add_assoc]

end CubicHP.Wires.Layout
