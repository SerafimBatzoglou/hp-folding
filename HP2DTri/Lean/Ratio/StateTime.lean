module
public import Ratio.FiniteTime
public import Ratio.Rate

/-! A right-to-left finite scan can label any desired suffix. A left-to-right
scan may then consult the label of the unprocessed suffix at every step. -/
@[expose] public section
namespace Ratio.Cost

variable {U A B : Type} [Fintype A] [Fintype B] {x : U → Bits}
  {s : U → List ℕ} {i : U → ℕ}

theorem Gaps.drop (a : Gaps x s) (k : Num x i) : Gaps x (fun u => (s u).drop (i u)) where
  len := (a.len.sub k).congr fun _ => List.length_drop.symm
  get := by
    intro V g y j src ix
    apply (a.get g src ((k.via g src).add ix)).congr
    intro v
    simp [request]

theorem Gaps.scan (a : Gaps x s) (f : Flags → A) (step : Flag → A → A)
    (e : ∀ k w, f (k::w) = step k (f w)) :
    Named x (fun u => f ((s u).map flag)) := by
  let state := fun u j => f (((s u).drop ((s u).length-j)).map flag)
  have base : Named x (fun u => state u 0) := by
    apply (Named.fixed _ (f [])).congr
    intro u
    simp only [state,Nat.sub_zero,List.drop_length,List.map_nil]
  have full : Named x (fun u => state u (s u).length) := by
    apply Named.iterate a.len base
    intro V g y j source ix prev
    have n := a.len.via g source
    have k := (a.get g source (n.sub ix.succ)).flag
    apply ((ix.lt n).select (k.map₂ prev step) prev).congr
    intro v
    dsimp only [state]
    by_cases b : j v < (s (g v)).length
    · rw [ite_eq_left b]
      have h : (s (g v)).length - (j v + 1) < (s (g v)).length := by omega
      rw [List.drop_eq_getElem_cons h,List.map_cons,e]
      simp [request,h,show (s (g v)).length - (j v+1) + 1 = (s (g v)).length - j v by omega]
    · rw [ite_eq_right b]
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt b),
        Nat.sub_eq_zero_of_le (show (s (g v)).length ≤ j v+1 by omega)]
  exact full.congr fun _ => by simp [state]

theorem Gaps.profile {ι : Type} {G : Graph ι} (a : Gaps x s) (P : Profiles G A)
    (k : Num x i) :
    Named x (fun u => P.node (((s u).drop (i u)).map flag)) :=
  (a.drop k).scan P.node P.extend (fun _ _ => rfl)

/-- Position j looks at the actual next symbol and the suffix *after*
it. The function remains total at out-of-range indices. -/
def advance (f : Flags → A) (step : B → Flag → A → B) (start : B)
    (s : List ℕ) : ℕ → B
  | 0 => start
  | j+1 => step (advance f step start s j) (flag (request s j))
      (f ((s.drop (j+1)).map flag))

theorem Gaps.thread (a : Gaps x s) (f : Flags → A) (push : Flag → A → A)
    (e : ∀ k w, f (k::w) = push k (f w))
    (step : B → Flag → A → B) (start : B) (k : Num x i) :
    Named x (fun u => advance f step start (s u) (i u)) := by
  apply Named.iterate (state := fun u => advance f step start (s u)) k (Named.fixed _ start)
  intro V g y j src ix prev
  have symbol := (a.get g src ix).flag
  have future := ((a.via g src).drop ix.succ).scan f push e
  exact (prev.map₂ symbol Prod.mk).map₂ future (fun p z => step p.1 p.2 z)

end Ratio.Cost
