module

public import SquareHP.Climb

/-! A horizontal segment, followed by a positive vertical segment.
    The last site on the horizontal is used exactly once. -/
@[expose] public section
namespace SquareHP.Draw.Climb
variable {S : Site → Prop} {a b y : ℤ}

def Between (a b x : ℤ) := a ≤ x ∧ x ≤ b ∨ b ≤ x ∧ x ≤ a

theorem across (ok : ∀ x, Between a b x → S (x,y)) :
    Climb a y b 1 (1+(b-a).natAbs) S := by
  let k := (b-a).natAbs
  let X (i : ℕ) := if a ≤ b then a+(i:ℤ) else a-(i:ℤ)
  let f (i : ℕ) : Site := if i ≤ k then (X i,y) else (b,y+1)
  have endX : X k = b := by unfold X k; split <;> omega
  have left (i) (h : i ≤ k) : f i = (X i,y) := ite_eq_left h
  have right : f (1+k) = (b,y+1) := ite_eq_right (by omega)
  refine ⟨f,?_,right,?_,?_,?_⟩
  · simp [f,X]
  · intro i hi
    change i < 1+k at hi
    rw [left i (by omega)]
    by_cases u : i = k
    · rw [u,endX,Nat.add_comm k,right]
      simpa [Prod.mk_add_mk] using adj_add (by decide : (0,1) ∈ dirs) (b,y)
    rw [left (i+1) (by omega)]
    unfold X
    split
    · simpa [Prod.mk_add_mk,add_assoc] using
        adj_add (by decide : (1,0) ∈ dirs) (a+(i:ℤ),y)
    simpa [Prod.mk_add_mk,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using
      adj_add (by decide : (-1,0) ∈ dirs) (a-(i:ℤ),y)
  · intro i j lt hj
    change j ≤ 1+k at hj
    rw [left i (by omega)]
    rcases hj.eq_or_lt with rfl|v
    · rw [right]
      simp
    rw [left j (by omega)]
    intro h
    have : X i = X j := congrArg Prod.fst h
    unfold X at this
    split at this <;> omega
  intro i hi
  change i < 1+k at hi
  rw [left i (by omega)]
  refine ⟨le_rfl,by dsimp; omega,ok _ ?_⟩
  unfold Between X
  unfold k at hi
  split <;> omega

theorem shift {h : ℕ} (height : 0 < h) (ok : ∀ x j, y ≤ j → j < y+h → Between a b x → S (x,j)) :
    Climb a y b h (h+(b-a).natAbs) S := by
  have l := across (a := a) (b := b) (y := y) (S := S) (fun x => ok x y le_rfl (by omega))
  have r := rise (S := S) b (y+1) (h-1) (fun j lo hi =>
    ok b j (by omega) (by omega) (by unfold Between; omega))
  have c := l.join r
  rw [show 1+(h-1) = h by omega,show 1+(b-a).natAbs+(h-1) = h+(b-a).natAbs by omega] at c
  exact c

end SquareHP.Draw.Climb
