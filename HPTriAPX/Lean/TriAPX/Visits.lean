module
public import TriAPX.Socket

/-! Horizontal paired visits. Turn the second copy through 180 degrees,
and independently reverse the traversal direction of either copy. -/
@[expose] public section
namespace TriAPX.Strip

def turn (j : ℤ) (top : Bool) (z : Site) : Site :=
  if top then (2*j+2-z.1,1-z.2) else z

def clock (j : ℤ) (rev : Bool) (i : ℤ) := if rev then steps j-i else i

def walk (j : ℤ) (top rev : Bool) (i : ℤ) := turn j top (lower j (clock j rev i))

variable {j i k : ℤ} {x y : Site} (top rev : Bool)

theorem turn_inj (j : ℤ) : Function.Injective (turn j top) := by
  intro x y eq
  cases top
  · exact eq
  simp only [turn,ite_true,Prod.mk.injEq] at eq
  exact Prod.ext (by omega) (by omega)

theorem turn_adj (j : ℤ) (h : Adj x y) : Adj (turn j top x) (turn j top y) := by
  cases top
  · exact h
  have t : turn j true y - turn j true x = x-y := by
    ext <;> simp [turn]
  rw [Adj,t]
  exact h.symm

theorem limits (a : 0 ≤ i) (b : i ≤ steps j) : 0 ≤ clock j rev i ∧ clock j rev i ≤ steps j := by
  unfold clock
  split <;> omega

theorem back (i j : ℤ) : clock j rev (clock j rev i) = i := by
  unfold clock
  split <;> omega

theorem clock_ink (h : 0 ≤ j) : ink j (clock j rev i) ↔ ink j i := by
  cases rev
  · rfl
  exact ink_reverse h

theorem edge (h : 0 ≤ j) (a : 0 ≤ i) (b : i < steps j) :
    Adj (walk j top rev i) (walk j top rev (i+1)) := by
  apply turn_adj
  cases rev
  · exact next h a b
  change Adj (lower j (steps j-i)) (lower j (steps j-(i+1)))
  have p := next (j := j) (i := steps j-(i+1)) h (by omega) (by omega)
  rw [show steps j-(i+1)+1 = steps j-i by omega] at p
  exact p.symm

theorem self_avoid (h : 0 ≤ j) (a : 0 ≤ i) (b : i ≤ steps j)
    (c : 0 ≤ k) (d : k ≤ steps j) (eq : walk j top rev i = walk j top rev k) : i = k := by
  have u := limits rev a b
  have v := limits rev c d
  have t := simple h u.1 u.2 v.1 v.2 (turn_inj top j eq)
  exact (back rev i j).symm.trans ((congrArg (clock j rev) t).trans (back rev k j))

theorem apart (rev' : Bool) (h : 0 ≤ j) (a : 0 ≤ i) (b : i ≤ steps j)
    (c : 0 ≤ k) (d : k ≤ steps j) : walk j false rev i ≠ walk j true rev' k := by
  have u := limits rev a b
  have v := limits rev' c d
  have := (location h u.1 u.2).2.2.1
  have := (location h v.1 v.2).2.2.1
  intro eq
  have e := congrArg Prod.snd eq
  simp [walk,turn] at e
  omega

theorem row (h : 0 ≤ j) (x : ℤ) (a : 0 ≤ x) (b : x ≤ 2*j+2) :
    ∃ i, 0 ≤ i ∧ i ≤ steps j ∧ ink j i ∧ walk j top rev i = (x,if top then 1 else 0) := by
  let u := if top then 2*j+2-x else x
  obtain ⟨k,l,r,m,t⟩ := filled h u (by unfold u; split <;> omega) (by unfold u; split <;> omega)
  obtain ⟨a',b'⟩ := limits rev l r
  refine ⟨_,a',b',(clock_ink rev h).mpr m,?_⟩
  rw [walk,back,t]
  cases top <;> simp [turn,u]

theorem cover (j : ℕ) (rev : Bool → Bool) (z : Site) (h : onRows j z) :
    ∃ t i, 0 ≤ i ∧ i ≤ steps j ∧ ink j i ∧ walk j t (rev t) i = z := by
  obtain ⟨x,y⟩ := z
  rcases h with ⟨a,b,h|h⟩
  · change y = 0 at h
    subst y
    exact ⟨false,row false (rev false) (by omega) x a b⟩
  change y = 1 at h
  subst y
  exact ⟨true,row true (rev true) (by omega) x a b⟩

end TriAPX.Strip
