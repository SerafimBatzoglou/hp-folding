module

public import SquareFold.MixedSlot

/-! Every subset of a free bin can be assigned distinct center
ranks in one of the gaps, after restricting both inventories. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u y z : ℤ}
    {x v : ℕ → ℤ} {i j : ℕ} {U V G : Finset ℤ}

def flags (rev : Bool) (B : Finset (Idx w)) (v : ℕ → ℤ) (n i : ℕ) :=
  decide (v ((n+i)%n) ∈ singles rev B)

theorem listed (s : Sides A B) (l : A ⊆ D) (r : B ⊆ D)
    (C : U ⊆ X rev (centers A)) (T : V ⊆ tokens rev B)
    (p : Listing (Sites.period w) U x) (q : Listing (Sites.period w) V v) :
    Rows (Sites.board rev D) (V ∩ singles rev B) U.card V.card x
      (fun i => v (V.card+i)) (flags rev B v V.card) := by
  have z := build_rows s l r C T p q 0
  rw [Nat.zero_add] at z
  exact z

theorem avoid (s : Sides A B) (d : Disjoint A B)
    (T : V ⊆ tokens rev B) (q : Listing (Sites.period w) V v)
    (g : z ∈ Swing.free rev A B) (u : ℤ) (i : ℕ) :
    let P := Sites.period w
    let t := roll P u z + P
    t+4 ≤ v (V.card+i) ∨ v (V.card+i)+margin (flags rev B v V.card i) ≤ t := by
  let j := V.card+i
  have a (k : ℕ) := clear_lap s d g (T (q.mem (j%V.card) (Nat.mod_lt _ q.pos))) k (j/V.card)
  have a₁ := a 1
  have a₂ := a 2
  dsimp only [j,Nat.cast_one,Nat.cast_ofNat,mul_one] at a₁ a₂
  dsimp only [flags]
  rw [q.lap (V.card+i)]
  unfold roll
  split <;> omega

def Placement (U G : Finset ℤ) (X Y : ℕ → ℕ) (j : ℕ) :=
  ∀ z ∈ G, ∃ i, Y j ≤ i ∧ i < X (j+1) ∧ i%U.card = Arcs.count U z

theorem place (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (C : U ⊆ X rev (centers A)) (T : V ⊆ tokens rev B)
    (p : Listing (Sites.period w) U x) (q : Listing (Sites.period w) V v)
    (h : u ∈ armB rev B) (g : G ⊆ oneBin rev A B u) (sub : G ⊆ U) :
    let R := listed s l r C T p q
    ∃ i, i < V.card ∧ Placement U G R.X R.Y i := by
  intro R
  let P := Sites.period w
  have hp : 0 < P := (Sites.board rev A).pos
  have bounds (y : ℤ) (m : y ∈ V) : u-1 < y+P ∧ y < u-1+P := by
    have a := same_room (first_site (T m)) (label_site h)
    have b := same_room (label_site h) (first_site (T m))
    unfold P
    omega
  obtain ⟨j,hj,low,high⟩ := q.window hp bounds
  have fits : Placement U G R.X R.Y j := by
    intro z m
    have free := one_sub (g m)
    have a := q.last_before hp hj low
      (fun y i => token_before d h (g m) (T i))
    have b : roll P (u-1) z + P < v (V.card+(j+1)) := by
      have := same_room (label_site h) (free_sub free).1
      unfold P roll
      split <;> omega
    have step := avoid s d T q free (u-1) j
    have endpt := avoid s d T q free (u-1) (j+1)
    have := margins (flags rev B v V.card (j+1))
    refine ⟨lifted U (u-1) z,R.y_le.mpr ?_,R.x_lt.mpr ?_,lifted_mod (sub m) _⟩
    · rw [p.coord (sub m)]
      exact step.resolve_left (by omega)
    rw [p.coord (sub m)]
    unfold P at b
    exact endpt.resolve_right (by omega)
  rcases lt_or_ge j V.card with m|m
  · exact ⟨j,m,fits⟩
  let i := j-V.card
  have e : j = i+V.card := by unfold i; omega
  refine ⟨i,by omega,?_⟩
  intro z hz
  obtain ⟨k,e₁,e₂,e₃⟩ := fits z hz
  rw [e,(R.wheel.period i).2] at e₁
  rw [e,Nat.add_right_comm,(R.wheel.period (i+1)).1] at e₂
  refine ⟨k-U.card,by omega,by omega,?_⟩
  rw [← e₃,← Nat.add_mod_right (k-U.card),Nat.sub_add_cancel (by omega)]

end SquareFold.Mixed
