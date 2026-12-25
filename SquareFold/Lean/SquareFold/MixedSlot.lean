module

public import SquareFold.MixedBin

/-! Locate the window ending at the next retained partner.
Use ordinals in the lifted rows, including cuts in the padding. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {u y z P : ℤ}
    {x v : ℕ → ℤ} {i j : ℕ} {U V : Finset ℤ}

theorem Listing.window (p : Listing P V v) (_pos : 0 < P)
    (room : ∀ y ∈ V, u < y+P ∧ y < u+P) :
    ∃ j, j < 2*V.card ∧ v (V.card+j) < u+2*P ∧ u+2*P ≤ v (V.card+(j+1)) := by
  let q := p.toLine.offset V.card
  let t := q.cut (u+2*P)
  have a := room (v 0) (p.mem 0 p.pos)
  have cap : t ≤ 2*V.card := by
    apply q.cut_le.mpr
    rw [show V.card + 2*V.card = 0+V.card+V.card+V.card by omega,p.period,p.period,p.period]
    omega
  have h : ¬t ≤ 0 := by
    intro e
    have r : u+2*P ≤ v (V.card+0) := q.cut_le.mp e
    rw [add_comm V.card,p.period] at r
    omega
  refine ⟨t-1,by omega,lt_of_not_ge (fun e => ?_),q.cut_le.mp (by omega)⟩
  have e' : t ≤ t-1 := q.cut_le.mpr e
  omega

theorem Listing.last_before (p : Listing P V v) (pos : 0 < P)
    (h : j < 2*V.card) (e : v (V.card+j) < u+2*P)
    (g : ∀ y ∈ V, roll P u y < roll P u z) :
    v (V.card+j) < roll P u z + P := by
  rcases lt_or_ge j V.card with l|l
  · have r := g (v j) (p.mem j l)
    rw [add_comm,p.period]
    unfold roll at *
    split_ifs at * <;> omega
  have r := g (v (j-V.card)) (p.mem _ (by omega))
  rw [show V.card+j = j-V.card+V.card+V.card by omega,p.period,p.period] at e ⊢
  unfold roll at *
  split_ifs at * <;> omega

def lifted (U : Finset ℤ) (u z : ℤ) :=
  Arcs.count U z + U.card + if z < u then U.card else 0

theorem Listing.coord (p : Listing P U x) (m : z ∈ U) (u : ℤ) :
    x (lifted U u z) = roll P u z + P := by
  unfold lifted roll
  split
  · rw [p.period,p.period,p.at_rank m]
  rw [add_zero,p.period,p.at_rank m]

theorem lifted_mod (m : z ∈ U) (u : ℤ) :
    lifted U u z % U.card = Arcs.count U z := by
  have h := Finset.mem_range.mp (Arcs.count_mem m)
  unfold lifted
  split <;> simp only [add_zero,Nat.add_mod_right,Nat.mod_eq_of_lt h]

theorem lifted_inj (p : Listing P U x) (u : ℤ) :
    Set.InjOn (lifted U u) U := by
  intro z i y j e
  have z' := congrArg (fun k => k % U.card) e
  rw [lifted_mod i,lifted_mod j] at z'
  exact (p.at_rank i).symm.trans ((congrArg x z').trans (p.at_rank j))

end SquareFold.Mixed
