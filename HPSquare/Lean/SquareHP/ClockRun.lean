module

public import SquareHP.Ribbon

/-! Passing between a geometric run and its spelling by a clock.
    When the interior is relettered only the two endpoints are
    prescribed. If the plan agrees we keep every intermediate rank. -/
@[expose] public section
namespace SquareHP.Draw
variable {a b d m n : ℕ} {x y z : Site} {S T U : Site → Prop} {c : ℕ → ℕ}
  {v : ℕ → Site}

theorem Reads.run (r : Reads c v a b S) (ab : a ≤ b) (len : c b = c a+n) :
    Run (v a) (v b) (n+1) S := by
  obtain ⟨f,k,e,h,w⟩ := r
  refine ⟨by omega,fun i => f (c a+i),?_,?_,?_,?_,?_⟩
  · exact k a le_rfl ab
  · dsimp only
    rw [Nat.add_sub_cancel,← len]
    exact k b ab le_rfl
  · intro i hi
    dsimp only
    rw [← Nat.add_assoc]
    exact e _ (by omega) (by omega)
  · intro i j lt hi
    exact h _ _ (by omega) (by omega) (by omega)
  intro i hi
  exact w _ (by omega) (by omega)

theorem Run.glue (r : Run x y (m+1) S) (s : Run y z (n+1) T)
    (sep : ∀ p, S p → T p → p = y) (l : ∀ p, S p → U p) (w : ∀ p, T p → U p) :
    Run x z (m+n+1) U := by
  let d (k : ℕ) := if k = 0 then 0 else if k = 1 then m else m+n
  let y' (k : ℕ) := if k = 0 then x else if k = 1 then y else z
  have mono : Monotone d := by
    intro i j h
    unfold d
    split_ifs <;> omega
  have p : Reads d y' 0 1 S := Reads.single (n := m) (a := 0) r (by simp [d])
  have q : Reads d y' 1 2 T := Reads.single (n := n) (a := 1) s rfl
  exact (p.join q (by decide) (by decide) mono sep l w).run (n := m+n) (by decide) (by simp [d])

theorem Run.reletter (r : Run x y (n+1) S) (len : c b = c a+n) :
    ∃ v, Reads c v a b S ∧ v a = x ∧ v b = y := by
  obtain ⟨_,f,l,t,e,h,w⟩ := r
  rw [Nat.add_sub_cancel] at t
  refine ⟨fun i => f (c i-c a),⟨fun j => f (j-c a),fun _ _ _ => rfl,?_,?_,?_⟩,?_,?_⟩
  · intro i lo hi
    dsimp only
    rw [show i+1-c a = i-c a+1 by omega]
    exact e _ (by omega)
  · intro i j lo lt hi
    exact h _ _ (by omega) (by omega)
  · intro i lo hi
    exact w _ (by omega)
  · simpa only [Nat.sub_self] using l
  simp only [len,Nat.add_sub_cancel_left,t]

end SquareHP.Draw
