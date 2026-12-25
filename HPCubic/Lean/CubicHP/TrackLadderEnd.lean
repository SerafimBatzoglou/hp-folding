module

public import CubicHP.TrackRibbonRoutes

/-! A final ordinary ladder. A preceding walk may go past the
intermediate diagonal in coordinate sum, provided its first
coordinate is strictly below the start of the ladder. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def withLadder (k d n : ℕ) (f : Line) : Line :=
  fun i => if i < d then f i else move k (ladder (n-d) (i-d))

structure Stem (k d : ℕ) (f : Line) : Prop where
  run : Weave.Run f d
  last : f d = diag k
  zone : ∀ i < d, Slab (k+1) false (f i) ∧ X (f i) < (k:ℤ)

namespace Stem
variable {k d n i : ℕ} {f : Line} (s : Stem k d f) (g : d+2 ≤ n) (e : (n-d)%2 = 0)

theorem after (f : Line) (k : ℕ) (l : d ≤ i) :
    withLadder k d n f i = move k (ladder (n-d) (i-d)) := ite_eq_right l.not_gt

include s g

theorem agree (l : i ≤ d) : withLadder k d n f i = f i := by
  rcases l.eq_or_lt with rfl|u
  · rw [after _ _ le_rfl,s.last,Nat.sub_self]
    simp [ladder,show 0 < (n-i)/2 by omega,move,diag,X,Y,Z]
  exact ite_eq_left u

omit s in
theorem ending : withLadder k d n f n = diag (k+1) := by
  rw [after _ _ (by omega)]
  simp [ladder,show ¬n-d < (n-d)/2 by omega,move,diag,X,Y,Z]

theorem separated (i j : ℕ) (a : i < d) (b : d ≤ j) :
    withLadder k d n f i ≠ withLadder k d n f j := by
  rw [s.agree g a.le,after _ _ b]
  intro x
  have z := (s.zone i a).2
  rw [x] at z
  unfold ladder at z
  split_ifs at z <;> simp [move,X] at z

theorem slab (free : Bool) (l : i < n) : Slab (k+1) free (withLadder k d n f i) := by
  by_cases u : i < d
  · rw [s.agree g u.le]
    obtain ⟨x,y,z,r⟩ := (s.zone i u).1
    exact ⟨x,y,z,.inl (r.resolve_right fun v => Bool.false_ne_true v.1)⟩
  rw [after _ _ (by omega)]
  apply Slab.shift (by omega)
  rw [Nat.add_sub_cancel_left]
  exact ladder_slab free (by omega)

include e in
theorem complete : Weave.Run (withLadder k d n f) n := by
  have r := move_run k (ladder_run e)
  constructor
  · intro i hi j hj h
    rcases lt_or_ge i d with u|u <;> rcases lt_or_ge j d with v|v
    · rw [s.agree g u.le,s.agree g v.le] at h
      exact s.run.simple _ u.le _ v.le h
    · exact False.elim (s.separated g i j u v h)
    · exact False.elim (s.separated g j i v u h.symm)
    rw [after _ _ u,after _ _ v] at h
    have := r.simple (i-d) (by omega) (j-d) (by omega) h
    omega
  intro i l
  by_cases a : i < d
  · rw [s.agree g a.le,s.agree g a]
    exact s.run.step _ a
  rw [after _ _ (by omega),after _ _ (by omega),show i+1-d=i-d+1 by omega]
  exact r.step _ (by omega)

theorem paid {H : ℕ → Prop} {q : ℕ} (p : Wins f d H q) (bonus : Bool)
    (x : bonus → d+4 ≤ n ∧ H d ∧ H (n-1)) :
    Wins (withLadder k d n f) n H (q+bonus.toNat) := by
  cases bonus
  · exact p.extend (by omega) (fun _ => s.agree g)
  obtain ⟨l,m,h⟩ := x rfl
  apply p.late (i := d) (j := n-1) (fun _ => s.agree g) (by omega) (by omega)
  apply hit_intro (by omega) (by omega) m h
  rw [after _ _ le_rfl,after _ _ (by omega),Nat.sub_self]
  apply move_adj
  have z : ladder (n-d) 0 = (0,0,0) := by simp [ladder,show 0 < (n-d)/2 by omega]
  have y : ladder (n-d) (n-1-d) = (0,1,0) := by
    simp [ladder,show ¬n-1-d < (n-d)/2 by omega,show n-1-d < n-d by omega]
    omega
  rw [z,y]; decide

end Stem
end CubicHP.Ratio.Slide.Board
