module

public import CubicHP.CutWinner

/-! Join two paths in absolute time through a relative-time bridge.
The bridge may have no interior. Each outside path may be a singleton. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
open Weave

structure Piece (f : Line) (a b : ℕ) (P : Site → Prop) : Prop where
  order : a ≤ b
  mem : ∀ i, a ≤ i → i ≤ b → P (f i)
  step : ∀ i, a ≤ i → i < b → Adj (f i) (f (i+1))
  simple : ∀ i, a ≤ i → i ≤ b → ∀ j, a ≤ j → j ≤ b → f i = f j → i = j

structure Bridge (g : Line) (b c : ℕ) (u v : Site) (Q : Site → Prop) : Prop where
  gap : b < c
  run : Weave.Run g (c-b)
  left : g 0 = u
  right : g (c-b) = v
  inside : ∀ i, 0 < i → i < c-b → Q (g i)

def splice (f g h : Line) (b c i : ℕ) :=
  if i ≤ b then f i else if i < c then g (i-b) else h i

def close (f g : Line) (b i : ℕ) :=
  if i ≤ b then f i else g (i-b)

variable {a b c d i j : ℕ} {f g h : Line} {P Q R : Site → Prop}

theorem Piece.shift (l : a ≤ b) (u : Weave.Run f (b-a)) (p : ∀ i ≤ b-a, P (f i)) :
    Piece (fun i => f (i-a)) a b P := by
  refine ⟨l,fun i _ _ => p _ (by omega),?_,?_⟩
  · intro i lo hi
    rw [show i+1-a = i-a+1 by omega]
    exact u.step _ (by omega)
  intro i lo hi j lo' hi' e
  have := u.simple (i-a) (by omega) (j-a) (by omega) e
  omega

theorem splice_left (l : i ≤ b) : splice f g h b c i = f i := by
  rw [splice,ite_eq_left l]

theorem splice_right (e : b < c) (l : c ≤ i) : splice f g h b c i = h i := by
  rw [splice,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem Bridge.onSplice (r : Bridge g b c (f b) (h c) Q) (l : b ≤ i) (u : i ≤ c) :
    splice f g h b c i = g (i-b) := by
  have := r.gap
  rcases l.eq_or_lt with rfl|m
  · rw [splice_left le_rfl,Nat.sub_self,r.left]
  rcases u.eq_or_lt with rfl|v
  · rw [splice_right r.gap le_rfl,r.right]
  rw [splice,ite_eq_right (by omega),ite_eq_left v]

theorem Piece.join (s : Piece f a b P) (t : Piece h c d R)
    (r : Bridge g b c (f b) (h c) Q)
    (pq : ∀ p, P p → Q p → False) (pr : ∀ p, P p → R p → False)
    (qr : ∀ p, Q p → R p → False) :
    Piece (splice f g h b c) a d (fun p => P p ∨ Q p ∨ R p) := by
  have := s.order
  have := r.gap
  have := t.order
  have mid (k : ℕ) (l : b < k) (u : k < c) : Q (g (k-b)) :=
    r.inside _ (by omega) (by omega)
  refine ⟨by omega,?_,?_,?_⟩
  · intro i lo hi
    unfold splice
    split_ifs
    · exact .inl (s.mem _ lo (by omega))
    · exact .inr (.inl (mid _ (by omega) (by omega)))
    · exact .inr (.inr (t.mem _ (by omega) hi))
  · intro i lo hi
    by_cases l : i < b
    · rw [splice_left l.le,splice_left l]
      exact s.step _ lo l
    by_cases u : i < c
    · rw [r.onSplice (by omega) u.le,r.onSplice (by omega) u,show i+1-b=i-b+1 by omega]
      exact r.run.step _ (by omega)
    rw [splice_right r.gap (by omega),splice_right r.gap (by omega)]
    exact t.step _ (by omega) hi
  intro i lo hi j lo' hi' e
  unfold splice at e
  split_ifs at e
  · exact s.simple _ lo (by omega) _ lo' (by omega) e
  · exact False.elim (pq _ (s.mem i lo (by omega)) (e.symm ▸ mid j (by omega) (by omega)))
  · exact False.elim (pr _ (s.mem i lo (by omega)) (e.symm ▸ t.mem j (by omega) hi'))
  · exact False.elim (pq _ (s.mem j lo' (by omega)) (e ▸ mid i (by omega) (by omega)))
  · have := r.run.simple (i-b) (by omega) (j-b) (by omega) e
    omega
  · exact False.elim (qr _ (mid i (by omega) (by omega)) (e.symm ▸ t.mem j (by omega) hi'))
  · exact False.elim (pr _ (s.mem j lo' (by omega)) (e ▸ t.mem i (by omega) hi))
  · exact False.elim (qr _ (mid j (by omega) (by omega)) (e ▸ t.mem i (by omega) hi))
  exact t.simple _ (by omega) hi _ (by omega) hi' e

theorem close_left (l : i ≤ b) : close f g b i = f i := by
  rw [close,ite_eq_left l]

theorem Piece.seal (s : Piece f 0 b P) (r : Bridge g b c (f b) (f 0) Q)
    (pq : ∀ p, P p → Q p → False) : Circuit (close f g b) c := by
  have := r.gap
  have last (k : ℕ) (l : b ≤ k) : close f g b k = g (k-b) := by
    rcases l.eq_or_lt with rfl|u
    · rw [close_left le_rfl,Nat.sub_self,r.left]
    rw [close,ite_eq_right (by omega)]
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj e
    unfold close at e
    split_ifs at e
    · exact s.simple _ (Nat.zero_le _) (by omega) _ (Nat.zero_le _) (by omega) e
    · have q : Q (g (j-b)) := r.inside _ (by omega) (by omega)
      exact False.elim (pq _ (s.mem i (Nat.zero_le _) (by omega)) (e.symm ▸ q))
    · have q : Q (g (i-b)) := r.inside _ (by omega) (by omega)
      exact False.elim (pq _ (s.mem j (Nat.zero_le _) (by omega)) (e ▸ q))
    have := r.run.simple (i-b) (by omega) (j-b) (by omega) e
    omega
  · intro i hi
    by_cases u : i < b
    · rw [close_left u.le,close_left u]
      exact s.step i (Nat.zero_le _) u
    rw [last i (by omega),last (i+1) (by omega),show i+1-b=i-b+1 by omega]
    exact r.run.step _ (by omega)
  rw [last c (by omega),r.right,close_left (Nat.zero_le _)]

end CubicHP.Ratio.Slide
