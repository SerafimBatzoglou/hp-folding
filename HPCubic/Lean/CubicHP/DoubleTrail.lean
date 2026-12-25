module

public import CubicHP.ExtraBranch

/-! Inclusive time intervals in the original branch clock. Adjacent
pieces share their endpoint and its time. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave

structure Trail (f : Line) (a b : ℕ) : Prop where
  bound : a ≤ b
  simple : ∀ i, a ≤ i → i ≤ b → ∀ j, a ≤ j → j ≤ b → f i = f j → i = j
  step : ∀ i, a ≤ i → i < b → Adj (f i) (f (i+1))

def join (f : Line) (b : ℕ) (g : Line) : Line := fun i => if i ≤ b then f i else g i

variable {a b c i j : ℕ} {f g : Line}

theorem join_left (f g : Line) (h : i ≤ b) : join f b g i = f i := ite_eq_left h

theorem join_right (f g : Line) (h : b < i) : join f b g i = g i := ite_eq_right h.not_ge

theorem joined (e : f b = g b) (h : b ≤ i) : join f b g i = g i := by
  rcases h.eq_or_lt with rfl|l
  · exact (join_left f g le_rfl).trans e
  exact join_right f g l

namespace Trail

theorem run (p : Trail f 0 b) : Weave.Run f b :=
  ⟨fun i l j r => p.simple i (Nat.zero_le _) l j (Nat.zero_le _) r,
    fun i l => p.step i (Nat.zero_le _) l⟩

theorem map (p : Trail f a b) (T : Site → Site) (inj : Function.Injective T)
    (step : ∀ {x y}, Adj x y → Adj (T x) (T y)) :
    Trail (fun j => T (f j)) a b :=
  ⟨p.bound,fun i l r j s t e => p.simple i l r j s t (inj e),
    fun i l r => step (p.step i l r)⟩

theorem glue (p : Trail f a b) (q : Trail g b c) (e : f b = g b)
    (apart : ∀ i, a ≤ i → i < b → ∀ j, b < j → j ≤ c → f i ≠ g j) :
    Trail (join f b g) a c := by
  have cross (i j : ℕ) (l : a ≤ i) (r : i ≤ b) (s : b < j) (t : j ≤ c) :
      f i ≠ g j := by
    rcases r.eq_or_lt with rfl|r
    · rw [e]
      exact fun x => s.ne (q.simple _ le_rfl (s.le.trans t) _ s.le t x)
    exact apart i l r j s t
  refine ⟨p.bound.trans q.bound,?_,?_⟩
  · intro i l r j s t h
    simp only [join] at h
    split_ifs at h with u v v
    · exact p.simple _ l u _ s v h
    · exact False.elim (cross _ _ l u (by omega) t h)
    · exact False.elim (cross _ _ s v (by omega) r h.symm)
    exact q.simple _ (by omega) r _ (by omega) t h
  intro i l r
  rcases lt_or_ge i b with u|u
  · rw [join_left _ _ u.le,join_left _ _ u]
    exact p.step i l u
  rw [joined e u,joined e (by omega)]
  exact q.step i u r

end Trail
end CubicHP.Ratio.Double
