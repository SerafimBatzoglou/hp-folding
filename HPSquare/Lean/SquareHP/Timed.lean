module

public import SquareHP.ConnectorSeams

/-! Tracks on inclusive intervals of the absolute tape clock.
    The join preserves every position on both subintervals. -/
@[expose] public section
namespace SquareHP.Draw

structure Timed (f : ℕ → Site) (a b : ℕ) (x y : Site) (S : Site → Prop) : Prop where
  order : a ≤ b
  first : f a = x
  last : f b = y
  step : ∀ t, a ≤ t → t < b → Adj (f t) (f (t+1))
  unique : ∀ t u, a ≤ t → t < u → u ≤ b → f t ≠ f u
  inside : ∀ t, a ≤ t → t ≤ b → S (f t)

namespace Timed
variable {f g : ℕ → Site} {a b c : ℕ} {x y z : Site} {S T U : Site → Prop}

theorem combine (r : Timed f a b x y S) (s : Timed g b c y z T)
    (meet : ∀ p, S p → T p → p = y)
    (left : ∀ p, S p → U p) (right : ∀ p, T p → U p) :
    ∃ F, Timed F a c x z U ∧ (∀ t, a ≤ t → t ≤ b → F t = f t) ∧
      ∀ t, b ≤ t → t ≤ c → F t = g t := by
  let F (t) := if t ≤ b then f t else g t
  have l (t) (h : t ≤ b) : F t = f t := ite_eq_left h
  have u (t) (h : b ≤ t) : F t = g t := by
    rcases h.eq_or_lt with rfl|w
    · rw [l _ le_rfl,r.last,s.first]
    exact ite_eq_right (by omega)
  refine ⟨F,⟨r.order.trans s.order,(l _ r.order).trans r.first,(u _ s.order).trans s.last,
    ?_,?_,?_⟩,fun _ _ h => l _ h,fun _ h _ => u _ h⟩
  · intro t lo hi
    by_cases h : t < b
    · rw [l _ h.le,l _ h]
      exact r.step _ lo h
    rw [u _ (by omega),u _ (by omega)]
    exact s.step _ (by omega) hi
  · intro t w lo lt hi
    by_cases h : w ≤ b
    · rw [l _ (lt.le.trans h),l _ h]
      exact r.unique _ _ lo lt h
    rw [u w (by omega)]
    by_cases k : b ≤ t
    · rw [u _ k]
      exact s.unique _ _ k lt hi
    rw [l _ (by omega)]
    intro eq
    have d := meet _ (r.inside t lo (by omega)) (eq.symm ▸ s.inside w (by omega) hi)
    exact r.unique t b lo (by omega) le_rfl (d.trans r.last.symm)
  intro t lo hi
  rcases le_total t b with h|h
  · rw [l _ h]; exact left _ (r.inside t lo h)
  rw [u _ h]; exact right _ (s.inside t h hi)

theorem shift (r : Timed f 0 c x y S) (h : a ≤ b) (e : b-a = c) :
    Timed (fun t => f (t-a)) a b x y S := by
  refine ⟨h,by simpa using r.first,by simpa only [e] using r.last,?_,?_,?_⟩
  · intro t l u
    rw [show t+1-a = t-a+1 by omega]
    exact r.step _ (Nat.zero_le _) (by omega)
  · exact fun _ _ _ _ _ => r.unique _ _ (Nat.zero_le _) (by omega) (by omega)
  exact fun _ _ _ => r.inside _ (Nat.zero_le _) (by omega)

theorem mirror (r : Timed f 0 c x y S) (h : a ≤ b) (e : b-a = c) :
    Timed (fun t => f (b-t)) a b y x S := by
  refine ⟨h,by simpa only [e] using r.last,by simpa using r.first,?_,?_,?_⟩
  · intro t l u
    apply adj_symm
    rw [show b-t = b-(t+1)+1 by omega]
    exact r.step _ (Nat.zero_le _) (by omega)
  · exact fun _ _ _ _ _ eq => r.unique _ _ (Nat.zero_le _) (by omega) (by omega) eq.symm
  exact fun _ _ _ => r.inside _ (Nat.zero_le _) (by omega)

end Timed
end SquareHP.Draw
