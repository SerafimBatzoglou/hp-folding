module

public import FccHP.RouteChart

/-! Inclusive simple paths in routing coordinates. -/
@[expose] public section
namespace FccHP.Route
variable {a b c : Site} {m n : ℤ} {A B C : Site → Prop}

structure Valid (p : ℤ → Site) (a b : Site) (n : ℤ) (A : Site → Prop) : Prop where
  nonneg : 0 ≤ n
  start : p 0 = a
  finish : p n = b
  inside : ∀ i, 0 ≤ i → i ≤ n → A (p i)
  step : ∀ i, 0 ≤ i → i < n → Near (p i) (p (i+1))
  inj : ∀ i j, 0 ≤ i → i < j → j ≤ n → p i ≠ p j

def Connect (a b : Site) (n : ℤ) (A : Site → Prop) := ∃ p, Valid p a b n A

namespace Connect

theorem mono (p : Connect a b n A) (le : ∀ u, A u → B u) : Connect a b n B := by
  obtain ⟨f,h⟩ := p
  exact ⟨f,{h with inside := fun i j k => le _ (h.inside i j k)}⟩

theorem flip (p : Connect a b n A) : Connect b a n A := by
  obtain ⟨f,h⟩ := p
  refine ⟨fun i => f (n-i),h.nonneg,by simpa using h.finish,by simpa using h.start,
    fun i hi hi' => h.inside _ (by omega) (by omega),?_,?_⟩
  · intro i hi hi'
    have step := h.step (n-(i+1)) (by omega) (by omega)
    rw [show n-(i+1)+1=n-i by omega] at step
    exact adj_symm step
  · intro i j hi ij hj
    exact (h.inj (n-j) (n-i) (by omega) (by omega) (by omega)).symm

theorem join (p : Connect a b m A) (q : Connect b c n B)
    (touch : ∀ x, A x → B x → x = b) : Connect a c (m+n) (fun x => A x ∨ B x) := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,k⟩ := q
  have m0 := h.nonneg
  have n0 := k.nonneg
  let t := fun i => if i ≤ m then f i else g (i-m)
  have left (i : ℤ) (le : i ≤ m) : t i = f i := ite_eq_left le
  have right (i : ℤ) (le : m ≤ i) : t i = g (i-m) := by
    rcases le.eq_or_lt with eq|lt
    · subst i; rw [left _ le_rfl,sub_self,h.finish,k.start]
    exact ite_eq_right (by omega)
  refine ⟨t,by omega,by rw [left _ m0,h.start],
    by rw [right _ (by omega),show m+n-m=n by omega,k.finish],?_,?_,?_⟩
  · intro i lo hi
    by_cases e : i ≤ m
    · rw [left i e]; exact .inl (h.inside _ lo e)
    rw [right i (by omega)]
    exact .inr (k.inside _ (by omega) (by omega))
  · intro i lo hi
    by_cases e : i < m
    · rw [left _ e.le,left _ (by omega)]
      exact h.step i lo e
    rw [right _ (by omega),right _ (by omega),show i+1-m=i-m+1 by omega]
    exact k.step _ (by omega) (by omega)
  · intro i j lo ij hi
    by_cases e : j ≤ m
    · rw [left _ (by omega),left _ e]
      exact h.inj _ _ lo ij e
    rw [right j (by omega)]
    by_cases d : i < m
    · rw [left i d.le]
      intro eq
      have u := h.inside _ lo d.le
      rw [eq] at u
      exact h.inj i m lo d le_rfl (eq.trans
        ((touch _ u (k.inside _ (by omega) (by omega))).trans h.finish.symm))
    rw [right i (by omega)]
    exact k.inj _ _ (by omega) (by omega) (by omega)

end Connect
end FccHP.Route
