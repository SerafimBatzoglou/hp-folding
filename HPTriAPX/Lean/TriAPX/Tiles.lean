module
public import TriAPX.Book

/-! Local intervals are protected by two copies of a good word
periodically repeated and shifted by half a period. -/
@[expose] public section
namespace TriAPX.Code
open Finset

variable {M : Pairs} {a b c h n : ℕ}

def Split (M : Pairs) (a b c : ℕ) : Prop :=
  ∀ e ∈ M, a ≤ e.1 ∧ e.1 < b ∧ b ≤ e.2 ∧ e.2 < c

theorem Chain.embed (m : Chain M) (f : ℕ × ℕ → ℕ × ℕ)
    (pres : ∀ x ∈ M, ∀ y ∈ M, x.1 < y.1 → x.2 < y.2 →
        (f x).1 < (f y).1 ∧ (f x).2 < (f y).2) :
    Chain (M.image f) ∧ (M.image f).card = M.card := by
  have strict (x) (hx : x ∈ M) (y) (hy : y ∈ M) (ne : x ≠ y) :=
    (m x hx y hy ne).imp (fun t => pres x hx y hy t.1 t.2)
      (fun t => pres y hy x hx t.1 t.2)
  constructor
  · intro u hu v hv ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact strict x hx y hy (fun e => ne (congrArg f e))
  apply card_image_iff.mpr
  intro x hx y hy eq
  by_contra ne
  have s := strict x hx y hy ne
  rw [eq] at s
  omega

theorem Sync_window {α : Type} {s : ℕ → α} (t : Sync s n) (m : Chain M)
    (u : Split M a b c) (ab : a < b) (bc : b < c) {r : ℕ}
    (size : r + (c-a) ≤ n)
    (eq : ∀ e ∈ M, s (r + (e.1-a)) = s (r + (e.2-a))) : 16*M.card < c-a := by
  let f (e : ℕ × ℕ) := (r + (e.1-a),r + (e.2-a))
  obtain ⟨ord,card⟩ := m.embed f (by
    intro x hx y hy lt gt
    have := u x hx
    simp only [f]
    omega)
  have inside : Split (M.image f) r (r+(b-a)) (r+(c-a)) := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have := u x hx
    simp only [f]
    omega
  have align : Alignment s n (M.image f) := by
    refine ⟨?_,?_,ord⟩
    · intro e he
      have := inside _ he
      omega
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact eq x hx
  have bd := t r (r+(b-a)) (r+(c-a)) (by omega) (by omega) size _ align inside
  omega

theorem window_choice (a k : ℕ) (hk : 0 < k) :
    ∃ d, (d = 0 ∨ d = k) ∧ (a+d) % (2*k) < k := by
  by_cases q : a % (2*k) < k
  · exact ⟨0,.inl rfl,by simpa⟩
  refine ⟨k,.inr rfl,?_⟩
  have := Nat.mod_lt a (show 0 < 2*k by omega)
  rw [← Nat.mod_add_mod a (2*k) k,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem in_window {i d k : ℕ} (ai : a ≤ i) (ic : i < c)
    (q : (a+d) % (2*k) < k) (size : c-a ≤ k) :
    (a+d) % (2*k) + (i-a) = (i+d) % (2*k) := by
  have add : i+d = (a+d)+(i-a) := by omega
  conv => rhs; rw [add,← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)]

theorem short_intervals {k : ℕ} {v : Tile (2*k)} (t : Sync (read v) (2*k))
    (m : Chain M) (u : Split M a b c) (ab : a < b) (bc : b < c) (size : c-a ≤ k)
    (eq : ∀ e ∈ M, ∀ d, d = 0 ∨ d = k →
      read v ((e.1+d) % (2*k)) = read v ((e.2+d) % (2*k))) :
    16*M.card < c-a := by
  obtain ⟨d,hd,q⟩ := window_choice a k (by omega)
  refine Sync_window t m u ab bc (r := (a+d) % (2*k)) (by omega) ?_
  intro e he
  have := u e he
  rw [in_window (i := e.1) (by omega) (by omega) q size,
      in_window (i := e.2) (by omega) (by omega) q size]
  exact eq e he d hd

end TriAPX.Code
