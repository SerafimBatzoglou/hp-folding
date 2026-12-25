module

public import HP3D.Reposition

/-! A row need not stay in its own plane. Give each row a region
together with two end lanes. Different rows receive disjoint
regions including the lanes. Adjacent rows connect by a route
on the corresponding pair of lanes. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

structure Part where
  i : ℕ
  j : ℕ
  x : Cell
  y : Cell
  entry : Set Cell
  used : Set Cell
  exit : Set Cell
  paid : Finset Site

def Part.all (r : Part) := (r.entry ∪ r.used) ∪ r.exit

structure Part.Valid (r : Part) (a : Gaps) : Prop where
  le : r.i ≤ r.j
  fits : r.j < a.length
  start : ∀ p ∈ r.entry, p ∈ r.used → p = r.x
  finish : ∀ p ∈ r.entry ∪ r.used, p ∈ r.exit → p = r.y
  placed : Placed (slice a r.i r.j) r.used r.x r.y (7*(r.j-r.i)) r.paid

structure Lineup (a : Gaps) (r : ℕ → Part) (n : ℕ) : Prop where
  zero : (r 0).i = 0
  rest : (r n).j + 1 = a.length
  valid : ∀ k ≤ n, (r k).Valid a
  jump : ∀ k < n, (r (k+1)).i = (r k).j + 1 ∧
    Routes (r k).y (r (k+1)).x ((r k).exit ∪ (r (k+1)).entry)
  apart : ∀ k l, k < l → l ≤ n → ∀ p ∈ (r k).all, p ∉ (r l).all
  bounds : ∀ k ≤ n, ∀ p ∈ (r k).all, (r 0).x 2 ≤ p 2 ∧ p 2 ≤ (r n).y 2

namespace Lineup
variable {a : Gaps} {r : ℕ → Part} {n : ℕ} (h : Lineup a r n)

def front (r : ℕ → Part) (k : ℕ) : Set Cell :=
  {p | (∃ l < k, p ∈ (r l).all) ∨ p ∈ (r k).entry ∪ (r k).used}

theorem front_mem {k : ℕ} {p : Cell} (e : p ∈ front r k) :
    ∃ l ≤ k, p ∈ (r l).all := by
  rcases e with ⟨l,u,v⟩|v
  · exact ⟨l,u.le,v⟩
  exact ⟨k,le_rfl,.inl v⟩

include h

theorem front_free {k : ℕ} (hk : k < n) {p : Cell} (e : p ∈ front r k) :
    p ∉ (r (k+1)).all := by
  obtain ⟨l,b,v⟩ := front_mem e
  exact h.apart l _ (by omega) hk _ v

theorem to_exit {k : ℕ} (hk : k < n) :
    ∀ p ∈ front r k, p ∈ (r k).exit ∪ (r (k+1)).entry → p = (r k).y := by
  intro p e d
  rcases d with d|d
  · rcases e with ⟨l,b,v⟩|v
    · exact (h.apart _ _ b hk.le _ v (.inr d)).elim
    exact (h.valid _ hk.le).finish _ v d
  exact (h.front_free hk e (.inl (.inl d))).elim

theorem from_entry {k : ℕ} (hk : k < n) :
    ∀ p ∈ front r k ∪ ((r k).exit ∪ (r (k+1)).entry), p ∈ (r (k+1)).used →
      p = (r (k+1)).x := by
  rintro p (e|e|e) v
  · exact (h.front_free hk e (.inl (.inr v))).elim
  · exact (h.apart k _ (lt_add_one _) hk p (.inr e) (.inl (.inr v))).elim
  exact (h.valid _ hk).start _ e v

theorem chain (k : ℕ) (hk : k ≤ n) :
    ∃ B, Placed (a.take (r k).j) (front r k) (r 0).x (r k).y (7*(r k).j) B ∧
      ∀ l ≤ k, (r l).paid ⊆ B := by
  induction k with
  | zero =>
    have t := (h.valid 0 hk).placed
    rw [slice,h.zero,List.drop_zero,Nat.sub_zero] at t
    refine ⟨_,t.mono (fun _ v => .inr (.inr v)) le_rfl (Subset.refl _),?_⟩
    intro l e
    rw [Nat.eq_zero_of_le_zero e]
  | succ k ih =>
    obtain ⟨B,t,f⟩ := ih (by omega)
    obtain ⟨jump,wire⟩ := h.jump k hk
    have d := (h.valid k (by omega)).fits
    have l := (h.valid _ hk).le
    have g := (t.append (wire a[(r k).j]) (h.to_exit hk)).append
      (h.valid _ hk).placed (h.from_entry hk)
    rw [← List.take_succ_eq_append_getElem d,slice,← jump,← List.take_add,
      Nat.add_sub_of_le l] at g
    refine ⟨B ∪ (r (k+1)).paid,g.mono ?_ (by omega)
      (union_subset_union subset_union_left (Subset.refl _)),?_⟩
    · rintro p ((u|u|u)|u)
      · obtain ⟨i,b,v⟩ := front_mem u
        exact .inl ⟨i,by omega,v⟩
      · exact .inl ⟨k,lt_add_one _,.inr u⟩
      · exact .inr (.inl u)
      exact .inr (.inr u)
    intro i hi
    rcases hi.eq_or_lt with rfl|e
    · exact subset_union_right
    exact (f i (by omega)).trans subset_union_left

theorem earns :
    ∃ B, (∀ k ≤ n, (r k).paid ⊆ B) ∧
      credit a B ≤ 10*gain 6 a + 176280 := by
  obtain ⟨B,t,f⟩ := h.chain _ le_rfl
  have g := h.rest
  have d := (h.valid n le_rfl).fits
  have e := t.earns 6 a[(r n).j] (by
    intro p v
    obtain ⟨l,b,u⟩ := front_mem v
    exact h.bounds l b p u) (by
      simp [budget,List.length_take]; omega)
  rw [← List.take_succ_eq_append_getElem d,g,List.take_length] at e
  exact ⟨B,f,e⟩

end Lineup
end HP3D.Lower
