module

public import FccHP.TipRows

/-! Two nearby interior levels would require four rows of H endpoints.
The change of slope on the upper face alone adds a fifth row. -/
@[expose] public section
namespace FccHP.Fold

structure Short (N k : ℕ) (L U : ℤ) : Prop where
  length : 2 ≤ k
  bound : 20*(U+1-L) ≤ (k : ℤ)
  room : -(N : ℤ) < L ∧ U < N
  wide : 21*k < N

variable {w : Word} {f : Fold w} {N k : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {L U : ℤ} {S : Finset (ℤ × ℤ)} {z t i b : ℤ}

theorem Panel.peak_exists (a : f.Panel N) (ord : z ≤ t)
    (left : a.height z = a.height (z-1)) (right : a.height (t+1) = a.height t-1) :
    ∃ r : ℤ, z ≤ r ∧ r ≤ t ∧ a.Peak r := by
  by_contra! no
  have go (n : ℕ) (m : z+n ≤ t+1) : a.height (z+n) = a.height (z+n-1) := by
    induction n with
    | zero => simpa using left
    | succ n ih =>
      have e := ih (by omega)
      have l := (a.slope (z+n)).resolve_right (fun g => no (z+n) (by omega) (by omega) ⟨e,g⟩)
      rw [Nat.cast_succ,← add_assoc,add_sub_cancel_right]
      exact l
  have h := go (t+1-z).toNat (by omega)
  rw [show z+((t+1-z).toNat : ℤ) = t+1 by omega,add_sub_cancel_right] at h
  omega

namespace Slab
variable (a : f.Slab x d v p q N l u)

include a in
theorem few (good : f.RegularBox x N k) (test : Short N k L U)
    (rows : ∀ r ∈ S, L < r.1 ∧ r.1 < U ∧ MiddleRow l u r) : S.card ≤ 2 := by
  obtain ⟨H,m,h⟩ := a.h_rows good test.wide test.room rows
  have cap := tip_capacity (S := H) a.top a.bottom test.bound test.length test.room test.wide
    (fun i j => (h i j).2.1) (fun i j => (h i j).2.2)
  rw [m,Nat.mul_right_comm] at cap
  have := Nat.lt_of_mul_lt_mul_right cap
  omega

theorem no_peak (good : f.RegularBox x N k) (test : Short N k L U)
    (rows : ∀ r ∈ S, L < r.1 ∧ r.1 < U ∧ MiddleRow l u r) (two : S.card = 2)
    (loc : L ≤ z ∧ z ≤ U) : ¬ a.top.Peak z := by
  intro pk
  obtain ⟨H,m,h⟩ := a.h_rows good test.wide test.room rows
  obtain ⟨P,r,g⟩ := a.peak_row good test.wide test.room loc pk
  have disj : Disjoint H P :=
    Finset.disjoint_left.mpr (fun i j t => (g i t).1 (h i j).1)
  have all (i : Idx w) (e : i ∈ H ∪ P) : LongTip k i ∧ a.Start L U k i := by
    rcases Finset.mem_union.mp e with l'|l'
    · exact (h i l').2
    · exact (g i l').2
  have cap := tip_capacity (S := H ∪ P) a.top a.bottom test.bound test.length test.room test.wide
    (fun i j => (all i j).1) (fun i j => (all i j).2)
  rw [Finset.card_union_of_disjoint disj,m,two,r] at cap
  omega

include a in
theorem empty_elsewhere (good : f.RegularBox x N k) (test : Short N k L U)
    (rows : ∀ r ∈ S, L < r.1 ∧ r.1 < U ∧ MiddleRow l u r) (two : S.card = 2)
    (m : L < z ∧ z < U) (free : ∀ r ∈ S, r.1 ≠ z) : u z = l z+1 := by
  have h := test.room
  have width := a.gap (z := z) (by unfold Small; omega)
  by_contra n
  let extra := (z,l z+1)
  have out : extra ∉ S := fun g => free extra g rfl
  have bound := a.few (S := insert extra S) good test (by
    intro r k
    rcases Finset.mem_insert.mp k with rfl|k
    · exact ⟨m.1,m.2,by unfold MiddleRow extra; dsimp; omega⟩
    · exact rows r k)
  rw [Finset.card_insert_of_notMem out,two] at bound
  omega

include a in
theorem isolate_ordered (good : f.RegularBox x N k) (test : Short N k (z-2) (t+2))
    (ord : z ≤ t) (r : MiddleRow l u (z,i)) (s : MiddleRow l u (t,b)) :
    (z,i) = (t,b) := by
  by_contra ne
  let A : Finset (ℤ × ℤ) := {(z,i),(t,b)}
  have two : A.card = 2 := by simp [A,ne]
  have rows (v : ℤ × ℤ) (h : v ∈ A) :
      z-2 < v.1 ∧ v.1 < t+2 ∧ MiddleRow l u v := by
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨by dsimp; omega,by dsimp; omega,r⟩
    · exact ⟨by dsimp; omega,by dsimp; omega,s⟩
  have prev := a.empty_elsewhere (z := z-1) good test rows two (by omega) (by
    intro y h
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> dsimp <;> omega)
  have next := a.empty_elsewhere (z := t+1) good test rows two (by omega) (by
    intro y h
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> dsimp <;> omega)
  simp only [MiddleRow] at r s
  have left : u z = u (z-1) := by
    have v1 := a.high (z-1)
    have v2 := a.low (z-1)
    rw [sub_add_cancel] at v1 v2
    omega
  have right : u (t+1) = u t-1 := by
    have v1 := a.high t
    have v2 := a.low t
    omega
  obtain ⟨y,h,g,pk⟩ := a.top.peak_exists ord left right
  exact a.no_peak good test rows two (by omega) pk

include a in
/-- Within a short strip a middle determines both its row and its
normal height. This excludes two units at the same row as well. -/
theorem isolate (good : f.RegularBox x N k) (wide : 21*k < N) (length : 200 ≤ k)
    (mz : -(N : ℤ)+2 < z ∧ z < (N : ℤ)-2) (mt : -(N : ℤ)+2 < t ∧ t < (N : ℤ)-2)
    (close : 200*(z-t) ≤ (k : ℤ) ∧ 200*(t-z) ≤ (k : ℤ))
    (r : MiddleRow l u (z,i)) (s : MiddleRow l u (t,b)) : z = t ∧ i = b := by
  apply Prod.mk.inj
  rcases le_total z t with l'|l'
  · exact a.isolate_ordered good ⟨by omega,by omega,by omega,wide⟩ l' r s
  · exact (a.isolate_ordered good ⟨by omega,by omega,by omega,wide⟩ l' s r).symm

end Slab
end FccHP.Fold
