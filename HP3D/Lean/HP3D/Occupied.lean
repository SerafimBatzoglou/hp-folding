module

public import HP3D.SlideBuild

/-! Keep the identity of the spare supplied by the ambient matching,
even when a loan crosses a row end. Any use of an internal slot
requires its reservation bit in the uncut word. -/
@[expose] public section
namespace HP3D
open Grid FccHP Finset

def Profile.reserved : Profile.Test :=
  fun a i => Profile.positive a i || Scan.used (Scan.left a) i

namespace Scan
variable {a : Gaps} {e : Edges} {i : ℕ}

theorem partner_used (h : Matching a e) (t : used e i) : used e (mate e i) := by
  cases i with
  | zero => simp [used,mate,h.zero] at t ⊢; simp [t]
  | succ j =>
    cases u : e (j+1)
    · simp [used,u] at t
      simp [mate,u,used,t]
    simp [mate,u,used]

end Scan

namespace Lower
open Scan

def assigned (e : Edges) (s : ℕ) (i : ℕ) : ℤ :=
  if used e (s+i) then (mate e (s+i) : ℤ) - s else i+1

structure Inherit (a b : Gaps) (s m : ℕ) : Prop where
  get : ∀ i (h : i < b.length), b[i] = gap a (s+i)
  mask : ∀ i < b.length, m.testBit i = Profile.missed a (s+i)

variable {a b : Gaps} {s m n : ℕ}

theorem inherit_segment (e : s+n ≤ a.length) :
    Inherit a (Profile.segment a s n) s (word a (Scan.left a) >>> s) := by
  constructor
  · intro i hi
    rw [Profile.size e] at hi
    simp only [Profile.segment,List.getElem_take,List.getElem_drop,gap,
      List.getElem?_eq_getElem (show s+i < a.length by omega)]
    rfl
  intro i hi
  rw [Profile.size e] at hi
  rw [Nat.testBit_shiftRight,word,bit_eq _ (by omega)]
  rfl

namespace Inherit
variable (h : Inherit a b s m)
include h

theorem positive {i : ℕ} (l : i < (requests b m).length) (g : 0 < (requests b m)[i]) :
    Profile.positive a (s+i) := by
  rw [requests_get] at g
  rw [requests_len] at l
  rw [Profile.positive,decide_eq_true_eq]
  rw [h.get] at g
  split at g
  next t =>
    rw [asking,h.mask _ l,Profile.missed,miss] at t
    simp only [Bool.and_eq_true,decide_eq_true_eq] at t; omega
  omega

theorem spare_info {i : ℕ} (l : i < (requests b m).length) (g : 2 ≤ (requests b m)[i]) :
    let e := Scan.left a
    (used e (s+i) ∧ (mate e (s+i)+1 = s+i ∨ mate e (s+i) = s+i+1) ∧
      gap a (mate e (s+i)) = 0 ∧ mate e (mate e (s+i)) = s+i) ∨
    (used e (s+i) = false ∧ i+1 = b.length) := by
  rw [requests_get,h.get] at g
  rw [requests_len] at l
  have u : 2 ≤ gap a (s+i) := by split at g <;> omega
  cases p : used (Scan.left a) (s+i)
  · right
    simp [asking,h.mask i l,Profile.missed,miss,u,p] at g
    exact ⟨p,by split at g <;> omega⟩
  obtain ⟨v,w,t⟩ := (left_ok a).partner p
  exact .inl ⟨p,v,by omega,w⟩

theorem inside {i j : ℕ} (l : i < (requests b m).length) (g : 2 ≤ (requests b m)[i])
    (r : j < (requests b m).length) (f : assigned (Scan.left a) s i = j) :
    gap a (s+j) = 0 ∧ used (Scan.left a) (s+j) := by
  rw [requests_len] at r
  unfold assigned at f
  rcases h.spare_info l g with ⟨v,_,t,_⟩|⟨v,t⟩
  · rw [ite_eq_left v] at f
    rw [show s+j = mate (Scan.left a) (s+i) by omega]
    exact ⟨t,partner_used (left_ok a) v⟩
  simp [v] at f; omega

theorem alloc : Allocation (requests b m) (assigned (Scan.left a) s) := by
  constructor
  · intro i l g
    have z := h.spare_info l g
    unfold assigned
    rcases z with ⟨v,t,_⟩|⟨v,t⟩ <;> simp [v]; omega
  · intro i l g j r f
    by_contra! t
    have u := h.positive r (Nat.pos_of_ne_zero t)
    simp [Profile.positive,(h.inside l g r f).1] at u
  intro i l g j r t eq
  have hi := h.spare_info l g
  have hj := h.spare_info r t
  have := requests_len (a:=b) (m:=m)
  unfold assigned at eq
  rcases hi with ⟨v,y,z,w⟩|⟨v,y⟩ <;> rcases hj with ⟨u,d,e,f⟩|⟨u,d⟩ <;>
    simp only [v,u,ite_true,Bool.false_eq_true,ite_false] at eq
  · have q : mate (Scan.left a) (s+i) = mate (Scan.left a) (s+j) := by omega
    rw [q,f] at w; omega
  all_goals omega

theorem booked (w : Row) {i j : ℕ} {p : Cell} (l : i < b.length) (r : j < b.length)
    (f : p ∈ w.use (requests b m) (assigned (Scan.left a) s) i) (e : p ∈ w.owns j) :
    Profile.reserved a (s+j) := by
  have u : i < (requests b m).length := by simpa
  simp only [Row.use,Set.mem_ofPred_eq,List.getElem?_eq_getElem u,Option.getD_some] at f
  rw [Profile.reserved,Bool.or_eq_true]
  rcases f with ⟨v,t⟩|⟨v,t⟩
  · have := w.distinct t e
    rw [show j = i by omega]
    exact .inl (h.positive u v)
  exact .inr (h.inside u v (by simpa using r) (w.distinct t e)).2

end Inherit
end Lower
end HP3D
