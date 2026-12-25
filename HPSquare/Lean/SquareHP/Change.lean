module

public import SquareHP.Support

/-! The left-hand value changes only where a contact on that side begins
    or ends. We keep the signs so the conclusion can be added over curves. -/
@[expose] public section
namespace SquareHP
open Flux

theorem Flux.toll_sum (U : Finset Site) {p q : Site} (ne : p ≠ q) :
    ∑ d ∈ U, toll p q p (p+d) = if q-p ∈ U then 1 else 0 := by
  have eq (d : Site) : toll p q p (p+d) = if d = q-p then 1 else 0 := by
    have h : q = p+d ↔ d = q-p := by
      constructor
      · rintro rfl
        rw [add_sub_cancel_left]
      · rintro rfl
        rw [add_sub_cancel]
    simp [toll,h,Ne.symm ne]
  simp_rw [eq]
  rw [← Finset.sum_filter]
  split
  next h =>
    have u : U.filter (· = q-p) = {q-p} := by ext; simp; grind
    rw [u, Finset.sum_singleton]
  next h =>
    have u : U.filter (· = q-p) = ∅ := by ext; simp; grind
    rw [u, Finset.sum_empty]

theorem Flux.toll_return (a b p q : Site) : toll b a p q = -toll a b p q := by
  simp only [toll,neg_sub]

namespace Fold
variable {w : Word} (f : Fold w) {i j r : Idx w}

theorem mate_ne (contact : j ∈ f.mates i) : f.pos i ≠ f.pos j := by
  have a := (f.mem_mates.mp contact).2.2
  intro e
  rw [Adj,e,sub_self] at a
  exact (by decide : (0 : Site) ∉ dirs) a

theorem transfer_sum (contact : j ∈ f.mates i) (hr : Internal r) :
    f.lhs (f.winding i j) (r.val-1) - f.lhs (f.winding i j) r.val =
    ∑ d ∈ sector (f.fw r) (f.bw r), toll (f.pos j) (f.pos i) (f.pos r) (f.pos r+d) := by
  rw [← f.balance _ hr]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨a,b,c⟩ := sector_subset (f.fw_dir hr) (f.bw_dir hr) (f.distinct hr) hd
  exact f.winding_off contact (adj_add a _) ((f.free_iff hr d).mpr ⟨b,c⟩)

def mark (i j : Idx w) : ℤ := if f.onLeft i j then 1 else 0

theorem change_start (contact : j ∈ f.mates i) (hi : Internal i) :
    f.lhs (f.winding i j) (i.val-1) - f.lhs (f.winding i j) i.val = -f.mark i j := by
  rw [f.transfer_sum contact hi]
  simp only [toll_return (f.pos i) (f.pos j), Finset.sum_neg_distrib]
  rw [toll_sum _ (f.mate_ne contact)]
  rfl

theorem change_stop (contact : j ∈ f.mates i) (hj : Internal j) :
    f.lhs (f.winding i j) (j.val-1) - f.lhs (f.winding i j) j.val = f.mark j i := by
  rw [f.transfer_sum contact hj,toll_sum _ (f.mate_ne contact).symm]
  rfl

theorem other_quiet (contact : j ∈ f.mates i) (ri : r ≠ i) (rj : r ≠ j) :
    f.Quiet (f.winding i j) r :=
  fun _ test free => f.winding_other contact ri rj test free

theorem propagate (contact : j ∈ f.mates i) (ord : i.val < j.val)
    (hi : 0 < i.val) {t : ℕ} (ht : t+1 < w.length) :
    f.lhs (f.winding i j) t = f.lhs (f.winding i j) 0 +
      (if i.val ≤ t then f.mark i j else 0) -
      (if j.val ≤ t then f.mark j i else 0) := by
  induction t with
  | zero => simp [not_le.mpr hi,not_le.mpr (hi.trans ord)]
  | succ t ih =>
    have h := ih (by omega)
    let r : Idx w := ⟨t+1,by omega⟩
    have hr : Internal r := ⟨by simp [r],ht⟩
    have e : r.val = t+1 := rfl
    by_cases a : r = i
    · rw [a] at hr e
      have z := f.change_start contact hr
      rw [e,Nat.add_sub_cancel] at z
      rw [e] at h ⊢
      split_ifs at * <;> omega
    by_cases b : r = j
    · rw [b] at hr e
      have z := f.change_stop contact hr
      rw [e,Nat.add_sub_cancel] at z
      rw [e] at h ⊢
      split_ifs at * <;> omega
    have z := f.left_quiet hr (f.other_quiet contact a b)
    rw [e,Nat.add_sub_cancel] at z
    have ai := mt Fin.ext a
    have bj := mt Fin.ext b
    split_ifs at * <;> omega

end Fold
end SquareHP
