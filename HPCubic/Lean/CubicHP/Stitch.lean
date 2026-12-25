module

public import CubicHP.Ordinary

/-! Assemble the two tracks of one arm. A prefix count evaluates the
position at a given time, including at a shared endpoint. -/
@[expose] public section
namespace CubicHP.Ratio.Weave
open Arm
noncomputable section

structure Rail where
  mark : ℕ → ℕ
  draw : ℕ → Line

namespace Rail

def gap (r : Rail) (i : ℕ) := r.mark (i+1) - r.mark i
def span (r : Rail) (n : ℕ) := r.mark (n-1)

structure OK (r : Rail) (n : ℕ) (b : Bool) (xs ys : Tags) : Prop where
  size : 2 ≤ n
  even : n%2 = 0
  safe : Clipped n xs
  zero : r.mark 0 = 0
  next : ∀ i, i+1 < n → r.mark i < r.mark (i+1)
  wide : 8 ≤ r.gap (top n)
  parity : r.gap (top n)%2 = 0
  local_ok : ∀ i, i+1 < n → i ≠ top n → Leg n b xs ys i (r.gap i) (r.draw i)

def piece (r : Rail) (n : ℕ) (b : Bool) (i : ℕ) : Line :=
  if i+1 < n then
    if i = top n then turn n b (r.gap i) else r.draw i
  else fun _ => center n b i

def seek (r : Rail) (n t : ℕ) :=
  ((List.range (n-1)).filter fun i => decide (r.mark (i+1) ≤ t)).length

theorem seek_count (r : Rail) (n t : ℕ) :
    r.seek n t = tally (fun i => r.mark (i+1) ≤ t) (n-1) := by
  unfold seek
  generalize n-1 = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,tally.step]
    by_cases e : r.mark (m+1) ≤ t <;> simp [e]

def path (r : Rail) (n : ℕ) (b : Bool) (t : ℕ) : Site :=
  r.piece n b (r.seek n t) (t - r.mark (r.seek n t))

structure Own (r : Rail) (n i t : ℕ) : Prop where
  rank : i < n
  left : r.mark i ≤ t
  right : i+1 < n → t < r.mark (i+1)

variable {r s : Rail} {n t i j : ℕ} {b : Bool} {xs ys : Tags}

namespace OK
variable (h : r.OK n b xs ys)
include h

theorem lt (u : i < j) (v : j < n) : r.mark i < r.mark j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with e|l
    · subst i; exact h.next _ v
    exact (ih l (by omega)).trans (h.next _ v)

theorem le (u : i ≤ j) (v : j < n) : r.mark i ≤ r.mark j := by
  exact u.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun l => (h.lt l v).le)

theorem bound (u : i < n) : r.mark i ≤ r.span n :=
  h.le (by omega) (by omega)

theorem own (t : ℕ) : r.Own n (r.seek n t) t := by
  suffices a : ∀ k < n, r.Own (k+1) (tally (fun i => r.mark (i+1) ≤ t) k) t by
    have := h.size
    rw [seek_count]
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using a (n-1) (by omega)
  intro k
  induction k with
  | zero =>
    intro _
    rw [tally.zero]
    exact ⟨by omega,by rw [h.zero]; omega,by omega⟩
  | succ k ih =>
    intro q
    obtain ⟨e,m,g⟩ := ih (by omega)
    rw [tally.step]
    by_cases z : r.mark (k+1) ≤ t
    · rw [ite_eq_left z]
      have p : tally (fun i => r.mark (i+1) ≤ t) k = k := by
        by_contra ne
        have := g (by omega)
        have := h.le (i := tally (fun i => r.mark (i+1) ≤ t) k+1) (j := k+1)
          (by omega) q
        omega
      rw [p]
      exact ⟨by omega,z,by omega⟩
    rw [ite_eq_right z,Nat.add_zero]
    refine ⟨by omega,m,fun _ => ?_⟩
    by_cases p : tally (fun i => r.mark (i+1) ≤ t) k = k
    · rw [p]; exact Nat.lt_of_not_le z
    exact g (by omega)

theorem unique (u : r.Own n i t) (v : r.Own n j t) : i = j := by
  have aux {i j : ℕ} (a : r.Own n i t) (d : r.Own n j t) (e : i < j) : False :=
    (a.right (lt_of_le_of_lt e d.rank)).not_ge ((h.le e d.rank).trans d.left)
  exact le_antisymm (le_of_not_gt (aux v u)) (le_of_not_gt (aux u v))

theorem at_rank (u : r.Own n i t) : r.path n b t = r.piece n b i (t-r.mark i) := by
  unfold path
  rw [h.unique (h.own t) u]

theorem first (u : i < n) : r.piece n b i 0 = center n b i := by
  unfold piece
  split
  · rename_i m
    split
    · rename_i e
      subst i
      exact turn_first _ _ _
    exact (h.local_ok i m (by assumption)).first
  rfl

theorem last (u : i+1 < n) : r.piece n b i (r.gap i) = center n b (i+1) := by
  rw [piece,ite_eq_left u]
  split
  · rename_i e
    subst i
    exact turn_last b h.size h.even h.wide h.parity
  exact (h.local_ok i u (by assumption)).last

theorem at_mark (u : i < n) : r.path n b (r.mark i) = center n b i := by
  rw [h.at_rank (i := i) ⟨u,le_rfl,h.next i⟩,Nat.sub_self,h.first u]

theorem marked (u : i+1 < n) : r.mark i + r.gap i = r.mark (i+1) := by
  have := h.next i u
  unfold gap
  omega

theorem at_piece (u : i+1 < n) (v : j ≤ r.gap i) :
    r.path n b (r.mark i+j) = r.piece n b i j := by
  have := h.marked u
  rcases v.eq_or_lt with e|l
  · rw [e,this,h.at_mark u,h.last u]
  rw [h.at_rank (i := i) ⟨by omega,by omega,fun _ => by omega⟩, Nat.add_sub_cancel_left]

theorem run_piece (u : i+1 < n) : Run (r.piece n b i) (r.gap i) := by
  rw [piece,ite_eq_left u]
  split
  · rename_i e
    subst i
    exact turn_run n b h.wide h.parity
  exact (h.local_ok i u (by assumption)).toRun

theorem zone (u : r.Own n i t) :
    Slot n b xs ys i (r.path n b t) ∨ i = top n ∧ Bend n b (r.path n b t) := by
  rw [h.at_rank u]
  by_cases z : t = r.mark i
  · rw [z,Nat.sub_self,h.first u.rank]
    exact .inl (Slot.center_mem _ _ _ _ _)
  unfold piece
  split
  · rename_i v
    have := u.left
    have := u.right v
    have l : t-r.mark i < r.gap i := by unfold gap; omega
    split
    · rename_i e
      subst i
      exact .inr ⟨rfl,turn_mem _ _ h.wide h.parity (by omega) l⟩
    exact .inl ((h.local_ok i v (by assumption)).inside _ l)
  exact .inl (Slot.center_mem _ _ _ _ _)

theorem avoids (t : ℕ) : ¬ Lower (r.path n b t) := by
  rcases h.zone (h.own t) with x|⟨_,x,_⟩
  · exact x.not_lower (h.own t).rank h.even
  unfold Upper at x
  unfold Lower
  omega

theorem rank_eq (u : r.Own n i t) {v : ℕ} (d : r.Own n j v)
    (e : r.path n b t = r.path n b v) : i = j := by
  have a := h.zone u
  rw [e] at a
  rcases a with a|⟨a,f⟩ <;> rcases h.zone d with c|⟨c,g⟩
  · exact Slot.same h.safe a c u.rank d.rank
  · exact False.elim (a.not_upper u.rank h.even g.1)
  · exact False.elim (c.not_upper d.rank h.even f.1)
  exact a.trans c.symm

omit h in
theorem interior (u : r.Own n i t) (d : t < r.span n) :
    i+1 < n ∧ t-r.mark i < r.gap i := by
  have := u.rank
  have := u.left
  have q : i+1 < n := by
    by_contra ne
    rw [span,show n-1 = i by omega] at d
    omega
  have := u.right q
  unfold gap
  exact ⟨q,by omega⟩

theorem run : Run (r.path n b) (r.span n) := by
  constructor
  · intro i hi j hj e
    have a := h.own i
    have c := h.own j
    rw [← h.rank_eq a c e] at c
    rw [h.at_rank a,h.at_rank c] at e
    have := a.left
    have := c.left
    by_cases z : r.seek n i + 1 < n
    · have := a.right z
      have := c.right z
      have := (h.run_piece z).simple _ (show i-r.mark (r.seek n i) ≤ _ by unfold gap; omega)
        _ (show j-r.mark (r.seek n i) ≤ _ by unfold gap; omega) e
      omega
    have := a.rank
    rw [span,show n-1 = r.seek n i by omega] at hi hj
    omega
  intro t ht
  have a := h.own t
  obtain ⟨q,l⟩ := interior a ht
  have := a.left
  have g := h.at_piece q (show t-r.mark (r.seek n t)+1 ≤ _ from l)
  rw [show r.mark (r.seek n t)+(t-r.mark (r.seek n t)+1) = t+1 by omega] at g
  rw [g,h.at_rank a]
  exact (h.run_piece q).step _ l

end OK

theorem OK.disjoint (h : r.OK n false xs ys) (k : s.OK n true ys xs) (i j : ℕ) :
    r.path n false i ≠ s.path n true j := by
  intro e
  have a := h.zone (h.own i)
  rw [e] at a
  rcases a with a|⟨_,f⟩ <;> rcases k.zone (k.own j) with c|⟨_,g⟩
  · exact Slot.across h.safe k.safe a c (h.own i).rank (k.own j).rank
  · exact a.not_upper (h.own i).rank h.even g.1
  · exact c.not_upper (k.own j).rank k.even f.1
  exact Bool.false_ne_true (f.2.mp (g.2.mpr rfl))

end Rail
end
end CubicHP.Ratio.Weave
