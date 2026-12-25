module

public import FccHP.Anchor

/-! Follow a front one row at a time. The local color determines a step,
and the reverse rule recovers its starting point. -/
@[expose] public section
namespace FccHP

structure Lane (d p : Site) : Prop where
  normal : d ∈ dirs
  up : p ∈ dirs
  shifted : p-d ∈ dirs

variable {d p x y z t : Site}

theorem Lane.reverse (h : Lane d p) : Lane d (d-p) :=
  ⟨h.normal, by simpa using dir_neg h.shifted, by simpa using dir_neg h.up⟩

theorem Lane.common (h : Lane d p) (x : Site) : x+p ∈ common x (x+d) :=
  mem_common.mpr ⟨adj_add h.up _, by rw [Adj,show x+p-(x+d) = p-d by abel]; exact h.shifted⟩

namespace Fold
variable {w : Word} {f : Fold w} {B : Finset Site} {n : ℕ}

def BendAt (f : Fold w) (d x : Site) :=
  x ∈ f.black ∧ x+d ∈ f.opps x ∧ (f.opps x = {x+d} ∨ f.opps (x+d) = {x})

instance (f : Fold w) (d x : Site) : Decidable (f.BendAt d x) := by
  unfold BendAt
  infer_instance

theorem BendAt.white (h : f.BendAt d x) : x+d ∉ f.black :=
  fun e => (f.mem_opps.mp h.2.1).2 (iff_of_true h.1 e)

theorem BendAt.fixed (h : f.BendAt d x) (a : f.Uniform B z p)
    (r : f.Reach B z x) (m : x+d ∈ B) : p = d := by
  rcases h.2.2 with l|l
  · have e := (a.pair _ r).1 h.1
    rwa [l,Finset.mem_singleton,add_right_inj] at e
  · have e := (a.pair _ (r.step m h.2.1)).2 h.white
    rw [l,Finset.mem_singleton] at e
    exact add_left_cancel (a := x) (by rw [← sub_eq_iff_eq_add.mp e])

theorem BendAt.same (h : f.BendAt d x)
    (a : y ∈ common x (x+d)) (b : t ∈ common x (x+d)) : f.Same y t := by
  have l (u : Site) (e : u ∈ common x (x+d)) (s : f.opps x = {x+d}) : u ∈ f.black := by
    by_contra n
    have o := f.mem_opps.mpr (show Adj x u ∧ f.Opp x u from
      ⟨(mem_common.mp e).1,fun k => n (k.mp h.1)⟩)
    rw [s,Finset.mem_singleton] at o
    exact (Adj.ne (mem_common.mp e).2) o.symm
  have k (u : Site) (e : u ∈ common x (x+d)) (s : f.opps (x+d) = {x}) : u ∉ f.black := by
    intro n
    have o := f.mem_opps.mpr (show Adj (x+d) u ∧ f.Opp (x+d) u from
      ⟨(mem_common.mp e).2,fun j => h.white (j.mpr n)⟩)
    rw [s,Finset.mem_singleton] at o
    exact (Adj.ne (mem_common.mp e).1) o.symm
  rcases h.2.2 with s|s
  · exact iff_of_true (l _ a s) (l _ b s)
  · exact iff_of_false (k _ a s) (k _ b s)

def hop (f : Fold w) (d p x : Site) := if x+p ∈ f.black then x+p else x+p-d

theorem hop_back (bx : x ∈ f.black) (wx : x+d ∉ f.black) (p : Site) :
    f.hop d (d-p) (f.hop d p x) = x := by
  unfold hop
  by_cases e : x+p ∈ f.black
  · simp only [e,ite_true,show x+p+(d-p) = x+d by abel,wx,ite_false,add_sub_cancel_right]
  · simp only [e,ite_false,show x+p-d+(d-p) = x by abel,bx,ite_true]

theorem hop_box (f : Fold w) (h : Lane d p) (x : Site) : f.hop d p x ∈ box 1 x := by
  unfold hop
  split
  · exact adj_box (adj_add h.up x)
  · rw [add_sub_assoc]
    exact adj_box (adj_add h.shifted x)

theorem hop_flip (h : Lane d p) (bx : x ∈ f.black) (wx : x+d ∉ f.black)
    (a : f.BendAt d (f.hop d p x)) : f.Opp (x+p) (f.hop d p x+p) := by
  have b := a.same (h.common _) (h.reverse.common _)
  intro e
  have s := e.trans b
  unfold hop at s
  by_cases c : x+p ∈ f.black
  · rw [ite_eq_left c,show x+p+(d-p) = x+d by abel] at s
    exact wx (s.mp c)
  · rw [ite_eq_right c,show x+p-d+(d-p) = x by abel] at s
    exact c (s.mpr bx)

theorem Uniform.hop_step (a : f.Uniform B z d) (h : Lane d p)
    (r : f.Reach B z x) (bx : x ∈ f.black) (m : box 1 x ⊆ B) :
    f.hop d p x ∈ f.black ∧ f.Reach B z (f.hop d p x) := by
  have u := m (adj_box (adj_add h.up x))
  have v := m (f.hop_box h x)
  by_cases c : x+p ∈ f.black
  · have o := (a.pair _ r).1 bx
    have w' : x+d ∉ f.black := fun e => (f.mem_opps.mp o).2 (iff_of_true bx e)
    have l := r.step (m (adj_box (adj_add h.normal x))) o
    simp only [hop,c,ite_true]
    exact ⟨trivial,l.step u (f.mem_opps.mpr ⟨(mem_common.mp (h.common x)).2,fun j => w' (j.mpr c)⟩)⟩
  · have t := r.step u (f.mem_opps.mpr ⟨adj_add h.up _,fun j => c (j.mp bx)⟩)
    have l := (a.pair _ t).2 c
    simp only [hop,c,ite_false] at v ⊢
    refine ⟨?_,t.step v l⟩
    by_contra i
    exact (f.mem_opps.mp l).2 (iff_of_false c i)

def trace (f : Fold w) (d p x : Site) : ℕ → Site
  | 0 => x
  | i+1 => f.hop d p (f.trace d p x i)

theorem trace_box (f : Fold w) (h : Lane d p) (x : Site) (n : ℕ) :
    f.trace d p x n ∈ box n x := by
  induction n with
  | zero => exact box_refl _ _
  | succ i ih => exact box_add ih (f.hop_box h _)

theorem Uniform.follow (a : f.Uniform B z d) (h : Lane d p) (r : f.Reach B z x)
    (bx : x ∈ f.black) (m : box n x ⊆ B) :
    f.trace d p x n ∈ f.black ∧ f.Reach B z (f.trace d p x n) := by
  induction n with
  | zero => exact ⟨bx,r⟩
  | succ i ih =>
    obtain ⟨k,l⟩ := ih (fun _ e => m (box_mono e (by omega)))
    exact a.hop_step h l k (fun _ e => m (box_add (f.trace_box h x i) e))

end Fold
end FccHP
