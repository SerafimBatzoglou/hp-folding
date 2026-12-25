module

public import SquareHP.Circuit
public import SquareHP.Sector

/-! Discrete left and right faces of each step along an open backbone.
    A contact is assigned its side locally at the first vertex. -/
@[expose] public section
namespace SquareHP
open Flux
variable {w : Word}

def Internal (i : Idx w) := 0 < i.val ∧ i.val+1 < w.length

namespace Fold
variable (f : Fold w) {i j : Idx w}

def fw (i : Idx w) := f.atTime (i.val+1) - f.pos i
def bw (i : Idx w) := f.atTime (i.val-1) - f.pos i

theorem fw_dir (h : Internal i) : f.fw i ∈ dirs := by
  simpa only [fw,f.at_index,Adj] using f.step_time h.2

theorem bw_dir (h : Internal i) : f.bw i ∈ dirs := by
  have a := f.step_time (show i.val-1+1 < w.length by have := h.1; omega)
  rw [Nat.sub_add_cancel h.1, f.at_index] at a
  exact adj_symm a

theorem distinct (h : Internal i) : f.fw i ≠ f.bw i := by
  have u := f.time_unique h.2 (show i.val-1 < w.length by omega)
  unfold fw bw
  rw [ne_eq,sub_left_inj,u]
  omega

theorem free_iff (h : Internal i) (d : Site) :
    f.FreeEdge i (f.pos i+d) ↔ d ≠ f.fw i ∧ d ≠ f.bw i := by
  constructor
  · intro free
    constructor
    · intro e
      exact free ⟨i.val+1,h.2⟩ (.inl rfl) (by
        rw [e,fw,add_sub_cancel,atTime,dite_eq_left h.2])
    · intro e
      have l : i.val-1 < w.length := by omega
      exact free ⟨i.val-1,l⟩ (.inr (Nat.sub_add_cancel h.1)) (by
        rw [e,bw,add_sub_cancel,atTime,dite_eq_left l])
  · rintro ⟨a,b⟩ r (e|e) t
    · apply a
      rw [fw, e, f.at_index, t, add_sub_cancel_left]
    · apply b
      rw [bw,← e,Nat.add_sub_cancel,f.at_index,t,add_sub_cancel_left]

def onLeft (i j : Idx w) : Prop :=
  f.pos j - f.pos i ∈ sector (f.fw i) (f.bw i)

instance (i j : Idx w) : Decidable (f.onLeft i j) :=
  inferInstanceAs (Decidable (_ ∈ sector (f.fw i) (f.bw i)))

theorem mate_dirs (h : Internal i) (m : j ∈ f.mates i) :
    f.pos j - f.pos i ≠ f.fw i ∧ f.pos j - f.pos i ≠ f.bw i :=
  (f.free_iff h _).mp (by rw [add_sub_cancel]; exact f.mate_free m)

theorem sides {r : Idx w} (h : Internal i) (mj : j ∈ f.mates i)
    (mr : r ∈ f.mates i) (ne : j ≠ r) :
    (f.onLeft i j ↔ ¬ f.onLeft i r) ↔ f.pos j - f.pos i = -(f.pos r - f.pos i) := by
  obtain ⟨a,b⟩ := f.mate_dirs h mj
  obtain ⟨c,d⟩ := f.mate_dirs h mr
  exact different_sides (f.fw_dir h) (f.bw_dir h) (f.mem_mates.mp mj).2.2
    (f.mem_mates.mp mr).2.2 (f.distinct h) a b c d
    (fun e => ne (f.unique (sub_left_inj.mp e)))

def lhs (F : Site → ℤ) (t : ℕ) := F (left (f.atTime t) (f.atTime (t+1)))
def rhs (F : Site → ℤ) (t : ℕ) := F (left (f.atTime (t+1)) (f.atTime t))

theorem balance (F : Site → ℤ) (h : Internal i) :
    ∑ d ∈ sector (f.fw i) (f.bw i), jump F (f.pos i) (f.pos i+d) =
      f.lhs F (i.val-1) - f.lhs F i.val := by
  rw [sector_sum F _ (f.fw_dir h) (f.bw_dir h) (f.distinct h)]
  simp only [fw,bw,lhs,Nat.sub_add_cancel h.1,add_sub_cancel,f.at_index]

def Quiet (F : Site → ℤ) (i : Idx w) : Prop :=
  ∀ z, Adj (f.pos i) z → f.FreeEdge i z → jump F (f.pos i) z = 0

theorem left_quiet {F : Site → ℤ} (h : Internal i) (quiet : f.Quiet F i) :
    f.lhs F (i.val-1) = f.lhs F i.val := by
  rw [← sub_eq_zero,← f.balance F h]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨a,b,c⟩ := sector_subset (f.fw_dir h) (f.bw_dir h) (f.distinct h) hd
  exact quiet _ (adj_add a _) ((f.free_iff h d).mpr ⟨b,c⟩)

theorem left_transfer {F : Site → ℤ} (h : Internal i) (quiet : f.Quiet F i)
    (l : f.onLeft i j) :
    f.lhs F i.val = F (left (f.pos i) (f.pos j)) := by
  have e := sector_value F (f.pos i) (f.fw_dir h) l (fun c hc => by
    obtain ⟨a,b,t⟩ := sector_subset (f.fw_dir h) (f.bw_dir h) (f.distinct h) hc
    exact quiet _ (adj_add a _) ((f.free_iff h c).mpr ⟨b,t⟩))
  simpa only [fw,lhs,f.at_index, add_sub_cancel] using e

theorem right_transfer {F : Site → ℤ} (h : Internal i) (quiet : f.Quiet F i)
    (m : j ∈ f.mates i) (l : ¬ f.onLeft i j) :
    f.rhs F i.val = F (left (f.pos i) (f.pos j)) := by
  obtain ⟨a,b⟩ := f.mate_dirs h m
  have r := (sector_partition (f.fw_dir h) (f.bw_dir h) (f.mem_mates.mp m).2.2
    (f.distinct h) a b).mpr l
  have zero (c) (hc : c ∈ sector (f.bw i) (f.fw i)) : jump F (f.pos i) (f.pos i+c) = 0 := by
    obtain ⟨d,e,t⟩ := sector_subset (f.bw_dir h) (f.fw_dir h) (f.distinct h).symm hc
    exact quiet _ (adj_add d _) ((f.free_iff h c).mpr ⟨t,e⟩)
  have e := sector_value F (f.pos i) (f.bw_dir h) r zero
  have g := sector_sum F (f.pos i) (f.bw_dir h) (f.fw_dir h) (f.distinct h).symm
  rw [Finset.sum_eq_zero zero, eq_comm, sub_eq_zero] at g
  have t := g.trans e
  simpa only [fw,rhs,f.at_index,add_sub_cancel] using t

end Fold
end SquareHP
