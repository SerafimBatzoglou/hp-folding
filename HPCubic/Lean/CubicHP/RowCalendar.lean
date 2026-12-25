module

public import CubicHP.RowDates

/-! Chronological merge of the two parity rows. Projecting the merge
to a color recovers exactly its edited list in physical time order. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
noncomputable section
open Bands
abbrev Event := Bool × Slot

def tableFor (t u : Index) (i : Bool) := if i then u else t

def time (w : Word) (t u : Index) (p : Event) :=
  date w p.1 (tableFor t u p.1).2.2 p.2

def line (w : Word) (t u : Index) (i : Bool) : Merged :=
  (dated w i (tableFor t u i)).map (Prod.mk i)

def compareTime (w : Word) (t u : Index) (p q : Event) :=
  decide (time w t u p ≤ time w t u q)

def calendar (w : Word) (t u : Index) : Merged :=
  (line w t u false).merge (line w t u true) (compareTime w t u)

theorem line_perm (w : Word) (t u : Index) (i : Bool) :
    (line w t u i).Perm ((lists w i (tableFor t u i)).map (Prod.mk i)) := by
  apply List.Perm.map
  unfold dated Run.order
  split
  · exact List.reverse_perm _
  · exact List.Perm.refl _

theorem calendar_perm (w : Word) (t u : Index) :
    (calendar w t u).Perm (mix w t u) :=
  (List.merge_perm_append _).trans ((line_perm w t u false).append (line_perm w t u true))

variable {w : Word} {t u : Index} {p : Event}

theorem in_line (m : p ∈ line w t u p.1) : p.2 ∈ lists w p.1 (tableFor t u p.1) := by
  obtain ⟨s,e,d⟩ := List.mem_map.mp ((line_perm _ _ _ _).mem_iff.mp m)
  exact (congrArg Prod.snd d : s = p.2) ▸ e

theorem belongs (m : p ∈ calendar w t u) : p.2 ∈ lists w p.1 (tableFor t u p.1) := by
  rcases List.mem_append.mp ((calendar_perm _ _ _).mem_iff.mp m) with a|a
  · obtain ⟨s,r,rfl⟩ := List.mem_map.mp a
    exact r
  · obtain ⟨s,r,rfl⟩ := List.mem_map.mp a
    exact r

theorem on_word (b : 0 < minority w) (m : p ∈ calendar w t u) :
    time w t u p < w.length ∧ time w t u p % 2 = p.1.toNat ∧
    (p.2.dummy = false → w[time w t u p]? = some Letter.H) := by
  have r := good b (belongs m)
  exact ⟨r.bound,r.color,r.hydrophobic⟩

theorem line_strict (w : Word) (t u : Index) (b : 0 < minority w) (i : Bool) :
    (line w t u i).Pairwise (fun p q => time w t u p < time w t u q) :=
  List.pairwise_map.mpr (chronological w i (tableFor t u i) b)

theorem no_ties (w : Word) (t u : Index) (b : 0 < minority w) :
    (calendar w t u).Pairwise (fun p q => time w t u p ≠ time w t u q) := by
  apply (List.merge_perm_append (compareTime w t u)).symm.pairwise _ (fun e => Ne.symm e)
  refine List.pairwise_append.mpr ⟨(line_strict w t u b false).imp fun h => h.ne,
    (line_strict w t u b true).imp fun h => h.ne,?_⟩
  intro p r q s h
  obtain ⟨x,f,rfl⟩ := List.mem_map.mp ((line_perm _ _ _ _).mem_iff.mp r)
  obtain ⟨y,g,rfl⟩ := List.mem_map.mp ((line_perm _ _ _ _).mem_iff.mp s)
  have a : time w t u (false,x) % 2 = 0 := (good b f).color
  have z : time w t u (true,y) % 2 = 1 := (good b g).color
  omega

theorem calendar_strict (w : Word) (t u : Index) (b : 0 < minority w) :
    (calendar w t u).Pairwise (fun p q => time w t u p < time w t u q) := by
  have weak (i : Bool) : (line w t u i).Pairwise (fun p q => compareTime w t u p q = true) :=
    (line_strict w t u b i).imp fun h => decide_eq_true h.le
  have a := List.pairwise_merge (le := compareTime w t u)
    (by simp only [compareTime,decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp only [compareTime,Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _)
    _ _ (weak false) (weak true)
  exact (a.and (no_ties w t u b)).imp fun h =>
    Nat.lt_of_le_of_ne (of_decide_eq_true h.1) h.2

theorem projected (w : Word) (t u : Index) (b : 0 < minority w) (i : Bool) :
    (calendar w t u).filter (fun p => p.1 == i) = line w t u i := by
  have perm := (List.merge_perm_append (xs := line w t u false) (ys := line w t u true)
    (compareTime w t u)).filter (fun p => p.1 == i)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ e d => (Nat.lt_asymm e d).elim)
    ((calendar_strict w t u b).filter _) (line_strict w t u b i) ?_
  cases i <;> simpa [calendar,line,List.filter_map,Function.comp_def] using perm

def clock (w : Word) (t u : Index) := ledger w t u (calendar w t u)
def atTime (w : Word) (t u : Index) (j : ℕ) :=
  time w t u (slot (calendar w t u) j)

theorem clock_size (w : Word) (t u : Index) : (clock w t u).size = (calendar w t u).length := by
  rw [(calendar_perm w t u).length_eq]
  simp [clock,ledger,roll,Slide.Roll.size,mix,origin]

theorem clock_correct (w : Word) (t u : Index) (b : 0 < minority w) :
    (clock w t u).Correct (minority w) (rows (tilings w) false t) (rows (tilings w) true u) :=
  correct b (calendar_perm _ _ _)

theorem clock_at {j : ℕ} (b : 0 < minority w) (v : j < (clock w t u).size) :
    atTime w t u j < w.length ∧ atTime w t u j % 2 = ((clock w t u).color j).toNat ∧
    ((clock w t u).dummy j = 0 → w[atTime w t u j]? = some Letter.H) := by
  rw [clock_size] at v
  have m : slot (calendar w t u) j ∈ calendar w t u := by simp [slot,List.getElem?_eq_getElem v]
  obtain ⟨l,e,d⟩ := on_word b m
  refine ⟨l,e,fun h => d ?_⟩
  change (slot (calendar w t u) j).2.dummy.toNat = 0 at h
  simpa using h

theorem clock_lt {a c : ℕ} (b : 0 < minority w) (l : a < c) (h : c < (clock w t u).size) :
    atTime w t u a < atTime w t u c := by
  rw [clock_size] at h
  simp only [atTime,slot,List.getElem?_eq_getElem h,List.getElem?_eq_getElem (l.trans h),
    Option.getD_some]
  exact (calendar_strict w t u b).rel_getElem_of_lt (l.trans h) h l

end
end CubicHP.Ratio.Frontier.Interval.Edit
