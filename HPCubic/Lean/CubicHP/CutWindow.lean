module

public import CubicHP.TipMachine

/-! Slide a window of length q around p+q merged markers. Each cut
uses the first color inside and the second color outside. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
open Finset

/-- Forward distance modulo n between ranks s and i in [0,n). -/
def dist (n s i : ℕ) := if s ≤ i then i-s else n-s+i

def arc (n q s : ℕ) := (range n).filter fun i => dist n s i < q
def starts (n q i : ℕ) := (range n).filter fun s => dist n s i < q

variable {n q s i j : ℕ}

theorem dist_lt (a : s < n) (b : i < n) : dist n s i < n := by unfold dist; split <;> omega

theorem reflect (a : s < n) : dist n (dist n s i) i = s := by
  unfold dist; split_ifs <;> omega

theorem arc_size (h : q ≤ n) (l : s < n) : (arc n q s).card = q := by
  refine Eq.trans ?_ (card_range q)
  apply card_bij (fun i _ => dist n s i)
  · exact fun _ m => mem_range.mpr (mem_filter.mp m).2
  · intro i a j b eq
    have := mem_range.mp (mem_filter.mp a).1
    have := mem_range.mp (mem_filter.mp b).1
    unfold dist at eq; split_ifs at eq <;> omega
  intro i hi
  have := mem_range.mp hi
  let k := if s+i < n then s+i else s+i-n
  have e : dist n s k = i := by unfold dist k; split_ifs <;> omega
  exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (by unfold k; split <;> omega),e.symm ▸ this⟩,e⟩

theorem starts_size (h : q ≤ n) (l : i < n) : (starts n q i).card = q := by
  refine Eq.trans ?_ (card_range q)
  apply card_bij (fun s _ => dist n s i)
  · exact fun _ m => mem_range.mpr (mem_filter.mp m).2
  · intro a ha b hb e
    have u := reflect (mem_range.mp (mem_filter.mp ha).1) (i := i)
    have v := reflect (mem_range.mp (mem_filter.mp hb).1) (i := i)
    exact u.symm.trans ((congrArg (fun j => dist n j i) e).trans v)
  intro s m
  have u := mem_range.mp m
  have r := u.trans_le h
  exact ⟨dist n s i,mem_filter.mpr
    ⟨mem_range.mpr (dist_lt r l),by rwa [reflect r]⟩,reflect r⟩

/-- The window has the size of the entire second color. -/
def selected (n q s : ℕ) (color : ℕ → Bool) (o : Bool) :=
  (range n).filter fun i => color i = o ∧ (if o then q ≤ dist n s i else dist n s i < q)

def row (n : ℕ) (color : ℕ → Bool) (o : Bool) := (range n).filter fun i => color i = o

theorem balanced (c : ℕ → Bool) (h : (row n c true).card = q) (l : s < n) :
    (selected n q s c false).card = (selected n q s c true).card := by
  have b : q ≤ n := h ▸ (card_filter_le (range n) (fun i => c i = true)).trans (card_range n).le
  let common := (arc n q s).filter fun i => c i = true
  have a : common.card + (selected n q s c false).card = q := by
    refine Eq.trans ?_ (arc_size b l)
    have e : selected n q s c false = (arc n q s).filter (fun i => ¬c i = true) := by
      ext i
      simp [selected,arc,and_comm,and_left_comm]
    rw [e]
    exact card_filter_add_card_filter_not ..
  have d : common.card + (selected n q s c true).card = q := by
    have e : common = (row n c true).filter (fun i => dist n s i < q) := by
      ext i
      simp [common,row,arc,and_assoc,and_comm]
    have f : selected n q s c true = (row n c true).filter (fun i => ¬dist n s i < q) := by
      ext i
      simp [selected,row,and_assoc]
    rw [e,f,card_filter_add_card_filter_not,h]
  omega

end CubicHP.Ratio.Slide
