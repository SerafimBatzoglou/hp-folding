module

public import CubicHP.RowProof

/-! Timestamps of unedited centers in increasing reading order.
Reverse time uses the even padded period as its origin. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
noncomputable section
open Circle Run

def center (w : Word) (i : Bool) (q : ℕ) := Retain.stamp w (index w i q)
def orient (w : Word) (j : Bool) (a : ℕ) := if j then period w - a else a
def source (w : Word) (j : Bool) (q : ℕ) := if j then minority w - 1 - q else q
def start (w : Word) (i j : Bool) (q : ℕ) :=
  orient w j (center w i (source w j q))

variable {w : Word} {a b q : ℕ} {i j : Bool}

theorem original (l : q < minority w) (i : Bool) :
    center w i q < w.length ∧ center w i q % 2 = i.toNat ∧
    w[center w i q]? = some Letter.H := by
  obtain ⟨p,s,_⟩ := site_index l i
  exact ⟨(Retain.spec p).1,s,Retain.isH p⟩

theorem center_lt (l : a < b) (h : b < minority w) (i : Bool) :
    center w i a < center w i b := by
  obtain ⟨_,_,e⟩ := site_index (l.trans h) i
  obtain ⟨p,_,f⟩ := site_index h i
  apply Retain.strict _ p
  by_contra! k
  have : ord w i (index w i b) ≤ ord w i (index w i a) := tally.mono _ k
  omega

theorem source_lt (l : q < minority w) (j : Bool) : source w j q < minority w := by
  unfold source; split <;> omega

theorem start_lt (l : a < b) (h : b < minority w) (i j : Bool) :
    start w i j a < start w i j b := by
  cases j
  · exact center_lt l h _
  have p := (original (source_lt (l.trans h) true) i).1
  have t := center_lt (a := source w true b) (b := source w true a)
    (by simp [source]; omega) (source_lt (l.trans h) true) i
  change period w - center w i (source w true a) < period w - center w i (source w true b)
  have := period_long w
  omega

theorem start_color (l : q < minority w) (i j : Bool) :
    start w i j q % 2 = i.toNat := by
  obtain ⟨p,c,_⟩ := original (source_lt l j) i
  have := period_long w
  have := period_even w
  unfold start orient
  split <;> omega

theorem spacing (l : q < minority w-1) (i j : Bool) :
    start w i j q + 2 ≤ start w i j (q+1) := by
  have a := start_color (by omega : q < minority w) i j
  have b := start_color (by omega : q+1 < minority w) i j
  have := start_lt (show q < q+1 by omega) (by omega : q+1 < minority w) i j
  omega

theorem crossing_short (x y : Bool) (n : ℕ) (b : 0 < n) :
    Short (cross x.toNat (Run.encode (Run.level n) y).val) ↔ n = 1 ∧ x ∧ y := by
  have aux : ∀ (a b : Bool) (m : Fin 3),
      Short (cross a.toNat (Run.encode m b).val) ↔ m.val = 0 ∧ a ∧ b := by
    unfold Short; decide
  rw [aux]
  simp only [Run.level]
  exact and_congr_left fun _ => by omega

theorem atom_short (e : Edge w i a b) :
    Short (atom w a b) ↔ Retain.stamp w b = Retain.stamp w a + 2 := by
  rw [atom]
  split
  · split
    next h => exact iff_of_true (Or.inl rfl) h
    next h => exact iff_of_false (by unfold Short; decide) h
  next n =>
    have p := e.lt
    have t := e.bound
    rw [crossing_short _ _ _ (by omega)]
    simp only [direct,decide_eq_true_eq]
    have f := Retain.strict (show a < a+1 by omega) (show a+1 < 2*minority w from
      lt_trans (show a+1 < b by omega) t)
    have g := Retain.strict (by omega : a+1 < b) t
    by_cases h : b = a+2
    · subst b
      rw [show a+2-1 = a+1 by omega,show a+1+1 = a+2 by omega]
      omega
    have z := Retain.strict (show a+1 < a+1+1 by omega)
      (lt_trans (show a+1+1 < b by omega) t)
    have r := Retain.strict (by omega : a+1+1 < b) t
    omega

theorem flip_short (x : ℕ) (b : x ≤ 18) : Short (flip x) ↔ Short x := by
  have c : ∀ y : Fin 19, Short (flip y.val) ↔ Short y.val := by unfold Short; decide
  exact c ⟨x,by omega⟩

theorem short_gap (l : q < minority w-1) (i j : Bool) :
    Opt.short (Opt.entry (row w i j) q) ↔ start w i j (q+1) = start w i j q + 2 := by
  rw [Opt.short_iff,Opt.row_entry,ite_eq_left l]
  cases j
  · exact atom_short (row_edge l i)
  let r := minority w-1-1-q
  have y : r < minority w-1 := by unfold r; omega
  have x : Short (label w i r) ↔ center w i (r+1) = center w i r + 2 :=
    atom_short (row_edge y i)
  change Short (flip (label w i r)) ↔ _
  rw [flip_short (label w i r) (Opt.atom_small _ _ _),x]
  have f : source w true q = r+1 := by simp [source,r]; omega
  have g : source w true (q+1) = r := by simp [source,r]; omega
  rw [start,start,f,g]
  have := (original (show r+1 < minority w by omega) i).1
  have := (original (show r < minority w by omega) i).1
  have := period_long w
  simp only [orient,ite_true]
  omega

end
end CubicHP.Ratio.Frontier.Interval.Edit
