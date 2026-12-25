module

public import HP3D.Deck

/-! Sufficient row eligibility for BORROW. A full-word matching may
discard every loan at a row end or seam. The two end steps instead
use exterior slots. -/
@[expose] public section
namespace HP3D.Lower

variable {a : Gaps}

/-- Interior long gaps have distinct HH partners in this row.
An interior partner may lie at either end. -/
structure Interior (a : Gaps) (b : ℕ → ℕ) : Prop where
  valid : ∀ i (hi : i < a.length), 0 < i → i+1 < a.length → 2 ≤ a[i] →
    (b i + 1 = i ∨ b i = i + 1) ∧ a[b i]? = some 0
  unique : ∀ i (hi : i < a.length), 0 < i → i+1 < a.length → 2 ≤ a[i] →
    ∀ j (hj : j < a.length), 0 < j → j+1 < a.length → 2 ≤ a[j] → b i = b j → i = j

def spare (n : ℕ) (b : ℕ → ℕ) (i : ℕ) : ℤ :=
  if i = 0 then -1 else if i+1 = n then n else b i

theorem Interior.fits {b : ℕ → ℕ} (h : Interior a b) : FitsRow a := by
  refine ⟨spare a.length b,?_,?_,?_⟩
  · intro i hi l
    unfold spare
    split
    · omega
    split
    · omega
    have := (h.valid _ hi (by omega) (by omega) l).1
    omega
  · intro i hi l j hj e
    unfold spare at e
    split at e
    · omega
    split at e
    · omega
    have r := (h.valid _ hi (by omega) (by omega) l).2
    rw [show b i = j by omega,List.getElem?_eq_getElem hj] at r
    exact Option.some.inj r
  intro i hi l j hj t e
  have p (x : ℕ) (hx : x < a.length) (g : 2 ≤ a[x]) :
      0 < x → x+1 < a.length → b x < a.length := by
    intro r s
    have := (h.valid _ hx r s g).1
    omega
  have u := p i hi l
  have v := p j hj t
  unfold spare at e
  split_ifs at e <;> try omega
  exact h.unique i hi (by omega) (by omega) l j hj (by omega) (by omega) t (by omega)

theorem short_row (a : Gaps) (h : a.length ≤ 2) : FitsRow a :=
  Interior.fits (b:=id) ⟨fun i _ r t => by omega,fun i _ r t => by omega⟩

/-- A partner in a larger list restricts to the row whenever the
matched position is internal. -/
def InsideMatch (a : Gaps) (start n : ℕ) (b : ℕ → ℕ) :=
  (∀ i, start < i → i+1 < start+n → (a[i]?.getD 0) ≥ 2 →
    (b i+1 = i ∨ b i = i+1) ∧ a[b i]? = some 0) ∧
  ∀ i, start < i → i+1 < start+n → (a[i]?.getD 0) ≥ 2 →
    ∀ j, start < j → j+1 < start+n → (a[j]?.getD 0) ≥ 2 → b i = b j → i = j

theorem fits_segment {l r : Gaps} {b : ℕ → ℕ}
    (h : InsideMatch (l ++ a ++ r) l.length a.length b) : FitsRow a := by
  have get (i : ℕ) (hi : i < a.length) :
      (l ++ a ++ r)[l.length+i]? = some a[i] := by
    rw [List.getElem?_append_left (by simp [hi]),List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi]
  apply Interior.fits (b:=fun i => b (l.length+i)-l.length)
  constructor
  · intro i hi u v g
    obtain ⟨e,t⟩ := h.1 (l.length+i) (by omega) (by omega) (by rw [get i hi]; exact g)
    refine ⟨by omega,?_⟩
    have k := get (b (l.length+i)-l.length) (by omega)
    rw [show l.length+(b (l.length+i)-l.length) = b (l.length+i) by omega,t] at k
    rw [List.getElem?_eq_getElem (by omega)]
    exact k.symm
  intro i hi u v g j hj p q f e
  have z := h.2 (l.length+i) (by omega) (by omega) (by rw [get i hi]; exact g)
    (l.length+j) (by omega) (by omega) (by rw [get j hj]; exact f)
  have := (h.1 (l.length+i) (by omega) (by omega) (by rw [get i hi]; exact g)).1
  have := (h.1 (l.length+j) (by omega) (by omega) (by rw [get j hj]; exact f)).1
  omega

end HP3D.Lower
