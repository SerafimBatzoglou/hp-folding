module

public import SquareFold.ArcTrim

/-! Translate the two advances from representative heads to the
advances from the ends of the old units. Encode the switch table
using actual lengths and an upper bound on the price. -/
@[expose] public section
namespace SquareFold.Alignment
open Match

def entryX (n : ℤ) (x y : Offer) :=
  (if y.centerLeft then advance n left x y else advance n right x y) -
    (if x.centerLeft = y.centerLeft then 0 else width x)

def entryY (n : ℤ) (x y : Offer) :=
  (if y.centerLeft then advance n right x y else advance n left x y) -
    (if x.centerLeft = y.centerLeft then width x else 0)

def startPrice (m : Offer) : ℤ := if m.singleton then 3 else 4

def switchPrice (d e : ℤ) (m : Offer) : ℤ :=
  if m.singleton then (if d = 1 then 2 else if e = 3 then 1 else 3) else 4

def Entry (n : ℤ) (x y : Offer) : Prop :=
  let d := entryX n x y
  let e := entryY n x y
  if x.centerLeft = y.centerLeft then
    d%2 = 0 ∧ e%2 = 0 ∧ 4 ≤ d ∧ (if y.singleton then 4 else 2) ≤ e ∧
      y.charge ≤ startPrice y
  else
    d%2 = 1 ∧ e%2 = 1 ∧ 1 ≤ d ∧ 3 ≤ e ∧ y.charge ≤ switchPrice d e y

variable {n : ℤ} {x y : Offer} {L : List Offer}

theorem nested.entries (h : nested n x y) :
    inner n x = entryX n x y + entryY n x y + span n y := by
  unfold nested at h
  unfold inner entryX entryY
  split_ifs <;> omega

theorem Entry.advance_bounds (h : Entry n x y) :
    0 < entryX n x y ∧ 0 < entryY n x y ∧ 4 ≤ entryX n x y + entryY n x y := by
  simp only [Entry] at h
  split_ifs at h <;> omega

theorem Entry.clear (e : Entry n x y) (t : nested n x y) (b : Shape n y) :
    5 ≤ inner n x := by
  have a := e.advance_bounds
  have c := b.span_bounds
  rw [t.entries]
  omega

theorem trimmed_clear (h : ∀ m ∈ L, Shape n m) (e : L.IsChain (Entry n))
    (t : L.IsChain (nested n)) : ∀ m ∈ trim n L, 0 < inner n m := by
  induction L with
  | nil => simp [trim]
  | cons x L ih =>
    cases L with
    | nil =>
      rw [trim]
      split
      · simp
      simpa using (show 0 < inner n x by omega)
    | cons y L =>
      obtain ⟨a,b⟩ := List.isChain_cons_cons.mp e
      obtain ⟨c,d⟩ := List.isChain_cons_cons.mp t
      rw [trim]
      intro m u
      rcases List.mem_cons.mp u with rfl|w
      · have g := a.clear c (h y (by simp))
        omega
      exact ih (fun m i => h m (List.mem_cons_of_mem _ i)) b d m w

structure Drawable (n : ℤ) (L : List Offer) : Prop where
  shape : ∀ m ∈ L, Shape n m
  opening : ∀ m ∈ L, m.charge ≤ startPrice m
  chain : L.IsChain (Entry n)
  order : L.IsChain (nested n)
  clear : ∀ m ∈ L, 0 < inner n m

theorem drawable_trim (h : ∀ m ∈ L, Shape n m) (p : ∀ m ∈ L, m.charge ≤ startPrice m)
    (e : L.IsChain (Entry n)) (t : L.IsChain (nested n)) : Drawable n (trim n L) := by
  have q := trim_prefix n L
  exact ⟨fun m i => h m (q.subset i),fun m i => p m (q.subset i),
    e.prefix q,t.prefix q,trimmed_clear h e t⟩

end SquareFold.Alignment
