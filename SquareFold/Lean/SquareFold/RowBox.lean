module

public import SquareFold.RowPrice

/-! Translate legal walks into the positive 2n by 2n box. A horizontal
cut counts the backbone edges with just one endpoint below it. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP

variable {w : Word} {q : Idx w → Site} {K : ℕ}

def Thin (q : Idx w → Site) (K : ℕ) :=
  ∀ y : ℤ, ∃ s : Finset (Idx w), s.card ≤ K ∧
    ∀ i j : Idx w, i.val+1 = j.val → j ∉ s → ((q i).2 < y ↔ (q j).2 < y)

def side (w : Word) := 2*w.length+1

def Inside (p : Idx w → ℕ × ℕ) :=
  ∀ i, 0 < (p i).1 ∧ (p i).1 < side w ∧ 0 < (p i).2 ∧ (p i).2 < side w

def origin (q : Idx w → Site) : Site :=
  if h : 0 < w.length then q ⟨0,h⟩ else (0,0)

def box (q : Idx w → Site) (i : Idx w) : ℕ × ℕ :=
  (((q i).1 - (origin q).1 + w.length).toNat,((q i).2 - (origin q).2 + w.length).toNat)

theorem radius (a : legal w q) (i : Idx w) :
    ((q i).1-(origin q).1).natAbs ≤ i.val ∧
    ((q i).2-(origin q).2).natAbs ≤ i.val := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => simp [origin,hi]
  | succ i ih =>
    have hi' : i < w.length := by omega
    have prev := ih hi'
    have e := a.2 ⟨i,hi'⟩ ⟨i+1,hi⟩ rfl
    simp only [unit] at e
    simp only at prev ⊢
    omega

theorem inside_box (a : legal w q) : Inside (box q) := by
  intro i
  have := radius a i
  simp only [side,box]
  omega

theorem box_shift (a : legal w q) (i : Idx w) :
    sites (box q) i = ((q i).1 - (origin q).1 + w.length,
                       (q i).2 - (origin q).2 + w.length) := by
  have := radius a i
  simp only [sites,box,Prod.mk.injEq]
  omega

theorem box_unit (a : legal w q) (i j : Idx w) :
    unit (sites (box q) i) (sites (box q) j) ↔ unit (q i) (q j) := by
  simp only [unit,box_shift a]
  omega

theorem box_legal (a : legal w q) : legal w (sites (box q)) := by
  constructor
  · intro i j h
    simp only [box_shift a,Prod.mk.injEq] at h
    apply a.1
    ext <;> omega
  exact fun i j t => (box_unit a i j).mpr (a.2 i j t)

theorem box_contacts (a : legal w q) : contacts w (sites (box q)) = contacts w q := by
  simp only [contacts,box_unit a]

theorem Thin.boxed (h : Thin q K) (a : legal w q) : Thin (sites (box q)) K := by
  intro y
  obtain ⟨s,b,t⟩ := h (y+(origin q).2-w.length)
  refine ⟨s,b,fun i j e u => ?_⟩
  simp only [box_shift a]
  have := t i j e u
  omega

end SquareFold.Sweep
