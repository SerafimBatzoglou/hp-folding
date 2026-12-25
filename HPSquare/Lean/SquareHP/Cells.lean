module

public import SquareHP.Flanked

/-! The footprint on backbone edges of a region between ordered columns.
    A step and a page identify at most one incident pair of rows. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open Flux
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}

structure BandCell {w : Word} (g : Fold w) (rowOf rankOf : HPos w → ℕ) where
  p : ℕ → HPos w
  q : ℕ → HPos w
  l : ℕ
  h : ℕ
  tall : l+2 ≤ h
  rowP : ∀ r, l ≤ r → r ≤ h → rowOf (p r) = r
  rowQ : ∀ r, l ≤ r → r ≤ h → rowOf (q r) = r
  order : ∀ r, l ≤ r → r ≤ h → rankOf (p r) < rankOf (q r)
  pair : g.Paired p q l h
  visible : g.Visible (g.field p q l h)

abbrev Cell (B : s.Program) (f : Fold B.schedule.tape.word) := BandCell f B.lineNo B.loc

def Aligned.cell {ι : Type} {I : Finset ι} {v : ι → ℕ → HPos B.schedule.tape.word}
    {lo hi : ℕ} (A : B.Aligned f I v lo hi) (low : 672*(s.ceiling-f.score) < s.mobile)
    {i j : ι} (u : i ∈ I) (w : j ∈ I) (ord : B.loc (v i lo) < B.loc (v j lo))
    {l h : ℕ} (bot : lo ≤ l) (top : h ≤ hi) (tall : l+2 ≤ h) : B.Cell f where
  p := v i
  q := v j
  l := l
  h := h
  tall := tall
  rowP r _ _ := A.row i u r (by omega) (by omega)
  rowQ r _ _ := A.row j w r (by omega) (by omega)
  order r _ _ := (A.order u w r (by omega) (by omega)).mp ord
  pair := A.paired low u w bot top
  visible := A.visible low u w bot top tall

namespace Cell
variable (C D : B.Cell f)

def value := f.field C.p C.q C.l C.h
def page (r : ℕ) := f.page (C.p r).val (C.p (r+1)).val
def covers (t m : ℕ) := probe t (C.p m) (C.q m) ≠ 0

theorem vanishes : Vanish C.value := f.field_vanish _ _ _ _

theorem rows (m : ℕ) (a : C.l ≤ m) (b : m ≤ C.h) :
    B.lineNo (C.p m) = B.lineNo (C.q m) :=
  (C.rowP m a b).trans (C.rowQ m a b).symm

theorem separate : Separate C.p C.q C.l C.h := by
  intro m a b r u v t x y
  exact (C.rowP _ u v).symm.trans
    ((B.common_row (C.rows _ u v) (C.rows _ a b) y x).trans (C.rowP _ a b))

theorem same_row {m n t : ℕ} (a : C.l ≤ m) (b : m ≤ C.h) (u : D.l ≤ n) (v : n ≤ D.h)
    (x : C.covers t m) (y : D.covers t n) : m = n := by
  obtain ⟨e,g⟩ := (probe_ne _ _ _).mp x
  obtain ⟨i,j⟩ := (probe_ne _ _ _).mp y
  exact (C.rowP _ a b).symm.trans ((B.common_row (t := t) (C.rows _ a b)
    (D.rows _ u v) ⟨e,g.le⟩ ⟨i,j.le⟩).trans (D.rowP _ u v))

theorem common_page {r : ℕ} (a : C.l ≤ r) (b : r < C.h) (u : D.l ≤ r) (v : r < D.h) :
    C.page r = D.page r :=
  B.same_contacts f (C.pair.first r a b) (D.pair.first r u v)
    ((C.rowP _ a b.le).trans (D.rowP _ u v.le).symm)
    ((C.rowP _ (by omega) b).trans (D.rowP _ (by omega) v).symm)

theorem opposite (low : 672*(s.ceiling-f.score) < s.mobile) {r : ℕ}
    (a : C.l ≤ r) (b : r < C.h) (u : D.l ≤ r+1) (v : r+1 < D.h) :
    C.page r ≠ D.page (r+1) := by
  have e := B.turns f low (C.pair.first r a b) (D.pair.first (r+1) u v)
    (by rw [C.rowP _ a b.le,C.rowP _ (by omega) b])
    ((C.rowP _ (by omega) b).trans (D.rowP _ u v.le).symm)
    (by rw [D.rowP _ u v.le,D.rowP _ (by omega) v])
  change (!C.page r) = D.page (r+1) at e
  rw [← e]
  cases C.page r <;> decide

/-- A backbone step on page c comes from the lower or upper row of band r. -/
structure Hit (t : ℕ) (c : Bool) (r m : ℕ) : Prop where
  bot : C.l ≤ r
  top : r < C.h
  side : C.page r = c
  lower : r ≤ m
  upper : m ≤ r+1
  step : C.covers t m

variable {C D} {t r m k n : ℕ} {c : Bool}

theorem Hit.unique (a : C.Hit t c r m) (b : D.Hit t c k n)
    (low : 672*(s.ceiling-f.score) < s.mobile) : r = k ∧ m = n := by
  have e := C.same_row D (a.bot.trans a.lower) (a.upper.trans a.top)
    (b.bot.trans b.lower) (b.upper.trans b.top) a.step b.step
  have p := a.side.trans b.side.symm
  have := a.lower
  have := a.upper
  have := b.lower
  have := b.upper
  refine ⟨?_,e⟩
  rcases lt_trichotomy r k with u|u|u
  · have : k = r+1 := by omega
    subst k
    exact False.elim (C.opposite D low a.bot a.top b.bot b.top p)
  · exact u
  · have : r = k+1 := by omega
    subst r
    exact False.elim (D.opposite C low b.bot b.top a.bot a.top p.symm)

end Cell
end SquareHP.Rails.Size.Program
