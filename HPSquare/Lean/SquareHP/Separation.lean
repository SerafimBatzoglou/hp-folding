module

public import SquareHP.Trace

/-! Disjointness and inclusion of nonzero face sets, including panels
    sharing a row or column. No simplicity or connectivity hypothesis. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}

theorem coord_le (B : s.Program) {x y : HPos B.schedule.tape.word}
    (same : B.lineNo x = B.lineNo y) (le : B.loc x ≤ B.loc y) : B.coord x ≤ B.coord y :=
  le_of_not_gt fun e => (not_lt_of_ge le) ((B.compare_loc same.symm).mp e)

namespace Cell
variable (C D : B.Cell f) {m t : ℕ}

/-- Coordinate of the step in increasing local rank order. -/
noncomputable def cut (m t : ℕ) := if (B.arm (C.p m)).val < 11 then t
  else B.schedule.tape.word.length - (t+1)

theorem span (a : C.l ≤ m) (b : m ≤ C.h) (ht : t+1 < B.schedule.tape.word.length) :
    C.covers t m ↔ B.coord (C.p m) ≤ C.cut m t ∧ C.cut m t < B.coord (C.q m) := by
  have r := C.rows m a b
  have ord := (B.compare_loc r).mpr (C.order m a b)
  rw [covers,probe_ne]
  unfold cut
  unfold coord at ord ⊢
  rw [← B.line_eq.mp r] at ord ⊢
  have := (C.p m).val.isLt
  have := (C.q m).val.isLt
  split_ifs at * <;> omega

theorem common_cut (a : C.l ≤ m) (b : m ≤ C.h) (u : D.l ≤ m) (v : m ≤ D.h) (t : ℕ) :
    C.cut m t = D.cut m t := by
  unfold cut
  rw [B.line_eq.mp ((C.rowP _ a b).trans (D.rowP _ u v).symm)]

def region := {z : Site | C.value z ≠ 0}

theorem disjoint (low : 672*(s.ceiling-f.score) < s.mobile)
    (sep : ∀ r, C.l ≤ r → r < C.h → D.l ≤ r → r < D.h →
      ∀ m, r ≤ m → m ≤ r+1 → B.loc (C.q m) ≤ B.loc (D.p m)) :
    Disjoint C.region D.region := by
  apply Set.disjoint_left.mpr
  intro z inside other
  apply other
  apply C.visible.disjoint D.visible C.vanishes D.vanishes _ z inside
  intro t ht c a
  by_contra b
  obtain ⟨r,m,u⟩ := C.hit ht a
  obtain ⟨k,n,v⟩ := D.hit ht b
  obtain ⟨rfl,rfl⟩ := u.unique v low
  have l := u.bot.trans u.lower
  have h := u.upper.trans u.top
  have p := v.bot.trans v.lower
  have q := v.upper.trans v.top
  have left := (C.span l h ht).mp u.step
  have right := (D.span p q ht).mp v.step
  have e := B.coord_le ((C.rowQ _ l h).trans (D.rowP _ p q).symm)
    (sep _ u.bot u.top v.bot v.top _ u.lower u.upper)
  exact (not_lt_of_ge (e.trans right.1)) ((C.common_cut D l h p q t) ▸ left.2)

theorem stacked (low : 672*(s.ceiling-f.score) < s.mobile) (sep : C.h ≤ D.l) :
    Disjoint C.region D.region :=
  C.disjoint D low (fun _ _ a b _ => False.elim ((not_lt_of_ge (sep.trans b)) a))

theorem side_by_side (low : 672*(s.ceiling-f.score) < s.mobile)
    (sep : ∀ m, C.l ≤ m → m ≤ C.h → D.l ≤ m → m ≤ D.h →
      B.loc (C.q m) ≤ B.loc (D.p m)) :
    Disjoint C.region D.region :=
  C.disjoint D low (fun _ a b u v m p q => sep m (a.trans p) (q.trans b) (u.trans p) (q.trans v))

theorem contains (low : 672*(s.ceiling-f.score) < s.mobile)
    (bot : C.l ≤ D.l) (top : D.h ≤ C.h)
    (ord : ∀ m, D.l ≤ m → m ≤ D.h →
      B.loc (C.p m) ≤ B.loc (D.p m) ∧ B.loc (D.q m) ≤ B.loc (C.q m)) :
    D.region ⊆ C.region := by
  have transfer (t : ℕ) (ht : t+1 < B.schedule.tape.word.length) (c : Bool)
      (inside : f.sample c D.value t ≠ 0) : f.sample c C.value t ≠ 0 := by
    obtain ⟨r,m,x⟩ := D.hit ht inside
    have a := x.bot.trans x.lower
    have b := x.upper.trans x.top
    have l := bot.trans a
    have h := b.trans top
    obtain ⟨o,p⟩ := ord _ a b
    have left := B.coord_le ((C.rowP _ l h).trans (D.rowP _ a b).symm) o
    have right := B.coord_le ((D.rowQ _ a b).trans (C.rowQ _ l h).symm) p
    have u := bot.trans x.bot
    have v := lt_of_lt_of_le x.top top
    have y : C.Hit t c r m := by
      refine ⟨u,v,(C.common_page D u v x.bot x.top).trans x.side,x.lower,x.upper,?_⟩
      rw [C.span l h ht,C.common_cut D l h a b]
      obtain ⟨i,j⟩ := (D.span a b ht).mp x.step
      exact ⟨left.trans i,lt_of_lt_of_le j right⟩
    exact y.read_ne low ht
  intro z hz
  let op := fun x y : ℤ => if y = 0 then x else 0
  have e : op (D.value z) (C.value z) = 0 := by
    apply D.visible.relation C.visible D.vanishes C.vanishes op rfl _ _ z
    · intro t ht c
      change op (f.sample c D.value t) (f.sample c C.value t) = 0
      by_cases d : f.sample c D.value t = 0
      · simp [op,d]
      · simp [op,transfer _ ht _ d]
    · intro x y
      simp only [op,neg_eq_zero]
      split <;> omega
  change C.value z ≠ 0
  intro eq
  exact hz (by simpa [op,eq] using e)

end Cell
end SquareHP.Rails.Size.Program
