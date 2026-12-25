module

public import SquareHP.Track

/-! Dense local columns contain the exact restrictions of the global
    columns. They have common rank order and few omissions in each row. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program

variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  {l : ℕ} {x : HPos B.schedule.tape.word}

namespace Track
variable {B f} {v w : ℕ → HPos B.schedule.tape.word}
  (h : Track f B.lineNo l x v) (k : Track f B.lineNo l x w)
include h

theorem straight (low : 672*(s.ceiling-f.score) < s.mobile) (r : ℕ)
    (a : l ≤ r) (b : r ≤ l+2) :
    f.pos (v (r+2)).val - f.pos (v (r+1)).val =
    f.pos (v (r+1)).val - f.pos (v r).val := by
  apply B.straight_through f low (h.step r a (by omega)) (h.step (r+1) (by omega) (by omega))
  · rw [h.line r a (by omega),h.line (r+1) (by omega) (by omega)]
  · rw [h.line (r+1) (by omega) (by omega),h.line (r+2) (by omega) (by omega)]

include k in
theorem unique (low : 672*(s.ceiling-f.score) < s.mobile) (t : ℕ) (a : l ≤ t) (b : t ≤ l+4) :
    v t = w t := by
  have inn (u : ℕ) (lo : l ≤ u) (hi : u ≤ l+2) : v (u+1) = w (u+1) :=
    B.unique_full f (h.full u lo hi) (k.full u lo hi)
      ((h.line _ (by omega) (by omega)).trans (k.line _ (by omega) (by omega)).symm)
      ((h.component _ (by omega) (by omega)).trans (k.component _ (by omega) (by omega)).symm)
  rcases (show t = l ∨ t = l+4 ∨ l < t ∧ t < l+4 by omega) with e|e|⟨a',b'⟩
  · have s₁ := h.straight low l le_rfl (by omega)
    have s₂ := k.straight low l le_rfl (by omega)
    rw [inn l le_rfl (by omega),h.mid,← k.mid] at s₁
    rw [e]
    exact Subtype.ext (f.unique (sub_right_inj.mp (s₁.symm.trans s₂)))
  · have s₁ := h.straight low (l+2) (by omega) le_rfl
    have s₂ := k.straight low (l+2) (by omega) le_rfl
    rw [inn (l+2) (by omega) le_rfl,h.mid,← k.mid] at s₁
    rw [e]
    exact Subtype.ext (f.unique (sub_left_inj.mp (s₁.trans s₂.symm)))
  · have h' := inn (t-1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)] at h'

end Track

theorem local_aligned (l : ℕ) :
    B.Aligned f (B.centers f l) (B.pickTrack f l) l (l+4) where
  row i h := (B.picked f h).line
  edge i h := (B.picked f h).step
  disjoint i u j w t a b e := by
    have p := B.picked f u
    have q := B.picked f w
    have c := p.component t a b
    rw [e,q.component t a b] at c
    exact B.unique_full f p.mid_full q.mid_full (p.center.trans q.center.symm) c.symm

theorem extends_global (low : 672*(s.ceiling-f.score) < s.mobile) (h : Block l)
    {i : B.Entry f} (hi : i ∈ B.good f) (t : ℕ) (a : l ≤ t) (b : t ≤ l+4) :
    B.pickTrack f l (B.post f i (l+2)) t = B.post f i t := by
  have upper := h.range
  have z : Track f B.lineNo l (B.post f i (l+2)) (B.post f i) :=
    ⟨rfl,fun u _ hu => (B.aligned f).row i hi u (by omega) (by omega),
      fun u _ hu => (B.aligned f).edge i hi u (by omega) (by omega)⟩
  exact (B.picked f (B.includes_global f hi h)).unique z low t a b

theorem local_columns (low : 672*(s.ceiling-f.score) < s.mobile) (h : Block l) :
    B.Aligned f (B.centers f l) (B.pickTrack f l) l (l+4) ∧
    (∀ r, l ≤ r → r ≤ l+4 →
       s.width r - (B.centers f l).card ≤ 4*(B.loss f (l+1)+B.loss f (l+3))) ∧
    (∀ i ∈ B.centers f l, ∀ t, l ≤ t → t ≤ l+2 →
      f.pos (B.pickTrack f l i (t+2)).val - f.pos (B.pickTrack f l i (t+1)).val =
      f.pos (B.pickTrack f l i (t+1)).val - f.pos (B.pickTrack f l i t).val) ∧
    (∀ i ∈ B.good f, B.post f i (l+2) ∈ B.centers f l ∧
      ∀ t, l ≤ t → t ≤ l+4 → B.pickTrack f l (B.post f i (l+2)) t = B.post f i t) := by
  refine ⟨B.local_aligned f l,?_,fun _ hx => (B.picked f hx).straight low,
     fun _ hi => ⟨B.includes_global f hi h,B.extends_global f low h hi⟩⟩
  intro r a b
  rw [h.width s r a b]
  have := B.centers_size f low h
  omega

end SquareHP.Rails.Size.Program
