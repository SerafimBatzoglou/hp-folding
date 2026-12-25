module

public import SquareHP.RibbonBoxes

/-! A route entering the occupied envelope only along the axial
    approach can meet the ribbon only at its own endpoint. This
    works even when an activation overhangs that endpoint. -/
@[expose] public section
namespace SquareHP.Draw

theorem Reads.ends {c v a b S} (h : Reads c v a b S) (ab : a ≤ b) (mono : Monotone c) :
    S (v a) ∧ S (v b) := by
  obtain ⟨f,w,_,_,m⟩ := h
  rw [← w a le_rfl ab,← w b ab le_rfl]
  exact ⟨m _ le_rfl (mono ab),m _ (mono ab) le_rfl⟩

end SquareHP.Draw

namespace SquareHP.Rails.Size.Plan
open Draw
variable (P : Plan) {l a b r t : ℕ} {p : Site}

def portAt (a b : ℕ) (exit : Bool) := if exit then b else a

def axial (l a b : ℕ) (exit : Bool) (r : ℕ) (p : Site) :=
  p.2 = r ∧ (if exit then (P.axisX l b:ℤ) ≤ p.1 else p.1 ≤ P.axisX l a)

theorem only_port (H : P.Scaled) (h : Program.Block l) (d : P.Draws l a b) (ab : a ≤ b)
    (hr : r ≤ 4) (ht : t ≤ 4) (e : Bool) (u : P.axial l a b e r p) (v : P.used l a b t p) :
    r = t ∧ p = point (P.timer l) r (portAt a b e) := by
  obtain ⟨y,x⟩ := u
  have w := P.in_strip H h ht v (by unfold shallow rise; omega)
  have m := (d.lane r hr).ends ab (P.timer_mono l r).monotone
  have pin : p = point (P.timer l) r (portAt a b e) := by
    apply Prod.ext _ y
    change p.1 = P.axisX l (portAt a b e)
    unfold stripAt at w
    cases e <;> simp only [portAt,Bool.false_eq_true,↓reduceIte] at x ⊢ <;> omega
  refine ⟨d.exclusive r hr t ht p ?_ v,pin⟩
  rw [pin]
  cases e
  · exact m.1
  exact m.2

def envelope (l j k : ℕ) (p : Site) :=
  P.stripAt l (P.startRank l j) (P.endRank l k) p ∨ ∃ g, j ≤ g ∧ g ≤ k ∧ P.groupBox l g p

end SquareHP.Rails.Size.Plan

namespace SquareHP.Rails.Instance
open Draw Size.Plan
variable (A : Instance) {i k : ℕ} {x : ℕ → Site} {S : Regions}

def tokenEnvelope (i k : ℕ) := (A.render i k).envelope 10 (A.start i) (A.start i+4)

theorem approach_of_axial (l : k ∈ A.stock.T)
    (lane : ∀ r, r ≤ 4 → Run (x r) (A.tokenTable i k r (A.first i)) (A.charge i k r+1) (S r))
    (apart : ∀ r, r ≤ 4 → ∀ t, t ≤ 4 → ∀ p, S r p → S t p → r = t)
    (access : ∀ r, r ≤ 4 → ∀ p, S r p → A.tokenEnvelope i k p →
      (A.render i k).axial 10 (A.first i) (A.last i) false r p) :
    A.Approach i k x S := by
  refine ⟨lane,apart,?_⟩
  intro r hr t ht p u v
  have ok := A.render_scaled i l
  have env : A.tokenEnvelope i k p :=
    (A.render i k).covers_interval ok mobileBlock (j := A.start i) (k := A.start i+4) ht v
  have ab : A.first i ≤ A.last i := by rw [A.first_eq,A.last_eq]; omega
  exact (A.render i k).only_port ok mobileBlock (A.render_ribbon i l) ab hr ht false
    (access _ hr _ u env) v

end SquareHP.Rails.Instance
