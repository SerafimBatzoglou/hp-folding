module

public import CubicHP.TrackPlan

/-! Fill a zero-charge block of any width with ordinary ladders.
On a single gap the same route can pay the right direct contact. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

variable {s : Board} {free : Bool} {i d : ℕ}

theorem OK.length_one (h : s.OK) (u : s.width = 1) :
    2 ≤ s.duration ∧ s.duration % 2 = 0 := by
  have := h.strict (show 0 < s.width by omega) le_rfl
  have := h.first
  have := h.even _ le_rfl
  unfold duration
  omega

theorem ladder_pins (h : s.OK) (u : s.width = 1) (m : i ≤ s.width) :
    ladder s.duration (s.time i) = diag i := by
  have := (h.length_one u).1
  rcases m.eq_or_lt with rfl|v
  · change ladder s.duration s.duration = _
    simp [ladder,show ¬s.duration < s.duration / 2 by omega,diag,u]
  rw [show i = 0 by omega,h.first]
  simp [ladder,diag,show 0 < s.duration / 2 by omega]

theorem ladder_slab (free : Bool) (l : i < d) : Slab 1 free (ladder d i) := by
  unfold ladder
  split_ifs <;> first | omega | constructor <;> simp [X,Y,Z]
  omega

theorem OK.one (h : s.OK) (u : s.width = 1) (free : Bool)
    (p : Wins (ladder s.duration) s.duration s.H s.charge) :
    s.Draw free (ladder s.duration) := by
  exact ⟨ladder_run (h.length_one u).2,fun _ l => u.symm ▸ ladder_slab free l,
    fun _ => ladder_pins h u,p⟩

theorem ladder_score {H : ℕ → Prop} (m : 2 < d) (l : H 0) (u : H (d-1)) :
    Wins (ladder d) d H 1 := by
  have e : ordinary 2 false 0 d = ladder d := by
    funext j
    simp [ordinary,place,exchange,Weave.flip,orient,Weave.row,X,Y,Z]
  rw [← e]
  exact Wins.direct 2 false 0 m l u

theorem OK.direct (h : s.OK) (u : s.width = 1) (free : Bool)
    (c : s.charge = 1) (m : 2 < s.duration) (l : s.H 0) (r : s.H (s.duration-1)) :
    s.Draw free (ladder s.duration) := by
  apply h.one u free
  rw [c]
  exact ladder_score m l r

def every (_ : ℕ) := true
def plainPlan (s : Board) : Plans := fun a b => ladder (s.time b - s.time a)
def plain (s : Board) := s.plot every s.plainPlan

theorem Block.single {a b : ℕ} (v : s.Block every a b) : b = a+1 := by
  have := v.lt
  by_contra! e
  exact v.gap (a+1) (by omega) (by omega) (.inr (.inr rfl))

theorem OK.plain (h : s.OK) (z : s.charge = 0) (free : Bool) :
    s.Draw free s.plain := by
  apply h.assemble
  intro a b v
  have g := h.part v.lt.le v.bound
  have m : (s.part a b).width = 1 := by simp [Board.part,v.single]
  have e : (s.part a b).charge = 0 := by
    have := h.mono v.bound le_rfl
    unfold charge at z
    rw [part_charge s v.lt.le]
    omega
  rw [plainPlan,← part_length s v.lt.le]
  apply g.one m
  rw [e]
  exact Wins.zero _ _ _

def fill (s : Board) (F : Plans) : Plans :=
  fun a b => if (s.part a b).charge = 0 then (s.part a b).plain else F a b

def Active (s : Board) (cut : ℕ → Bool) (free : Bool) (F : Plans) : Prop :=
  ∀ a b, s.Block cut a b → 0 < (s.part a b).charge →
    (s.part a b).Draw (s.terminal free b) (F a b)

theorem OK.fill {cut : ℕ → Bool} {F : Plans} (h : s.OK) (v : s.Active cut free F) :
    s.Draw free (s.plot cut (s.fill F)) := by
  apply h.assemble
  intro a b q
  unfold Board.fill
  split <;> rename_i e
  · exact (h.part q.lt.le q.bound).plain e _
  exact v a b q (by omega)

end CubicHP.Ratio.Slide.Board
