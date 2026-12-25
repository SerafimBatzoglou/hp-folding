module

public import SquareHP.AxisDistances

/-! Every occupied site of a straight portion lies either near the
    axis or inside a specific square enlarged by 2w. No box is needed
    for a group outside the portion. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Draw
variable (P : Plan) {l i j k a b r : ℕ} {p : Site}

def stripAt (l a b : ℕ) (p : Site) :=
  (P.axisX l a:ℤ) ≤ p.1 ∧ p.1 ≤ P.axisX l b ∧ shallow P.rise p

def groupBox (l j : ℕ) (p : Site) :=
  let R := (P.z l j:ℤ)+2*P.size.wNat
  P.centerX l j - R ≤ p.1 ∧ p.1 ≤ P.centerX l j + R ∧ 2-R ≤ p.2 ∧ p.2 ≤ 2+R

theorem in_strip (H : P.Scaled) (h : Program.Block l) (hr : r ≤ 4)
    (hit : P.used l a b r p) (low : shallow P.rise p) : P.stripAt l a b p := by
  obtain ⟨i,u,v,w⟩ := hit
  have e := (P.profile H h hr w).1 low
  have m : Monotone (P.axisX l) := (P.timer_mono l 2).monotone
  have := m u
  have := m (show i+1 ≤ b from v)
  exact ⟨by omega,by omega,low⟩

theorem in_box (H : P.Scaled) (h : Program.Block l) (hr : r ≤ 4)
    (hit : P.used l a b r p) (high : ¬shallow P.rise p) :
    ∃ j, j < P.size.countF l ∧ a ≤ P.frontSlot l j ∧ P.backSlot l j < b ∧ P.groupBox l j p := by
  obtain ⟨i,u,v,w⟩ := hit
  obtain ⟨j,s,e,x,y,z,t⟩ := (P.profile H h hr w).2.2 high
  have m := (P.from_kind l e).1
  have q := P.slot_range l e
  have r := P.active_ranks l j
  have d := P.group_span h m (a := i) (by omega) (by omega)
  have f := P.size.weight_margin
  refine ⟨j,m,by omega,by omega,?_⟩
  unfold groupBox
  dsimp only
  unfold rise at z t
  unfold setback at x y
  split_ifs at x y <;> omega

theorem covers_interval (H : P.Scaled) (h : Program.Block l) (hr : r ≤ 4)
    (hit : P.used l (P.startRank l j) (P.endRank l k) r p) :
    P.stripAt l (P.startRank l j) (P.endRank l k) p ∨
      ∃ g, j ≤ g ∧ g ≤ k ∧ P.groupBox l g p := by
  by_cases low : shallow P.rise p
  · exact .inl (P.in_strip H h hr hit low)
  obtain ⟨g,_,a,b,u⟩ := P.in_box H h hr hit low
  refine .inr ⟨g,?_,?_,u⟩
  · by_contra! bad
    have lt := P.place_lt l (show 33+33*g < 29+33*j by omega)
    unfold startRank frontSlot at a
    omega
  by_contra! bad
  have lt := P.place_lt l (show 43+33*k < 31+33*g by omega)
  exact (not_lt.mpr lt.le) b

theorem marks_strip (H : P.Scaled) (h : Program.Block l) (hr : r ≤ 4)
    (hit : P.used l (P.marksStart l j) (P.marksEnd l j) r p) :
    P.stripAt l (P.marksStart l j) (P.marksEnd l j) p := by
  apply P.in_strip H h hr hit
  obtain ⟨i,u,v,w⟩ := hit
  by_contra high
  obtain ⟨t,s,e,_⟩ := (P.profile H h hr w).2.2 high
  exact P.marks_outside l j u v e

end SquareHP.Rails.Size.Plan
