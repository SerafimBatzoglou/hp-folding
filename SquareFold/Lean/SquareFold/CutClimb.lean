module

public import SquareFold.CutPeak
public import SquareFold.DrawingSplit

/-! Height comparisons for the complete set of geometric tile types. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Rung Drawing

variable {d e h x d' e' h' x' t : ℤ} {f g : ℕ} {F I G J A B : Prop}

theorem rising_rise {a k : ℤ} (_u : 0 ≤ a) : Rising (rise a k) d := by
  intro i _ _
  unfold rise
  split_ifs <;> dsimp only <;> omega

theorem rising_link {hd : 2 ≤ d} {ed : d%2=0} [Decidable F] :
    Rising (link d hd ed F).path d := by
  unfold link
  split <;> apply rising_rise <;> omega

theorem rising_tall {hh : 3 ≤ h} {hd : h ≤ d} {ed : d%2=h%2} :
    Rising (tall d h hh hd ed).path d := by apply rising_rise; omega

theorem rising_short {hd : 1 ≤ d} {ed : d%2=1} :
    Rising (short d hd ed).path d := by apply rising_rise; omega

theorem rising_straight : Rising straight.path 1 := rising_rise (by decide : (0:ℤ) ≤ 0)

theorem rising_bend {a : ℤ} : Rising (bend a) d := by
  intro i _ _
  unfold bend
  split_ifs <;> dsimp only <;> omega

theorem Rising.stack {p : Lane d h x F G} {q : Lane d' h' x' G A}
    (u : Rising p.path d) (v : Rising q.path d') :
    Rising (p.stack q).path (d+d') := by
  intro i l r
  change (p.joinPath q i).2 ≤ (p.joinPath q (i+1)).2
  by_cases a : i < d
  · rw [p.below q a.le,p.below q (by omega)]
    exact u _ l a
  rw [p.above q (by omega),p.above q (by omega),show i+1-d=i-d+1 by omega]
  exact add_le_add_right (v _ (by omega) (by omega)) h

def Ascends (p : Layer d e h x F I G J) :=
  Rising p.left.path d ∧ Rising p.right.path e

theorem Ascends.stack {p : Layer d e h x F I G J} {q : Layer d' e' h' x' G J A B}
    (u : Ascends p) (v : Ascends q) : Ascends (p.stack q) := by
  refine ⟨Rising.stack u.1 v.1,?_⟩
  simp only [Layer.stack,Lane.rename_path]
  exact Rising.stack u.2 v.2

theorem Ascends.pair_of {p : Arm d h F G} {q : Arm e h I J}
    (u : Rising p.path d) (v : Rising q.path e) : Ascends (pair p q) := ⟨u,v⟩

theorem ascends_slide {hd : 2 ≤ d} {he : 2 ≤ e} {ed : d%2=0} {ee : e%2=0} :
    Ascends (slideRight d e hd he ed ee) := ⟨rising_bend,rising_bend⟩

theorem ascends_prepare [Decidable I] {hd : 2 ≤ d} {he : 2 ≤ e} {par : d%2 = e%2}
    {permit : e%2 = 1 ∨ e=2 ∨ I ∨ 4 ≤ d} :
    Ascends (prepare d e I hd he par permit).2 := by
  let Q := fun p : (Σ h : ℤ, Layer d e h 0 False I (2 < (2:ℤ)) True) => Ascends p.2
  change Q (prepare d e I hd he par permit)
  unfold prepare
  by_cases odd : e%2 = 1
  · rw [dite_eq_left odd]
    constructor <;> apply rising_rise <;> omega
  by_cases both : 4 ≤ d ∧ 4 ≤ e
  · rw [dite_eq_right odd,dite_eq_left both]
    constructor <;> apply rising_rise <;> omega
  rw [dite_eq_right odd,dite_eq_right both]
  exact ⟨rising_link,rising_link⟩

theorem ascends_partners {p : Layer d e h 0 False I (2 < (2:ℤ)) True}
    (u : Ascends p) {hr : 2 ≤ t} {ev : t%2=0} :
    Ascends (p.partners hr ev) := u.stack ascends_slide

theorem climb_flat {u : flat f} {v : flat g} {p : Layer d e h x F I G J}
    {fi : F → west f} {ii : I → east f} {go : west g → G} {jo : east g → J}
    (a : Ascends p) : Climb (horizontal u v p fi ii go jo) := a

theorem climb_turn {u : flat f} {w : west f} {a : t ≠ 2 → east f}
    {hr : 2 ≤ t} {ev : t%2=0} :
    Climb (Drawing.turn u w a hr ev) := by
  refine ⟨fun _ _ _ => le_rfl,?_⟩
  intro i _ _
  change (Drawing.hook t i).2 ≤ (Drawing.hook t (i+1)).2
  unfold Drawing.hook
  split_ifs <;> dsimp only <;> omega

theorem Climb.flip {z : Tile f g d e} (a : Climb z) {u : valid f} {v : valid g} :
    Climb (z.flip u v) := ⟨a.2,a.1⟩

theorem climb_pivot {ht : 1 ≤ t} {hd : d = 2*t+h-1} {hh : 2 ≤ h}
    {p : Arm e (h-1) False J} {bg : flat g} {ray : east g → J}
    (u : Rising p.path e) : Climb (pivot ht hd hh p bg ray) := by
  constructor
  · intro i _ _
    change (foot t i).2 ≤ (foot t (i+1)).2
    unfold foot
    split_ifs <;> dsimp only <;> omega
  exact fun i l r => add_le_add_right (u i l r) 1

theorem climb_share : Climb share := by
  constructor <;> intro i l r <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> decide

theorem climb_lowRise {hd : 4 ≤ d} {he : 2 ≤ e} {ed : d%2=0} {ee : e%2=0} :
    Climb (lowRise hd he ed ee) := climb_pivot rising_link

theorem climb_highRise {hd : 6 ≤ d} {he : 4 ≤ e} {ed : d%2=0} {ee : e%2=0} :
    Climb (highRise hd he ed ee) := climb_pivot rising_tall

theorem climb_switch {hd : 3 ≤ d} {he : 5 ≤ e} {ed : d%2=1} {ee : e%2=1} :
    Climb (highSwitch hd he ed ee) := (climb_pivot rising_tall).flip (u := by unfold valid; decide) (v := by unfold valid; decide)

theorem climb_start {he : 3 ≤ e} {ee : e%2=1} :
    Climb (lowStart he ee) := (climb_pivot rising_straight).flip (u := by unfold valid; decide) (v := by unfold valid; decide)

end SquareFold.Sweep
