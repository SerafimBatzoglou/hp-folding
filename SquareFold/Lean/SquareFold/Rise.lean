module

public import SquareFold.Fan

/-! Section 3.2, links and switches. A single excursion of arbitrary
width can occupy any two consecutive levels of a vertical rise. -/
@[expose] public section
namespace SquareFold.Rung
open SquareHP

/-- One arm in local coordinates. Its old and new anchors are the
left endpoints of horizontal rungs. The right arm is reflected. -/
structure Arm (d h : ℤ) (useOld giveNew : Prop) where
  path : ℤ → Site
  up : 0 < h
  span : 0 < d
  start : path 0 = (0,0)
  finish : path d = (0,h)
  unique : ∀ i j, 0 ≤ i → i ≤ d → 0 ≤ j → j ≤ d → path i = path j → i = j
  step : ∀ i, 0 ≤ i → i < d → Adj (path i) (path (i+1))
  box : ∀ i, 0 ≤ i → i ≤ d →
    (path i).1 ≤ 0 ∧ 0 ≤ (path i).2 ∧ (path i).2 ≤ h
  bottom : ∀ i, 0 < i → i ≤ d → (path i).2 = 0 → useOld ∧ (path i).1 < 0
  top : ∀ i, 0 ≤ i → i < d → giveNew → (path i).2 < h

/-- Begin the horizontal excursion at height k, with a horizontal
steps each way. A zero excursion is a straight segment. -/
def rise (a k t : ℤ) : Site :=
  if t ≤ k then (0,t)
  else if t ≤ k+a then (k-t,k)
  else if t ≤ k+2*a+1 then (t-(k+2*a+1),k+1)
  else (0,t-2*a)

theorem rise_unique (a k : ℤ) : Function.Injective (rise a k) := by
  intro i j e
  unfold rise at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

theorem rise_step (a k : ℤ) (ha : 0 ≤ a) (t : ℤ) :
    Adj (rise a k t) (rise a k (t+1)) := by
  unfold rise
  split_ifs <;> simp only [Fan.adj_iff] <;> omega

def excursion {d h a k : ℤ} {F G : Prop} (ha : 0 ≤ a)
    (hk : 0 ≤ k) (kl : k < h) (len : d = h+2*a)
    (need : 0 < a → k = 0 → F) (give : G → 0 < a → k+1 < h) :
    Arm d h F G where
  path := rise a k
  up := by omega
  span := by omega
  start := by unfold rise; rw [ite_eq_left hk]
  finish := by
    unfold rise
    split_ifs <;> apply Prod.ext <;> dsimp only <;> omega
  unique _ _ _ _ _ _ := fun e => rise_unique a k e
  step i _ _ := rise_step a k ha i
  box := by
    intro i l r
    unfold rise
    split_ifs <;> dsimp only <;> omega
  bottom := by
    intro i l r e
    have aux : 0 < a ∧ k=0 ∧ (rise a k i).1 < 0 := by
      unfold rise at e ⊢
      split_ifs at e ⊢ <;> dsimp only at * <;> omega
    exact ⟨need aux.1 aux.2.1,aux.2.2⟩
  top := by
    intro i l r g
    have := give g
    unfold rise
    split_ifs <;> dsimp only <;> omega

/-- Height two preserves a free ray and resets it on a straight side. -/
def link (d : ℤ) (hd : 2 ≤ d) (even : d%2 = 0) (F : Prop) [Decidable F] :
    Arm d 2 F (F ∨ d=2) := by
  by_cases e : F
  · exact excursion (a := (d-2)/2) (k := 0)
      (by omega) (by omega) (by omega) (by omega) (fun _ _ => e) (by intros; omega)
  · exact excursion (a := (d-2)/2) (k := 1)
      (by omega) (by omega) (by omega) (by omega) (by intros; omega)
      (by rintro (q|q) h; exact False.elim (e q); omega)

/-- Height three for odd advances or four for even advances.
Both exterior rays are untouched. -/
def tall (d h : ℤ) (hh : 3 ≤ h) (hd : h ≤ d) (eq : d%2 = h%2) :
    Arm d h False True :=
  excursion (a := (d-h)/2) (k := 1) (by omega) (by omega) (by omega)
    (by omega) (by intros; omega) (by intros; omega)

/-- Height one. A long side earns an extra edge and needs the old ray. -/
def short (d : ℤ) (hd : 1 ≤ d) (odd : d%2 = 1) :
    Arm d 1 (1 < d) (d=1) :=
  excursion (a := (d-1)/2) (k := 0) (by omega) (by omega) (by omega)
    (by omega) (by intros; omega) (by intros; omega)

end SquareFold.Rung
