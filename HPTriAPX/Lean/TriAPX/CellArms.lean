module
public import TriAPX.CellGeometry

/-! Inward approaches for high and low cells. A high path makes
a vertical ascent. The low alternative spends the same time below. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Cell
variable {P : Dimensions} (W : Cell P)

def rampAt (t : Bool) (i : ℤ) : Site :=
  if i ≤ half P-W.leg then (sx W.c t (half P-i),W.y)
  else if i ≤ half P-W.leg+W.b then (sx W.c t W.leg,W.y+i-(half P-W.leg))
  else (sx W.c t (half P-i+W.b),W.y+W.b)

def ramp (t : Bool) : Route where
  len := half P-P.port+W.b
  atTime := W.rampAt t
  nonneg := by have := W.near; have := W.scale; omega
  step i _ _ := by
    have b := W.scale.2.2.1
    cases t <;> simp only [rampAt,sx,ite_true,Bool.false_eq_true,ite_false] <;>
      split_ifs <;> simp [Adj,dirs] <;> omega
  simple i _ _ j _ _ e := by
    have b := W.scale.2.2.1
    cases t <;> simp only [rampAt,sx,ite_true,Bool.false_eq_true,ite_false] at e <;>
      split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

theorem rampEnds (t : Bool) (h : W.high = true) :
    (W.ramp t).start = W.outer t ∧ (W.ramp t).finish = W.portAt t := by
  have := W.near
  have := W.scale.2.2.1
  simp only [Route.start,Route.finish,ramp,rampAt,outer,portAt,mid,h,ite_true]
  rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    show half P-(half P-P.port+W.b)+W.b = P.port by omega,sub_zero]
  trivial

theorem rampSites (t : Bool) (h : W.high = true) {z : Site} (m : (W.ramp t).visits z) :
    W.Side (distX W.c t z.1) z.2 := by
  obtain ⟨i,l,r,rfl⟩ := m
  have := W.near
  have := W.scale.2.2.1
  change i ≤ half P-P.port+W.b at r
  simp only [ramp,rampAt,Side,h,ite_true]
  split_ifs <;> simp only [dist_sx] <;> first | omega | (simp; omega)

def leftLow : Detours where
  l := W.c-half P
  r := W.c-P.port
  y := W.y
  s := W.c-P.step/5
  e := W.b
  beginAt := by have := W.scale; omega
  amount := W.scale.2.2.1
  parity := W.scale.2.2.2.1
  endAt := by have := W.scale; omega

def rightLow : Detours where
  l := W.c+P.port
  r := W.c+half P
  y := W.y
  s := W.c+P.step/8+1
  e := W.b
  beginAt := by have := W.scale; omega
  amount := W.scale.2.2.1
  parity := W.scale.2.2.2.1
  endAt := by have := W.scale; omega

def low (t : Bool) := if t then W.rightLow.run.reverse else W.leftLow.run

theorem lowEnds (t : Bool) (h : W.high = false) :
    (W.low t).start = W.outer t ∧ (W.low t).finish = W.portAt t := by
  cases t
  · simp only [low,outer,portAt,mid,h,sx,Bool.false_eq_true,ite_false,add_zero]
    exact W.leftLow.ends
  simp only [low,outer,portAt,mid,h,sx,Bool.false_eq_true,ite_false,ite_true,add_zero,
    Route.reverse_start,Route.reverse_finish]
  exact ⟨W.rightLow.ends.2,W.rightLow.ends.1⟩

private theorem lowL {x y c l p s b v : ℤ} (g : s/8+2*b+10 < s/5)
    (h : c-l ≤ x ∧ x ≤ c-p ∧ (v = y ∨ (c-s/5 ≤ x ∧ x < c-s/5+b ∧ v = y+1))) :
    p ≤ c-x ∧ c-x ≤ l ∧ (v = y ∨ (s/8 ≤ c-x ∧ c-x ≤ s/5 ∧ v = y+1)) := by omega

private theorem lowR {x y c l p s b v : ℤ} (g : s/8+2*b+10 < s/5)
    (h : c+p ≤ x ∧ x ≤ c+l ∧ (v = y ∨ (c+s/8+1 ≤ x ∧ x < c+s/8+1+b ∧ v = y+1))) :
    p ≤ x-c ∧ x-c ≤ l ∧ (v = y ∨ (s/8 ≤ x-c ∧ x-c ≤ s/5 ∧ v = y+1)) := by omega

theorem lowSites (t : Bool) (h : W.high = false) {z : Site} (m : (W.low t).visits z) :
    W.Side (distX W.c t z.1) z.2 := by
  have b := W.scale.2.2.2.2.1
  cases t <;> simp only [low,ite_true,Bool.false_eq_true,ite_false,Route.reverse_visits] at m
  · have g := W.leftLow.sites m
    simp only [Side,h,leftLow,distX,Bool.false_eq_true,ite_false] at g ⊢
    exact lowL b g
  have g := W.rightLow.sites m
  simp only [Side,h,rightLow,distX,Bool.false_eq_true,ite_false,ite_true] at g ⊢
  exact lowR b g

end TriAPX.Patch.Dimensions.Cell
