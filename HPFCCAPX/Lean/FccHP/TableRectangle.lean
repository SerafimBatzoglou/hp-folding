module

public import FccHP.TableProduct

/-! Rectangular finite differences detect every nonzero biadditive defect. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {X : Type} [Fintype X] [Ring X]

def stretch (g : X →+ Bit) (x y : X) := g (x*y) - g x*g y

omit [Fintype X] in
theorem rectangle (g : X →+ Bit) (a b x y : X) :
    stretch g a b =
      (stretch g (x+a) (y+b) - stretch g (x+a) y) -
        (stretch g x (y+b) - stretch g x y) := by
  simp only [stretch, add_mul, mul_add, map_add]
  ring

omit [Fintype X] in
theorem sub_err (u v : Bit) : err (u-v) 0 ≤ err u 0 + err v 0 := by
  simpa using binary (· - ·) u v 0 0

omit [Fintype X] in
theorem four_corners (g : X →+ Bit) (a b x y : X) :
    mulErr g a b ≤ mulErr g (x+a) (y+b) + mulErr g (x+a) y +
      (mulErr g x (y+b) + mulErr g x y) := by
  have p (i j) : mulErr g i j = err (stretch g i j) 0 := by
    simp [mulErr,stretch,err,sub_eq_zero]
  simp only [p]
  rw [rectangle g a b x y]
  exact (sub_err _ _).trans (add_le_add (sub_err _ _) (sub_err _ _))

theorem uniform_bound (g : X →+ Bit) (a b : X) :
    mulErr g a b ≤ 4 * mulRate g := by
  have p (x) : mulErr g a b ≤ avg (mulErr g (x+a)) + avg (mulErr g (x+a)) +
      (avg (mulErr g x) + avg (mulErr g x)) := by
    have t (i) : avg (fun y => mulErr g i (y+b)) = avg (mulErr g i) :=
      avg_equiv (Equiv.addRight _) (mulErr g i)
    simpa only [avg_const,avg_add,t] using avg_le (four_corners g a b x)
  have q : avg (fun x => avg (mulErr g (x+a))) = mulRate g :=
    avg_equiv (Equiv.addRight _) (fun i => avg (mulErr g i))
  have s := avg_le p
  simp only [avg_const,avg_add,q] at s
  unfold mulRate at *
  linarith

theorem mul_exact (f : X → Bit) (h : defect f < 1/64) (u : masked f < 1/64) (a b : X) :
    correct f (a*b) = correct f a * correct f b := by
  have s : 6*defect f < 1 := by linarith
  have p : mulErr (correct f) a b ≤ 4 * mulRate (correct f) := uniform_bound (map f s) a b
  by_contra bad
  rw [show mulErr (correct f) a b = 1 from ite_eq_right bad] at p
  linarith [product_avg f s]

end FccHP.Table
