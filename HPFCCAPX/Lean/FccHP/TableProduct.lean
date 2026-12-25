module

public import FccHP.TableUnit

/-! Controlling the multiplicative defect by testing with a random offset. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {X : Type} [Fintype X] [Ring X]

def probe (f : X → Bit) (x y z : X) := err (f (z+x*y)) (f z + f x*f y)
def masked (f : X → Bit) := avg (fun x => avg (fun y => avg (probe f x y)))
def mulErr (g : X → Bit) (x y : X) := err (g (x*y)) (g x * g y)
def mulRate (g : X → Bit) := avg (fun x => avg (mulErr g x))

theorem product_point (f : X → Bit) (h : 6*defect f < 1) (x y z : X) :
    let d := fun t => err (correct f t) (f t)
    mulErr (correct f) x y ≤ probe f x y z + (d (z+x*y) + d z) + (d x + d y) := by
  let g := correct f
  have a := err_triangle (g (z+x*y)) (f (z+x*y)) (g z + g x * g y)
  have b := err_triangle (g z + g x * g y) (f z + f x*f y) (f (z+x*y))
  have c := binary (· + ·) (g z) (g x*g y) (f z) (f x*f y)
  have e := binary (· * ·) (g x) (g y) (f x) (f y)
  rw [err_comm (g z + g x*g y) (f (z+x*y)),err_comm (f z+f x*f y)] at b
  have t : err (g (z+x*y)) (g z + g x*g y) = mulErr g x y := by
    rw [show g (z+x*y) = g z + g (x*y) from additive f h _ _,same_shift]; rfl
  rw [t] at a
  dsimp only [probe,g] at *
  linarith only [a,b,c,e]

theorem product_avg (f : X → Bit) (h : 6*defect f < 1) :
    mulRate (correct f) ≤ masked f + 8*defect f := by
  let d := fun t => err (correct f t) (f t)
  have p (x y : X) :
      mulErr (correct f) x y ≤ avg (probe f x y) + (avg d + avg d) + (d x + d y) := by
    have s := avg_le (product_point f h x y)
    change avg (fun _ : X => mulErr (correct f) x y) ≤
      avg (fun z => probe f x y z + (d (z+x*y) + d z) + (d x + d y)) at s
    have e : avg (fun z => d (z+x*y)) = avg d := avg_equiv (Equiv.addRight _) d
    simpa only [avg_add,avg_const,e] using s
  have s := avg_le (fun x => avg_le (p x))
  simp only [avg_add,avg_const] at s
  have t : avg d ≤ 2*defect f := distance f
  unfold mulRate masked
  linarith only [t,s]

end FccHP.Table
