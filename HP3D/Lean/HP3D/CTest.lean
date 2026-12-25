module

public import HP3D.Prices

/-! C prices use the two colors, incident marks and one count per
companion edge. No mark degree restriction is used for this inequality. -/
@[expose] public section
namespace HP3D.Check

def block (h a b c : ℕ) := get cTable (64*h+16*a+4*b+c) 270

def fee (row a b c : ℕ) := get row (9*a+3*b+c) 10

def cTest (p q r s : ℕ) :=
  every 3 fun a => every 3 fun b => every 3 fun c =>
  every 3 fun d => every 3 fun e => every 3 fun f =>
  decide (1024 ≤ fee p a b c + fee q a d e + fee r b d f + fee s c e f)

def options (h i : ℕ) := if h = i then 1 else 2

def cCases (h i j k : ℕ) :=
  every (options h i) fun a => every (options h j) fun b => every (options h k) fun c =>
  every (options i j) fun d => every (options i k) fun e => every (options j k) fun f =>
  cTest (block h (i+2*a) (j+2*b) (k+2*c))
    (block i (h+2*a) (j+2*d) (k+2*e))
    (block j (h+2*b) (i+2*d) (k+2*f))
    (block k (h+2*c) (i+2*e) (j+2*f))

set_option maxHeartbeats 24000000 in
theorem c_all :
    every 2 fun h => every 2 fun i => every 2 fun j => every 2 fun k => cCases h i j k := by
  decide +kernel

def cRaw (h i j k x y z : ℕ) := fee (block h i j k) x y z

set_option maxHeartbeats 5000000 in
theorem c_perm :
    every 2 fun h => every 4 fun i => every 4 fun j => every 4 fun k =>
    every 3 fun x => every 3 fun y => every 3 fun z =>
      decide (cRaw h i j k x y z = cRaw h j i k y x z ∧
        cRaw h i j k x y z = cRaw h i k j x z y) := by
  decide +kernel

def priceC (h i j k a b c x y z : ℕ) : ℤ :=
  (cRaw h (i+2*a) (j+2*b) (k+2*c) x y z : ℤ) - 256

theorem c_nonneg {h i j k a b c d e f x y z u v w : ℕ}
    (hh : h < 2) (hi : i < 2) (hj : j < 2) (hk : k < 2)
    (ha : a < options h i) (hb : b < options h j) (hc : c < options h k)
    (hd : d < options i j) (he : e < options i k) (hf : f < options j k)
    (hx : x < 3) (hy : y < 3) (hz : z < 3) (hu : u < 3) (hv : v < 3) (hw : w < 3) :
    0 ≤ priceC h i j k a b c x y z + priceC i h j k a d e x u v +
        priceC j h i k b d f y u w + priceC k h i j c e f z v w := by
  have t := c_all
  simp only [every_spec,cCases,cTest,decide_eq_true_eq] at t
  have r := t h hh i hi j hj k hk a ha b hb c hc d hd e he f hf x hx y hy z hz u hu v hv w hw
  unfold priceC cRaw
  omega

end HP3D.Check
