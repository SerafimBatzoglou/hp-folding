module

public import CubicHP.StackTowerEncoding

/-! Serialize a quadratic product, generator and inverse in Mathlib's real and imaginary coordinates. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open Tower QuadraticAlgebra
open scoped Tower.Chart
variable {F : Type} [Field F] {n d : ℕ} {T : Chart F n} {enc : F → Tape}

theorem pairGen (p : 0 < n) (e : Encodes d T.x (pack T enc)) (a : Next T.x) :
    pack (T.double p) enc (root T.x * a) = shift (d+1) (pack (T.double p) enc a) := by
  obtain ⟨l,r⟩ := parts d _ (pack T enc a.im) (e.size a.re)
  rw [gen,halves,halves,shift,l,r]
  change _ ++ pack T enc (a.re + T.x * a.im) = _
  rw [e.add,e.generator]

theorem pairInverse (p : 0 < n) (e : Encodes d T.x (pack T enc)) (a : Next T.x) :
    pack (T.double p) enc ((root T.x)⁻¹ * a) = unshift (d+1) (pack (T.double p) enc a) := by
  obtain ⟨l,r⟩ := parts d _ (pack T enc a.im) (e.size a.re)
  rw [inv,halves,halves,unshift,l,r]
  change pack T enc (a.im + T.x * a.re) ++ _ = _
  rw [e.add,e.generator]

theorem product_bind (d : ℕ) (a b c f : Tape) (sa : a.length = 2^d) (sc : c.length = 2^d) :
    times (d+1) (a++b) (c++f) =
      plus (times d a c) (times d b f) ++
        plus (plus (times d a f) (times d b c)) (shift d (times d b f)) := by
  obtain ⟨l,r⟩ := parts d a b sa
  obtain ⟨t,u⟩ := parts d c f sc
  rw [times,join]
  change plus (times d (lo d (a++b)) (lo d (c++f))) (times d (hi d (a++b)) (hi d (c++f))) ++
    plus (plus (times d (lo d (a++b)) (hi d (c++f))) (times d (hi d (a++b)) (lo d (c++f))))
      (shift d (times d (hi d (a++b)) (hi d (c++f)))) = _
  rw [l,r,t,u]

theorem pairMul (p : 0 < n) (e : Encodes d T.x (pack T enc)) (a b : Next T.x) :
    pack (T.double p) enc (a*b) = times (d+1) (pack (T.double p) enc a) (pack (T.double p) enc b) := by
  rw [halves,halves,halves,product_bind _ _ _ _ _ (e.size a.re) (e.size b.re),
    re_mul,im_mul,one_mul,mul_assoc T.x,e.add,e.add,e.add,e.generator]
  simp only [e.mul]

theorem doubleLaw (p : 0 < n) (e : Encodes d T.x (pack T enc)) :
    Encodes (d+1) (T.double p).x (pack (T.double p) enc) := by
  refine ⟨pairSize p e,?_,?_,pairAdd p e,pairGen p e,pairInverse p e,pairMul p e⟩
  · change pack (T.double p) enc (0 : Next T.x) = _
    rw [halves,re_zero,im_zero,e.zero,split_zero]
  · change pack (T.double p) enc (1 : Next T.x) = _
    rw [halves,re_one,im_one,e.one,e.zero,split_unit]

end CubicHP.Machine.Stack.BinaryTower
