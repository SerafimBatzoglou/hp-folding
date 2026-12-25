module

public import FccHP.Segment
public import FccHP.Clock

/-! Successive markers give constant top height from the first marker's
successor to the second, and constant bottom height from the first marker
to the second marker's predecessor. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {N k : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t r : ℤ}

structure Successive (l u : ℤ → ℤ) (z t : ℤ) : Prop where
  left : Marker l u z
  right : Marker l u t
  lt : z < t
  gap : ∀ r, z < r → r < t → ¬ Marker l u r

theorem const_interval {b : ℤ → ℤ} (ord : z ≤ t)
    (step : ∀ r, z ≤ r → r < t → b (r+1) = b r) : b t = b z := by
  have aux (i : ℕ) (h : z+i ≤ t) : b (z+i) = b z := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,← add_assoc,step (z+i) (by omega) (by omega),ih (by omega)]
  have e := aux (t-z).toNat (by omega)
  rwa [show z+((t-z).toNat : ℤ) = t by omega] at e

namespace Rising
variable (a : f.Rising x d v p q N k l u)

include a in
theorem strip_heights (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t) :
    (∀ r, z < r → r ≤ t → u r = u t) ∧ (∀ r, z ≤ r → r < t → l r = l z) := by
  unfold Deep at mz mt
  constructor
  · intro s lo hi
    symm
    apply const_interval hi
    intro r m n
    rw [(a.pattern (z := r) (by unfold Deep; omega)).1,flag,
      ite_eq_right (h.gap r (by omega) n),sub_zero]
  · intro s lo hi
    apply const_interval lo
    intro r m n
    rw [(a.pattern (z := r) (by unfold Deep; omega)).2,flag,
      ite_eq_right (h.gap (r+1) (by omega) (by omega)),sub_zero]

theorem strip_clocks (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    {j b : ℤ} (mj : Small N j) (mb : Small N b) :
    a.slab.top.clock (a.slab.top.outer t j) - a.slab.top.clock (a.slab.top.base (z+1) b)
        = 2*(t-z)-1 ∧
    a.slab.bottom.clock (a.slab.bottom.outer z j) - a.slab.bottom.clock (a.slab.bottom.base (t-1) b)
        = 2*(t-z)-1 := by
  have ht := a.strip_heights mz mt h
  have ord := h.lt
  have up := ht.1 (z+1) (by omega) (by omega)
  have low := ht.2 (t-1) (by omega) (by omega)
  unfold Deep at mz mt
  rw [a.slab.top.clock_outer (by unfold Small; omega) mj,
    a.slab.top.clock_base (by unfold Small; omega) mb,
    a.slab.bottom.clock_outer (by unfold Small; omega) mj,
    a.slab.bottom.clock_base (by unfold Small; omega) mb]
  change 2*(2*u t+t)+1-2*(2*u (z+1)+(z+1)) = _ ∧
    2*(2*(0-z-l z)+z)+1-2*(2*(0-(t-1)-l (t-1))+(t-1)) = _
  omega

end Rising
end FccHP.Fold
