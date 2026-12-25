module

public import HP3D.CompactVectorRoute

/-! One history-dependent streak bit and a checked decision tree on the underlying quotient. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Vector
open HP3D.Wide

def signed (k b x i : ℕ) : ℤ := (digit k x i : ℤ) - b

def priced (k n : ℕ) (d : Matrix) (t : Route) (v : Tensor.Form) (j : ArcId) :=
  let y := route k n d j full t
  if bit 8 j then (Tensor.stack k 1 v n).plus y else y

def trial (k n : ℕ) (d : Matrix) (t : Route) (v : Tensor.Form) (w : Witness) (j : ArcId) :=
  let a := potential k n (w (src j).val)
  let b := potential k n (w (dst j).val)
  (((priced k n d t v j).plus a).minus b).check k n

def fast (k n : ℕ) (d : Matrix) (t : Route) (v : Tensor.Form) (w : Witness) :=
  (List.range 2621).all fun i => if h : i < 2621 then trial k n d t v w ⟨i,h⟩ else false

theorem fast_sound {k n : ℕ} {d : Matrix} {t : Route} {v : Tensor.Form} {w : Witness}
    (s : covers (labels d) full t) (a : fast k n d t v w)
    {p : ArcId → ℝ} (h : Flow p) {i : ℕ} (hi : i < n) :
    0 ≤ amount (col p) i ((8,v)::d) := by
  rw [mean,← h.balance (fun u => (entry k n (w u.val) i:ℝ))]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (h.nonneg j)
  have u : trial k n d t v w j := by
    obtain ⟨l,b⟩ := j
    have q := List.all_eq_true.mp a l (List.mem_range.mpr b)
    rw [dite_eq_left b] at q
    exact q
  have eq : Represents k n (priced k n d t v j) (fun i => cost j i ((8,v)::d)) := by
    simp only [priced,cost]
    split
    · exact (Tensor.stacked k 1 v n).first.plus (routed j s)
    simpa only [zero_add] using (routed (k:=k) (n:=n) j s)
  have b := ((eq.plus (valid k n (w (src j).val))).minus
    (valid k n (w (dst j).val))).result u i hi
  have c : entry k n (w (dst j).val) i - entry k n (w (src j).val) i ≤ cost j i ((8,v)::d) :=
    by linarith only [b]
  exact_mod_cast c
end Vector

end
end HP3D.Profile.Compact
