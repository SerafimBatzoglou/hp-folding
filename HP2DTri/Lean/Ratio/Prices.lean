module
public import Ratio.Network
public import Ratio.Rate

/-! Encode an entire family of profile tags and prices at once.
Padding is permitted only when it satisfies the same obligations. -/
@[expose] public section
namespace Ratio.Lanes

structure Wiring where
  size : ℕ
  tags : ℕ
  net : Flag → Net

namespace Wiring
variable (W : Wiring)

def pos (i : Fin W.size) := !(Nat.beq (get W.tags i.val) 0)

def fee : Flag → ℕ
  | .zero => choose W.tags (fill W.size 20) (fill W.size 15)
  | .short => fill W.size 20
  | .long => fill W.size 15

structure Valid : Prop where
  nonempty : 0 < W.size
  base : get W.tags 0 = 1023
  uniform : solid W.size W.tags
  checked : ∀ k, network W.size (W.net k)
  labels : ∀ k, route (W.net k) W.tags = if tag [k] then fill W.size 1023 else 0

variable {W}

def Valid.baseIx (v : W.Valid) : Fin W.size := ⟨0,v.nonempty⟩

def Valid.next (v : W.Valid) (k : Flag) := index (v.checked k)

theorem Valid.start (v : W.Valid) : W.pos v.baseIx = true := by
  simp [pos,baseIx,v.base]
  rfl

theorem Valid.label (v : W.Valid) (k : Flag) (x : Fin W.size) :
    W.pos (v.next k x) = tag [k] := by
  rw [pos,next,← lookup,v.labels]
  split
  · next h => rw [get_fill (by decide) _ _ x.isLt,h]; rfl
  · next h => simp [get,h]

theorem Valid.cost (v : W.Valid) (k : Flag) (x : Fin W.size) :
    (get (W.fee k) x.val : ℤ) = 5 * price k (W.pos x) := by
  cases k with
  | zero =>
    rw [fee,get_choose v.uniform _ _ _ x.isLt,get_fill (by decide) _ _ x.isLt,
      get_fill (by decide) _ _ x.isLt]
    rcases solid_bit v.uniform _ x.isLt with h|h <;> simp [pos,h,price]
  | short => rw [fee,get_fill (by decide) _ _ x.isLt]; rfl
  | long => rw [fee,get_fill (by decide) _ _ x.isLt]; rfl

theorem Valid.le (v : W.Valid) (k : Flag) : Bounded W.size (W.fee k) 20 := by
  intro i hi
  have cost := v.cost k ⟨i,hi⟩
  have cap : ∀ p, price k p ≤ 4 := by intro p; cases k <;> cases p <;> decide
  have := cap (W.pos ⟨i,hi⟩)
  dsimp only at cost
  omega

def due (W : Wiring) (x : ℕ) (k : Flag) := route (W.net k) x + W.fee k

theorem Valid.total (v : W.Valid) {x : ℕ} (b : Bounded W.size x 255)
    (k : Flag) (i : Fin W.size) :
    (get (W.due x k) i.val : ℤ) =
      get x (v.next k i).val + 5 * price k (W.pos i) := by
  rw [due,get_add (n := W.size) _ _ i.isLt,lookup (v.checked k) _ i,
      Int.natCast_add,v.cost k i]
  · rfl
  intro j hj
  have := routed_bound (v.checked k) b j hj
  have := v.le k j hj
  omega

theorem Valid.due_bound (v : W.Valid) {x : ℕ} (b : Bounded W.size x 255)
    (k : Flag) : Bounded W.size (W.due x k) 511 := by
  intro j hj
  have h := v.total b k ⟨j,hj⟩
  have e := v.cost k ⟨j,hj⟩
  have := b _ (v.next k ⟨j,hj⟩).isLt
  have := v.le k _ hj
  dsimp only at h e
  omega

end Wiring
end Ratio.Lanes
