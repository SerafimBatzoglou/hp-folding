module

public import SquareFold.Collect

/-! Executable composition of a nonempty sequence of transitions.
The tail is allowed to use only the output rays of the first move.
Labels in the tail refer to the translated time origin. -/
@[expose] public section
namespace SquareFold.Rung
open SquareHP

/-- The two propositions in a mask state when a ray is available.
A producer must supply the promised clearance. -/
structure Rays where
  left : Prop
  right : Prop

def clear : Rays := ⟨True,True⟩
def spent : Rays := ⟨False,False⟩

/-- A single move or a composed stack, including its certified value.
R measures the current inward arc. All prices omit the opening rung. -/
structure Segment (n R : ℤ) (M : ℤ → Prop) (input : Rays) (k : ℕ) where
  d : ℤ
  e : ℤ
  h : ℤ
  x : ℤ
  output : Rays
  layer : Layer d e h x input.left input.right output.left output.right
  room : d+e < R
  parity : d%2 = e%2
  price : layer.Pays n R M k

variable {n R : ℤ} {M : ℤ → Prop} {r : Rays} {k l : ℕ}

namespace Segment

def inner (p : Segment n R M r k) := R-p.d-p.e

theorem inner_pos (p : Segment n R M r k) : 0 < p.inner := by
  have := p.room
  unfold inner
  omega

theorem inner_lt (p : Segment n R M r k) : p.inner < R := by
  have := p.layer.left.span
  have := p.layer.right.span
  unfold inner
  omega

theorem inner_odd (p : Segment n R M r k) (h : R%2=1) : p.inner%2=1 := by
  have := p.parity
  unfold inner
  omega

def remap (p : Segment n R M r k) (i : ℤ) : Prop := M (p.d+i)

def compose (p : Segment n R M r k) (q : Segment n p.inner p.remap p.output l) :
    Segment n R M r (k+l) where
  d := p.d+q.d
  e := p.e+q.e
  h := p.h+q.h
  x := p.x+q.x
  output := q.output
  layer := p.layer.stack q.layer
  room := by have := q.room; unfold inner at this; omega
  parity := by have := p.parity; have := q.parity; omega
  price := p.layer.pays_stack q.layer (by have := q.room; unfold inner at this; omega)
    p.price q.price

/-- Close the caps and draw the original word. In particular no input
parameter of the function depends on a competing walk. -/
def result (p : Segment n R M r k) (w : Word) (s : ℤ) (hn : (w.length:ℤ) ≤ n)
    (hs : 0 ≤ s) (hs' : s < n) (ha : R < n) (oa : (n-R)%2=1) (oc : R%2=1) : Fold w :=
  p.layer.toFold w s (a := n-R) (by omega) p.inner_pos oa (p.inner_odd oc)
    (by unfold inner; omega) hs (by unfold inner; omega)

theorem collect {w : Word} {s : ℤ} (t : Finset (Idx w))
    (p : Segment n R (Present t n s) r k) (hn : (w.length:ℤ) ≤ n)
    (hs : 0 ≤ s) (hs' : s < n) (ha : R < n) (oa : (n-R)%2=1) (oc : R%2=1)
    (l : Present t n s 0) (u : Present t n s R) :
    k + Layer.point (n-R) ≤ paid (p.result w s hn hs hs' ha oa oc) t := by
  have er : p.d+p.inner+p.e=R := by unfold inner; omega
  have en : p.d+p.inner+p.e+(n-R)=n := by omega
  unfold result
  apply p.layer.paid_closed t
  · rwa [en]
  · rwa [en,er]
  · rw [en,er]
    exact p.price

end Segment

/-- The size and price of a schedule are ordinary data. A recursive
compiler can only use the next pair of labels after both advances. -/
inductive Schedule (n : ℤ) : (R : ℤ) → (ℤ → Prop) → Rays → ℕ → Type where
  | last {R : ℤ} {M : ℤ → Prop} {r : Rays} {k : ℕ} (p : Segment n R M r k) : Schedule n R M r k
  | more {R : ℤ} {M : ℤ → Prop} {r : Rays} {k l : ℕ} (p : Segment n R M r k)
      (q : Schedule n p.inner p.remap p.output l) : Schedule n R M r (k+l)

namespace Schedule

def compile {R : ℤ} {M : ℤ → Prop} {r : Rays} {k : ℕ}
    (a : Schedule n R M r k) : Segment n R M r k :=
  match a with
  | last p => p
  | more p q => p.compose (compile q)

/-- Final score theorem for every legal nonempty schedule. -/
theorem realizes {w : Word} {s : ℤ} (t : Finset (Idx w)) (sub : t ⊆ hs w)
    (p : Schedule n R (Present t n s) r k) (hn : (w.length:ℤ) ≤ n)
    (hs : 0 ≤ s) (hs' : s < n) (ha : R < n) (oa : (n-R)%2=1) (oc : R%2=1)
    (l : Present t n s 0) (u : Present t n s R) :
    k + Layer.point (n-R) ≤ (p.compile.result w s hn hs hs' ha oa oc).score :=
  (p.compile.collect t hn hs hs' ha oa oc l u).trans (restore _ sub)

end Schedule
end SquareFold.Rung
