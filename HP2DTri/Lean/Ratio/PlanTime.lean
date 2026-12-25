module
public import Ratio.Render

/-! Fixed plans can be emitted for arbitrary expansions and tails. -/
@[expose] public section
namespace Ratio.Cost
open Machine.Stack

variable {U V A : Type} {x : U → Bits} {y : V → Bits} {s : U → List ℕ} {l r n : U → ℕ}
  {a : U → A} [Fintype A]

theorem Parsed.via (h : Parsed x l s r) (g : V → U) (src : Writes y (fun v => x (g v))) :
    Parsed y (fun v => l (g v)) (fun v => s (g v)) (fun v => r (g v)) :=
  ⟨h.first.via g src,h.gaps.via g src,h.last.via g src⟩

theorem Parsed.reverse (h : Parsed x l s r) : Parsed x r (fun u => (s u).reverse) l :=
  ⟨h.last,h.gaps.reverse,h.first⟩

theorem Named.moves (h : Named x a) (k : Num x n) (f : A → Move) :
    Emit x (fun u => (f (a u)).steps (n u)) := by
  intro e
  apply h.cases
  intro t
  have j := k.via (Subtype.val (p := fun u => a u = t)) (Writes.input _)
  exact (Emit.move j (f t) e).congr fun u => by dsimp; rw [u.property]

theorem Named.tail (h : Named x a) (k : Num x n) (f : A → Site) :
    Emit x (fun u => List.replicate (n u) (f (a u))) := by
  intro e
  apply h.cases
  intro t
  have j := k.via (Subtype.val (p := fun u => a u = t)) (Writes.input _)
  exact (Emit.repeated j (f t) e).congr fun u => by dsimp; rw [u.property]

theorem Gaps.fixed (h : Gaps x s) (ms : List Move) :
    Emit x (fun u => middle ms (s u)) := by
  induction ms generalizing s with
  | nil => exact Emit.fixed _ []
  | cons m ms ih =>
    have head := Emit.move (h.get id (Writes.input _) (Num.lit _ 0)) m
    have tail := ih (h.drop (Num.lit _ 1))
    intro e
    apply Fast.congr ((h.len.eq (.lit _ 0)).branch (Writes.fixed _ []) ((head.append tail) e))
    intro u
    dsimp only [id]
    cases s u <;> simp [request,middle,List.zipWith]

theorem Parsed.fixed (h : Parsed x l s r) (b : Plan) :
    Emit x (fun u => delta (b.render (l u) (s u) (r u))) :=
  ((Emit.repeated h.first (-b.first)).append
    ((h.gaps.fixed b.moves).append (Emit.repeated h.last b.last))).congr
      fun _ => (delta_plan _ _ _ _).symm

end Ratio.Cost
