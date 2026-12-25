module

public import FccHP.PolyCostFold

/-! Polynomial multiplication, modular reduction and evaluation use the same bounded suffix traversal. -/
@[expose] public section
namespace FccHP.PolyCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower
open FieldTable (Ops idOf Element)
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}
variable {x y : ∀ s, (L s).F} {u v : ∀ s, List (L s).F}

theorem boundCost (p : Ops src L) (q : Value src m) :
    Value src (fun s => bound (m s) (FieldTable.size (k s))) :=
  (q.add (constant _ 1)).add (q.mul p.card)

theorem productSize {E : Type} [Field E] (x y : List E) :
    (Tape.product x y).length ≤ x.length + y.length := by
  induction y with
  | nil => simp [Tape.product]
  | cons y ys ih =>
    rw [Tape.product,sumLength,Tape.scale,List.length_map,List.length_cons,List.length_cons]
    omega

theorem product (p : Ops src L) (a : Vec src L u) (b : Vec src L v) :
    Vec src L (fun s => Tape.product (u s) (v s)) := by
  refine fold b (boundCost p (a.parts.1.add b.parts.1))
    (fun s t => data (L s) (Tape.product (u s) t)) (empty _ L) ?_ ?_
  · intro s t h
    exact dataSize _ _ ((productSize _ _).trans (Nat.add_le_add_left h _))
  intro X z g w x d y c
  have f := p.pull g w
  exact add f (scale f d (a.pull g w))
    (cons f.zero (u := fun t => Tape.product (u (g t)) (y t)) c)

theorem reduce (p : Ops src L) (q : Value src n) (a : Vec src L u) (b : Vec src L v) :
    Vec src L (fun s => Tape.reduce (n s) (u s) (v s)) := by
  refine fold b (boundCost p q) (fun s t => data (L s) (Tape.reduce (n s) (u s) t))
    (empty _ L) (fun _ _ _ => dataSize _ _ (Tape.reduced_size _ _ _)) ?_
  intro X z g w x d y c
  exact trim (p.pull g w) (reindex q g w) (a.pull g w)
    (cons d (u := fun t => Tape.reduce (n (g t)) (u (g t)) (y t)) c)

theorem value (p : Ops src L) (a : Element src L x) (b : Vec src L v) :
    Element src L (fun s => Tape.value (x s) (v s)) := by
  refine fold b p.card (fun s t => unaries (idOf (L s) (Tape.value (x s) t)))
    p.zero ?_ ?_
  · intro s t _
    exact (Format.length_nat _).le.trans (((L s).number.symm (Tape.value (x s) t)).isLt)
  intro X z g w y d v c
  have f := p.pull g w
  exact f.add d (f.mul (x := fun t => Tape.value (x (g t)) (v t)) c (pull a g w))

end FccHP.PolyCost
