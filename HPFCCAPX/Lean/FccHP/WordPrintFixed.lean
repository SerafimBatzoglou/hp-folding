module

public import FccHP.HeightCostPackets

/-! For fixed precision each packet is a fixed finite function of two bit vectors. Select its full printed string by reading the bits. -/
@[expose] public section
namespace FccHP.WordPrint
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Seven Alphabet
open Format (Input)
open Column (reindex Read)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {bits : ℕ} {p g d : S → ℕ} {pos : 0 < bits}

theorem literal (src : S → Data) (w : Data) :
    Output src (fun _ => w) := by
  induction w with
  | nil => exact ((constant src 0).word.take (constant _ 0))
  | cons a w ih =>
    exact (Issue.singleton (b := fun _ => a) (constant src _)).append ih

def Digits (src : S → Data) (b : S → Bits N) := ∀ i, Value src (fun s => (b s i).toNat)

theorem choose {x : S → Bits N} (a : Digits src x)
    (w : Bits N → S → Data) (p : ∀ b, Output src (w b)) :
    Output src (fun s => w (x s) s) := by
  induction N with
  | zero =>
    exact (p (fun i => Fin.elim0 i)).congr fun s =>
      congrArg (fun t => w t s) (Subsingleton.elim _ _)
  | succ n ih =>
    have t : Digits src (fun s (j : Fin n) => x s j.succ) := fun _ => a _
    refine CompareCost.select (RuleCost.bool _ (a 0))
      (fun b s => w (Fin.cons b (fun j => x s j.succ)) s) ?_ |>.congr ?_
    · intro b
      exact ih t (fun y => w (Fin.cons b y)) (fun _ => p _)
    intro s
    refine congrArg (fun z => w z s) ?_
    funext i
    cases i using Fin.cases <;> simp

theorem lookup {x y : S → Bits N} (a : Digits src x) (b : Digits src y)
    (w : Bits N → Bits N → Data) :
    Output src (fun s => w (x s) (y s)) :=
  choose a (fun v s => w v (y s)) (fun v => choose b (fun t _ => w v t) (fun _ => literal _ _))

end FccHP.WordPrint
