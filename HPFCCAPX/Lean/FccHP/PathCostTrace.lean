module

public import FccHP.PathCostRule

/-! Charge only one state per level. The packet index is unary, the field symbol is binary, and the original source is retained by the trace machine. -/
@[expose] public section
namespace FccHP.PathCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ}

variable {big : Large r}

theorem bound (big : Large r) (x : Node r) (e : x.level ≤ height big N) :
    x.data.length ≤ 2^(2*r)+N+1+(r^8+N*N) := by
  have q := x.addr.isLt.trans_le (HeightCost.packets_bound big e)
  have t := width_upper big N
  rw [pow_two N] at t
  have a : width r x.level ≤ width r (height big N) :=
    Nat.pow_le_pow_left (HeightCost.rate_le _ e) _
  have u : (unaries x.addr.val).length = x.addr.val+1 := Format.length_nat _
  rw [Node.data,List.length_append,u,List.length_ofFn]
  omega

theorem trace (h : Stage big) (p : Value src n) (x : S → Node r)
    (e : ∀ s, (x s).level = height big (n s))
    (w : Output src (fun s => (x s).data)) :
    Output src (fun s => List.ofFn (Node.result (Tape.rule big) (x s))) := by
  have a := HeightCost.heightCost big p
  have y := (((constant src (2^(2*r))).add p).add (constant _ 1)).add
    ((constant src (r^8)).add (p.mul p))
  let path := fun s => Node.walk (Tape.rule big) (x s)
  have v : Output src (fun s => (path s (height big (n s))).data) := by
    refine Stages.run a y (fun s j => (path s j).data) w ?_ ?_
    · intro s k _
      apply bound big
      simp only [path,Node.depth,e,Nat.sub_le]
    intro X r g u j t b
    have z := reindex a g u
    refine descend h (reindex p g u) (z.sub (t.add (constant _ 1))) ?_
      (fun i => path (g i) (j i).val) ?_ b
    · intro i
      have := (j i).isLt
      omega
    intro i
    have := (j i).isLt
    simp only [path,Node.depth,e]
    omega
  exact v.strip.congr fun s => by rw [← e s]; exact Node.done _ _

end FccHP.PathCost
