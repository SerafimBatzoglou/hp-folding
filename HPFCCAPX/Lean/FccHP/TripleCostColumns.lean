module

public import FccHP.ClauseCostCycle

/-! Use three indexed columns of element addresses for a three-dimensional matching instance. -/
@[expose] public section
namespace FccHP.TripleCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Clause
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {F : ∀ s, Formula (v s) (l s)}

structure Plan (src : S → Data) (M : ∀ s, Torus.Scheme (n s) (m s)) : Prop where
  elements : Value src n
  triples : Value src m
  column : ∀ d, Read src m (fun s i => (M s i d).val)

variable {x : ∀ s, Occ (l s)} {b : S → Bool}

theorem alt (a : Value src (fun s => (Split.var (x s)).val))
    (q : Value src (fun s => (b s).toNat)) :
    Value src (fun s => (Clause.alt (l s) (x s,b s)).val) :=
  (q.add ((constant src 2).mul a)).congr fun s => by
    change (b s).toNat + 2 * _ = (finTwoEquiv.symm (b s)).val + 2 * _
    cases b s <;> rfl

theorem inside (a : Value src (fun s => (Split.var (x s)).val)) :
    Value src (fun s => (Clause.pair (l s) (.inl (x s))).val) := a

theorem outside (r : Value src l) (a : Value src (fun s => (Split.var (x s)).val))
    {d : S → Fin 3} (v : Value src (fun s => (d s).val)) :
    Value src (fun s => (Clause.pair (l s) (.inr ((x s).1,d s))).val) := by
  obtain ⟨w,_⟩ := unpair (fun s => Number.fin (l s)) (fun _ => Number.fin 3) x
    (constant src 3) a
  exact (r.mul (constant src 3)).add (v.add ((constant src 3).mul w))

def get (F : Formula M N) (d : Torus.Side) (r : Row N) :=
  (scheme F (Clause.index N r) d).val

theorem get_eq (F : Formula M N) (d : Torus.Side) (r : Row N) :
    get F d r = if d = 0 then (Clause.pair N (Clause.data F r).1).val
      else if d = 1 then (Clause.pair N (Clause.data F r).2.1).val
      else (Clause.alt N (Clause.data F r).2.2).val := by
  simp only [get,scheme,Equiv.symm_apply_apply]
  split_ifs <;> rfl

end FccHP.TripleCost
