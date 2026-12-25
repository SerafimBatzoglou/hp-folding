module

public import FccHP.TripleCostColumns

/-! Exactly six choices, three special triples and twelve fillers per clause, retaining all slot repetitions. -/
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

abbrev choices (l : ℕ) := (ClauseCost.pos l).prod Number.bool
abbrev fills (l : ℕ) := (ClauseCost.pos l).prod (Number.bool.prod Number.bool)

variable (p : ClauseCost.Plan src F)

include p in
theorem choice (x : ∀ s, Alt (l s)) (q : Index src (fun s => choices (l s)) x)
    (d : Torus.Side) :
    Value src (fun s => get (F s) d (.inl (x s))) := by
  obtain ⟨a,b⟩ := unpair (fun s => ClauseCost.pos (l s)) (fun _ => Number.bool) x
    (constant _ 2) q
  have c : Code src Number.bool (fun s => (x s).2) := b
  have t := p.after (fun s => (x s).1) a
  refine c.lookup (fun b s => get (F s) d (.inl ((x s).1,b))) ?_
  intro b
  fin_cases d <;> cases b <;> simp only [get_eq,Clause.data,Clause.dest] <;> simp
  all_goals first | exact a | exact t | exact alt (x := fun s => (x s).1) a (constant src _)

include p in
theorem special (x : ∀ s, Occ (l s)) (q : Index src (fun s => ClauseCost.pos (l s)) x)
    (d : Torus.Side) :
    Value src (fun s => get (F s) d (.inr (.inl (x s)))) := by
  have u := outside (x := x) p.count q (d := fun _ => 0) (constant _ 0)
  have w := alt (x := x) (b := fun s => (F s).sign (x s)) q (p.atSlot x q).2
  fin_cases d <;> simp [get_eq,Clause.data] <;> first | exact u | exact w

include p in
theorem fill (x : ∀ s, Occ (l s) × Bool × Bool) (q : Index src (fun s => fills (l s)) x)
    (d : Torus.Side) :
    Value src (fun s => get (F s) d (.inr (.inr (x s)))) := by
  obtain ⟨a,b⟩ := unpair (fun s => ClauseCost.pos (l s))
    (fun _ => Number.bool.prod Number.bool) x (constant _ 4) q
  have c : Code src (Number.bool.prod Number.bool) (fun s => (x s).2) := b
  have u := outside (x := fun s => (x s).1) p.count a (d := fun s => slot (x s).2.1)
    (c.lookup (fun j _ => (slot j.1).val) (fun _ => constant _ _))
  have w := alt (x := fun s => (x s).1) (b := fun s => (x s).2.2) a
    (c.lookup (fun j _ => j.2.toNat) (fun _ => constant _ _))
  fin_cases d <;> simp [get_eq,Clause.data] <;> first | exact u | exact w

end FccHP.TripleCost
