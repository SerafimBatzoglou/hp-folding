module

public import FccHP.ClauseCostRoute

/-! Compute the name and Boolean sign of a literal in either implication from one consistency port. -/
@[expose] public section
namespace FccHP.ClauseCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Clause
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {F : ∀ s, Formula (v s) (l s)}

abbrev ports (l D : ℕ) := ((pos l).prod (Number.fin D)).prod Number.bool

def link (L : Split.Library D) (F : Formula M N) (d : Fin 3)
    (x : Split.Port N D × Bool) := Split.read F (Split.wire L F) d (.inr x)

theorem entries {L : Split.Library D} {f : Data → Data} (u : Fast f) (h : Port.Routes L f)
    (p : Plan src F) (j : ∀ s, Split.Port (l s) D × Bool)
    (v : Index src (fun s => ports (l s) D) j) (d : Fin 3) :
    Value src (fun s => (Split.var (link L (F s) d (j s)).1).val) ∧
    Value src (fun s => (link L (F s) d (j s)).2.toNat) := by
  obtain ⟨e,w⟩ := Program.unpair (fun s => (pos (l s)).prod (Number.fin D))
    (fun _ => Number.bool) j (constant _ 2) v
  obtain ⟨a,b⟩ := Program.unpair (fun s => pos (l s))
    (fun _ => Number.fin D) (fun s => (j s).1) (constant _ D) e
  have z : Code src Number.bool (fun s => (j s).2) := w
  by_cases q : d = 0
  · simp only [link,Split.read,ite_eq_left q]
    exact ⟨a,z.lookup (fun b _ => (!b).toNat) (fun _ => constant _ _)⟩
  simp only [link,Split.read,ite_eq_right q]
  exact ⟨p.wire u h (fun s => (j s).1) a b,
    z.lookup (fun b _ => b.toNat) (fun _ => constant _ _)⟩

end FccHP.ClauseCost
