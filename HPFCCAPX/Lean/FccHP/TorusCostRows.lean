module

public import FccHP.TorusCostArcs

/-! Index the two types of arcs with exactly the numbering of Torus.number. Fixed positions in the local arrays are hardwired. -/
@[expose] public section
namespace FccHP.TorusCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Torus
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {Z : ∀ s, Scheme (n s) (m s)}

abbrev faces (m : ℕ) := (Number.fin m).prod (Number.fin 315)
abbrev holes (n : ℕ) := (Number.fin 3).prod ((Number.fin n).prod Number.bool)
abbrev order (n m : ℕ) := (faces m).sum (holes n)

theorem numbered (p : TripleCost.Plan src Z) (d : Side) (b : Bool) :
    Family src (fun s => order (n s) (m s)) (fun s x => key b (readArc (Z s) d x)) := by
  apply Column.sum (e := fun s => faces (m s)) (w := fun s => holes (n s))
    (p.triples.mul (constant src 315))
  · apply Column.family
    intro X r g u j w
    obtain ⟨a,c⟩ := unpair (fun x => Number.fin (m (g x))) (fun _ => Number.fin 315)
      j (constant r 315) w
    have v : Code r (Number.fin 315) (fun x => (j x).2) := c
    exact v.lookup (fun k x => key b (inside (Z (g x)) (j x).1 (anchor k) d))
      (fun k => inner (pull p g u) (fun x => (j x).1) a (anchor k) d b)
  apply Column.family
  intro X r g u j w
  have y := pull p g u
  obtain ⟨a,c⟩ := unpair (fun _ => Number.fin 3)
    (fun x => (Number.fin (n (g x))).prod Number.bool)
    j (y.elements.mul (constant r 2)) w
  obtain ⟨e,k⟩ := unpair (fun x => Number.fin (n (g x))) (fun _ => Number.bool)
    (fun x => (j x).2) (constant r 2) c
  have v : Code r (Number.fin 3) (fun x => (j x).1) := a
  have f : Code r Number.bool (fun x => (j x).2.2) := k
  exact v.lookup (fun h x => key b (outside (m (g x)) h (j x).2.1 (j x).2.2 d))
    (fun h => f.lookup (fun z x => key b (outside (m (g x)) h (j x).2.1 z d))
      (fun z => rim y.elements y.triples (fun x => (j x).2.1) e h d z b))

theorem read (p : TripleCost.Plan src Z) (d : Side) (b : Bool) :
    Read src (fun s => count (n s) (m s)) (fun s i => key b (row (Z s) d i)) := by
  let t := fun s => count (n s) (m s)
  obtain ⟨u,q⟩ := Batch.setup src t
  refine (numbered p d b).atRow (fun x : Batch.Items t => x.1) u
    (fun x => (number _ _).symm x.2) ?_
  exact q.congr fun x => congrArg Fin.val ((number _ _).apply_symm_apply x.2).symm

end FccHP.TorusCost
