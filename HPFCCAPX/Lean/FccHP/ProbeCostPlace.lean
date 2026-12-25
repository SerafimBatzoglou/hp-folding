module

public import FccHP.ProbeCostInteger

/-! Integer triples implement the exact prediction and site tests without truncation. -/
@[expose] public section
namespace FccHP.ProbeCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

def Place (src : S → Data) (x : S → Site) :=
  Signed src (fun s => (x s).1) ∧ Signed src (fun s => (x s).2.1) ∧
    Signed src (fun s => (x s).2.2)

variable {x y : S → Site}

theorem Place.add (p : Place src x) (q : Place src y) :
    Place src (fun s => x s + y s) :=
  ⟨p.1.add q.1,p.2.1.add q.2.1,p.2.2.add q.2.2⟩

theorem Place.sub (p : Place src x) (q : Place src y) :
    Place src (fun s => x s - y s) :=
  ⟨p.1.sub q.1,p.2.1.sub q.2.1,p.2.2.sub q.2.2⟩

theorem Place.pull (p : Place src x) {r : X → Data} (g : X → S)
    (h : Output r (fun u => src (g u))) : Place r (fun u => x (g u)) :=
  ⟨p.1.pull g h,p.2.1.pull g h,p.2.2.pull g h⟩

theorem Place.congr (p : Place src x) (e : ∀ s, x s = y s) : Place src y :=
  (funext e) ▸ p

theorem Place.eq (p : Place src x) (q : Place src y) :
    Value src (fun s => flag (x s = y s)) := by
  refine (((p.1.eq q.1).mul (p.2.1.eq q.2.1)).mul (p.2.2.eq q.2.2)).congr ?_
  intro s
  simp only [Prod.ext_iff,flag]
  split_ifs <;> grind

theorem place (c : S → Counts) (p : ∀ d, Value src (fun s => c s d)) :
    Place src (fun s => site (c s)) :=
  ⟨⟨_,_,p 0,p 1,fun _ => rfl⟩,⟨_,_,p 2,p 3,fun _ => rfl⟩,⟨_,_,p 4,p 5,fun _ => rfl⟩⟩
end FccHP.ProbeCost
