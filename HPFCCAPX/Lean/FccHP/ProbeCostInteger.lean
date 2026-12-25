module

public import FccHP.ProbeCostCount

/-! Signed quantities as differences of polynomial unary values. Equality uses cross sums, allowing multiple encodings of the same displacement. -/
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

def Signed (src : S → Data) (x : S → ℤ) :=
  ∃ a b, Value src a ∧ Value src b ∧ ∀ s, x s = (a s:ℤ) - b s

variable {x y : S → ℤ}

theorem Signed.add (p : Signed src x) (q : Signed src y) :
    Signed src (fun s => x s + y s) := by
  obtain ⟨a,b,u,v,h⟩ := p
  obtain ⟨c,d,m,n,g⟩ := q
  exact ⟨_,_,u.add m,v.add n,fun s => by simp only [h,g]; omega⟩

theorem Signed.sub (p : Signed src x) (q : Signed src y) :
    Signed src (fun s => x s - y s) := by
  obtain ⟨a,b,u,v,h⟩ := p
  obtain ⟨c,d,m,n,g⟩ := q
  exact ⟨_,_,u.add n,v.add m,fun s => by simp only [h,g]; omega⟩

theorem Signed.eq (p : Signed src x) (q : Signed src y) :
    Value src (fun s => flag (x s = y s)) := by
  obtain ⟨a,b,u,v,h⟩ := p
  obtain ⟨c,d,m,n,g⟩ := q
  refine ((u.add n).eq (v.add m)).congr ?_
  intro s
  rw [h,g]
  unfold flag
  split_ifs <;> omega

theorem Signed.pull (p : Signed src x) {r : X → Data} (g : X → S)
    (h : Output r (fun u => src (g u))) : Signed r (fun u => x (g u)) := by
  obtain ⟨a,b,u,v,e⟩ := p
  exact ⟨_,_,reindex u g h,reindex v g h,fun s => e (g s)⟩
end FccHP.ProbeCost
