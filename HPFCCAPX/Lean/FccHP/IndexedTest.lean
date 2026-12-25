module

public import FccHP.ProgramCases

/-! A common output specification for vertex indices and the acceptance of any fixed pair of reports. -/
@[expose] public section
namespace FccHP.Indexed
open Program Motion Mix Normalize Power Compare
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {z : ∀ s, Copy (B s).tests (N s)} {d : S → Fin degree} {t n : ℕ}

abbrev Pair (t : ℕ) := Report Tags Table.Symbol t × Report Tags Table.Symbol t
abbrev Request (t : ℕ) := Bool ⊕ Pair t

def feature {n : ℕ} (A : System n) (e : Tests A.tests n t) : Request t → ℕ
  | .inl b => ((Number.node A.tests n).id
      (Template.endpoints (Compare.network A.src Iterate.binary t) e b)).val
  | .inr r => (Number.bit.id ((Compare.network A.src Iterate.binary t).test e r)).val

def first (m n t : ℕ) : Number (Main m n t) :=
  (((Number.fin (Normalize.count m n)).prod (Number.path (2*t))).prod
    (Number.fin (2*t-1))).prod (Number.fin t)

def trial (t : ℕ) : Number (Trial Tags t) :=
  (Number.fin t).prod ((Number.path (2*t)).prod (Number.fin (2*t-1)))

def second (m n t : ℕ) : Number (Side m n t) :=
  ((Number.fin n).prod (Number.fin (Normalize.reps m n))).prod (trial t)

theorem mainSize (p : Graph src B) (t : ℕ) :
    Value src (fun s => (first (B s).tests (N s) t).size) :=
  ((p.count.mul (constant src (Number.path (2*t)).size)).mul
    (constant src (2*t-1))).mul (constant src t)

theorem fixedMain (p : Graph src B) (v : Value src (fun s => (z s).val))
    (w : Path Tags (2*t)) (j : Power.Length t) (l : Fin t) (k : Request t) :
    Value src (fun s => feature (B s) (.inl (((z s,w),j),l)) k) := by
  rcases k with (_|_)|r
  · exact v
  · exact Motion.point (z := z) p v (Program.fixed src (Number.path (2*t)) w) (j.val+1)
  exact (Motion.powered (z := z) p v w j r).2

end FccHP.Indexed
