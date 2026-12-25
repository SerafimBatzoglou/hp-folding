module

public import FccHP.PhysicalStart

/-! Moving a packet origin by d shifts every marker and tip by d without changing the order of the port list. -/
@[expose] public section
namespace FccHP.Physical
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet ProbeCost
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

def shift (d : ℕ) (v : ℕ × ℕ) := (d+v.1,d+v.2)

theorem shifted (L : Alphabet N M K) (t : Tag N) (d o : ℕ) (xs : List (Tag N)) :
    L.ports t (d+o) xs = (L.ports t o xs).map (shift d) := by
  induction xs generalizing o with
  | nil => rfl
  | cons a xs ih =>
    have e : d + (o + L.visitSize a) - 1 = d + (o + L.visitSize a - 1) := by
      unfold Alphabet.visitSize
      omega
    simp only [Alphabet.ports,add_assoc,ih,e]
    split_ifs <;> simp [shift]

theorem ports (L : Alphabet N M K) (t : Tag N) (o : ℕ) (xs : List (Tag N)) :
    L.ports t o xs = (L.ports t 0 xs).map (shift o) := by
  simpa only [Nat.add_zero] using shifted L t o 0 xs

theorem pathPull {x : S → ℕ → Site} (a : Path src x) {r : X → Data} (g : X → S)
    (u : Output r (fun s => src (g s))) : Path r (fun t => x (g t)) :=
  ⟨fun y b => a.get _ (GateTape.post u y b)⟩
end FccHP.Physical
