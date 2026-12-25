module

public import FccHP.PhysicalPredict

/-! Decide whether a specific side packet contains the site predicted by a specific central packet. -/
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

variable {D₀ : ∀ s, Family bits (p s) (g s)}
variable {x : S → ℕ → Site} {y : S → Site}
open Family (gap)
variable {i₀ : ∀ s, Inner (g s) (p s)} {j₀ : ∀ s, Side (g s) (p s)}

def projected (D : Family bits N M) (u : 0 < bits) (x : ℕ → Site) (i : Inner M N) (t : Test) :=
  let s := cut (⟨0,u⟩ : Fin bits) t
  let o := D.middle.startAt u (D.centerStart u) (gap bits N M) i
  Fold.predict x (seven bits u) (calendar bits u s) (calendar bits u (s+1)).flip
    o (packet u (D.centerRole i.1 i.2))

def hitTest (D : Family bits N M) (u : 0 < bits) (x : ℕ → Site)
    (i : Inner M N) (t : Test) (j : Side M N) :=
  ∃ w, projected D u x i t = some w ∧ D.sides.contains u 0 (gap bits N M)
    (calendar bits u (cut (⟨0,u⟩ : Fin bits) t)) x w j = true

theorem matchCost (a : Roster src D₀) (u : 0 < bits) (z : Path src x)
    (b : Value src (fun s => (i₀ s).1.val)) (c : Value src (fun s => (i₀ s).2.val))
    (e : Value src (fun s => (j₀ s).1.val)) (f : Value src (fun s => (j₀ s).2.val))
    (t : Test) : Holds src (fun s => hitTest (D₀ s) u (x s) (i₀ s) t (j₀ s)) := by
  let q := cut (⟨0,u⟩ : Fin bits) t
  let L := seven bits u
  let T := calendar bits u q
  let H := fun s w => (D₀ s).sides.contains u 0 (gap bits (p s) (g s)) T (x s) w (j₀ s) = true
  have m := a.middle.get id (input src) (fun s => (i₀ s).1) b (fun s => (i₀ s).2) c
  have n := a.sides.get id (input src) (fun s => (j₀ s).1) e (fun s => (j₀ s).2) f
  refine siteTest z (a.addr u i₀ b c) H ?_ L T (calendar bits u (q+1)).flip (m.map (packet u))
  intro y l
  exact contains z (a.sideAddr u j₀ e f) l (L := L) T _ (n.map (packet u))
end FccHP.Physical
