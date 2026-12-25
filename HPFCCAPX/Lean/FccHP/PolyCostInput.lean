module

public import FccHP.PolyCostModulus

/-! Lift the parent symbol bits into the coefficient list over the actual tower field. Its length is the parent width. -/
@[expose] public section
namespace FccHP.PolyCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower
open FieldTable (Ops idOf Element)
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}
variable {x y : ∀ s, (L s).F} {u v : ∀ s, List (L s).F}

theorem ofFn (a : Value src m) (f : ∀ s, Fin (m s) → (L s).F)
    (h : ∀ {X : Type} {z : X → Data} (g : X → S), Output z (fun t => src (g t)) →
      ∀ j : ∀ t, Fin (m (g t)), Value z (fun t => (j t).val) →
      Element z (fun t => L (g t)) (fun t => f (g t) (j t))) :
    Vec src L (fun s => List.ofFn (f s)) := by
  refine Output.append (a.congr (j := fun s => (List.ofFn (f s)).length)
    fun _ => List.length_ofFn.symm) ?_
  simp only [body,List.flatMap_def,List.map_ofFn]
  exact WordPrint.each a (fun s j => unaries (idOf (L s) (f s j))) (fun g u j e => h g u j e)

variable {w : ∀ s, Seven.Bits (m s)}

theorem initial (p : Ops src L) (a : Value src m)
    (h : Output src (fun s => List.ofFn (w s))) :
    Vec src L (fun s => List.ofFn (fun i => if w s i then 1 else 0)) := by
  apply ofFn a
  intro X z g u j e
  have q := p.pull g u
  have v := (GateTape.atBit (GateTape.post h g u) e).congr
    (j := fun t => (w (g t) (j t)).toNat) (fun _ => Scan.read_cell _ _)
  exact ((v.eq (constant z 1)).choose q.one q.zero).congr fun t => by
    dsimp only
    cases w (g t) (j t) <;> rfl

end FccHP.PolyCost
