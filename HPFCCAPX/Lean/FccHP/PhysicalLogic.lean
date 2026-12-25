module

public import FccHP.PhysicalSwitch

/-! Polynomial-time predicates. Use one Boolean indicator independently of the decision procedure supplied in a formula. -/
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

noncomputable def mark (p : Prop) : ℕ := by
  classical
  exact flag p

theorem mark_eq (p : Prop) [Decidable p] : mark p = flag p := by
  unfold mark flag
  split_ifs <;> simp_all

def Holds (src : S → Data) (p : S → Prop) := Value src (fun s => mark (p s))

variable {H J : S → Prop}

theorem holds [DecidablePred H] (h : Value src (fun s => flag (H s))) : Holds src H :=
  h.congr (fun _ => (mark_eq _).symm)

theorem Holds.out (h : Holds src H) [DecidablePred H] :
    Value src (fun s => flag (H s)) :=
  Value.congr h (fun _ => mark_eq _)

theorem Holds.pull (p : Holds src H) {r : X → Data} (g : X → S) (u : Output r (fun x => src (g x))) :
    Holds r (fun x => H (g x)) := reindex p g u

theorem Holds.iff (p : Holds src H) (e : ∀ s, H s ↔ J s) : Holds src J :=
  (funext fun s => propext (e s)) ▸ p

theorem Holds.and (p : Holds src H) (q : Holds src J) :
    Holds src (fun s => H s ∧ J s) := by
  classical
  refine holds ((p.out.mul q.out).congr ?_)
  intro s
  unfold flag
  split_ifs <;> grind

theorem Holds.not (p : Holds src H) : Holds src (fun s => ¬ H s) := by
  classical
  refine holds ((p.out.eq (constant _ 0)).congr ?_)
  intro s
  simp [flag]

theorem Holds.or (p : Holds src H) (q : Holds src J) :
    Holds src (fun s => H s ∨ J s) :=
  (p.not.and q.not).not.iff fun _ => by tauto

theorem Holds.implies (p : Holds src H) (q : Holds src J) :
    Holds src (fun s => H s → J s) :=
  (p.not.or q).iff fun _ => by tauto

theorem Holds.constant (src : S → Data) (p : Prop) : Holds src (fun _ => p) :=
  Program.constant src _
end FccHP.Physical
