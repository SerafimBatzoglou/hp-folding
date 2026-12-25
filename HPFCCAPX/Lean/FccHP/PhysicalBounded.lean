module

public import FccHP.PhysicalLogic

/-! Bounded quantifiers and counting over a computed range. The empty range requires no special input convention. -/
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

variable {H : ∀ s, Fin (n s) → Prop}

structure Rows (src : S → Data) (H : ∀ s, Fin (n s) → Prop) : Prop where
  get : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
    ∀ j : ∀ x, Fin (n (g x)), Value r (fun x => (j x).val) → Holds r (fun x => H (g x) (j x))

theorem Rows.count (p : Rows src H) (a : Value src n) :
    Value src (fun s => ∑ i, mark (H s i)) :=
  tally a (row (fun s i => mark (H s i)) (fun g u j v => p.get g u j v))

theorem positive (f : Fin N → Prop) : 0 < ∑ i, mark (f i) ↔ ∃ i, f i := by
  classical
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ,true_and,mark_eq,flag]
  exact exists_congr fun i => by split <;> simp_all

theorem Rows.exists_ (p : Rows src H) (a : Value src n) :
    Holds src (fun s => ∃ i, H s i) :=
  (holds ((constant _ 0).lt (p.count a))).iff fun _ => positive _

theorem Rows.all (p : Rows src H) (a : Value src n) :
    Holds src (fun s => ∀ i, H s i) := by
  have q : Rows src (fun s i => ¬ H s i) := ⟨fun g u j v => (p.get g u j v).not⟩
  exact (q.exists_ a).not.iff fun _ => by simp

theorem Rows.pull (p : Rows src H) {r : X → Data} (g : X → S)
    (u : Output r (fun x => src (g x))) : Rows r (fun x i => H (g x) i) :=
  ⟨fun y v j k => p.get _ (GateTape.post u y v) j k⟩

theorem Pick.holds {q : S → D} (p : Pick src q) (F : D → S → Prop)
    (h : ∀ d, Holds src (F d)) : Holds src (fun s => F (q s) s) :=
  p.current.value (fun d s => mark (F d s)) (fun d => h d)
end FccHP.Physical
