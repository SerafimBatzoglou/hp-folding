module

public import FccHP.PowerCut

/-! An explicit tie-breaking order for plurality. The length is sampled before the port word. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

structure Menu (A : Type) where
  seed : A
  order : List A
  complete : ∀ i, i ∈ order

namespace Menu

def scan (score : A → ℚ) (defaultValue : A) : List A → A
  | [] => defaultValue
  | i :: l =>
    let best := scan score defaultValue l
    if score best ≤ score i then i else best

def pick (m : Menu A) (score : A → ℚ) := scan score m.seed m.order

theorem wins (m : Menu A) (score : A → ℚ) (i : A) :
    score i ≤ score (m.pick score) := by
  suffices h : ∀ l, i ∈ l → score i ≤ score (scan score m.seed l) from h _ (m.complete i)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.mem_cons,scan]
    rintro (rfl|h)
    · split <;> linarith
    split <;> linarith [ih h]

theorem large [Fintype A] (m : Menu A) (score : A → ℚ) :
    ∑ i, score i ≤ Fintype.card A * score (m.pick score) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => m.wins score i)

end Menu

theorem avg_sum {U V : Type} [Fintype U] [Fintype V] (g : U → V → ℚ) :
    avg (fun u => ∑ v, g u v) = ∑ v, avg (fun u => g u v) :=
  Finset.expect_sum_comm _ _ _

theorem sum_avg {U V : Type} [Fintype U] [Fintype V] (g : U → V → ℚ) :
    ∑ u, avg (g u) = avg (fun v => ∑ u, g u v) :=
  (avg_sum (fun v u => g u v)).symm

abbrev Report (I A : Type) (t : ℕ) := (a : Fin t) → Path I a.val → A

variable (P : Equiv.Perm (X × I)) (R : X → Report I A t)

def truth (f : X → A) (x : X) : Report I A t :=
  fun a p => f (trip P a.val (x,p)).1

def vote (x : X) (a : Fin t) (p : Path I a.val) :=
  let w := trip P a.val (x,p)
  R w.1 a w.2

theorem vote_truth (rev : Function.Involutive P) (f : X → A) (x : X) (a : Fin t)
    (p : Path I a.val) : vote P (truth P f) x a p = f x := by
  unfold vote truth
  simp [undo P rev a.val _]

end FccHP.Power
