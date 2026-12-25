module

public import FccHP.FlatBounds

/-! The complete source encoding from gate blocks, arithmetic pin fields and the baseline. No circuit object is evaluated. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

def pins (d t n m : ℕ) : Data :=
  (List.ofFn fun j : Fin (m+1) => Format.unaries (Layout.pin d t n m j.val)).flatten

def core (idx : Cell D ≃ Fin d) (u : Data) (k L T : ℕ) (mode : Threshold.Mode) :=
  Format.sense.write mode ++ data (schedule idx u k L T) ++ pins d (k+1) (gates k d L T) (L+T)

def generate (idx : Cell D ≃ Fin d) (u : Data) (k L T : ℕ) (mode : Threshold.Mode) (a : Data) :=
  header (k+1) (gates k d L T) (L+T) ++ core idx u k L T mode ++ List.ofFn (Source.pad k a)

variable {P : Source.Problem} (A : Algorithm P) (u : Data)

def time := A.evaluator.time.eval (limit u (A.cap u))

theorem pins_eq :
    let x := A.input u
    Format.unaries (rank x.obj.circuit.out) ++
      (List.ofFn fun i => Format.unaries (rank (x.obj.bits i))).flatten =
      pins A.alphabet x.t x.n x.m := by
  dsimp only
  unfold pins
  rw [List.ofFn_succ,List.flatten_cons]
  apply congrArg₂ List.append
  · exact Layout.accept A u
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  exact Layout.value A u j

theorem exact_core :
    Layout.middle (A.input u) =
      core A.index u (A.cap u) (limit u (A.cap u)) (time A u) P.mode := by
  have e : List.ofFn (entries (A.input u).obj.circuit) =
      schedule A.index u (A.cap u) (limit u (A.cap u)) (time A u) :=
    exact_schedule _ _ _ _ _ le_rfl
  rw [middle,List.append_assoc _ (Format.unaries _) _,pins_eq,e,gates_eq]
  rfl

theorem exact :
    (A.input u).pack = generate A.index u (A.cap u) (limit u (A.cap u)) (time A u)
      P.mode (A.solve u) := by
  rw [Layout.split,exact_core,pre,gates_eq]
  rfl

end FccHP.Flat
