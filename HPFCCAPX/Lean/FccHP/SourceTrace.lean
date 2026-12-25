module

public import FccHP.SourceWindow

/-! Read every output bit, including blank padding after termination, from a polynomial rectangle. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

variable (D : Device)

def radius (L T : ℕ) := L+2*T

def resultRow (L T : ℕ) (l : Data) :=
  (advance D (radius L T))^[T] (seed D (radius L T) l)

theorem result_exact {l out : Data} {L T : ℕ} (h : MachineOutputsInTime D.M
    (tapeSymbols l) (tapeSymbols out) T) (le : l.length ≤ L) :
    out.length ≤ L+T ∧ ∀ i ≤ L+T,
      (resultRow D L T l (loc (radius L T) i)).2 = out[i]? := by
  have len := machineOutputs_output_length h
  obtain ⟨q,k,kl,p,halt⟩ := h
  have t := run_ok D (radius L T) l T
  rw [exact_run D p halt kl] at t
  refine ⟨len.trans (by omega),?_⟩
  intro i b
  unfold resultRow
  rw [t.2 _ (by unfold radius; omega) (by unfold radius; omega)]
  exact initial_right out i

theorem machine_output {A B : Type} {read : A → Data} {write : B → Data} {f : A → B}
    (tm : TM0ComputableInPolyTime read write f) (x : A) (L : ℕ) (h : (read x).length ≤ L) :
    let T := tm.time.eval L
    (write (f x)).length ≤ L+T ∧ ∀ i ≤ L+T,
      (resultRow tm.toTM0ComputableAux L T (read x) (loc (radius L T) i)).2 =
        (write (f x))[i]? := by
  refine result_exact _ ?_ h
  obtain ⟨q,k,b,p,halt⟩ := tm.outputsFun x
  exact ⟨q,k,b.trans (Machine.increasing _ h),p,halt⟩

end FccHP.Source
