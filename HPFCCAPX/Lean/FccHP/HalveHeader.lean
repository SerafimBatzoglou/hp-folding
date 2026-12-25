module

public import FccHP.HalveMachine

/-! Extract the third unary field, the number of graph tests. Then attach the exact round budget while retaining the full binary graph. -/
@[expose] public section
namespace FccHP.Halve
open Orbit Series Scan NPComplete.CookLevin
open Format (Data unaries)
variable {n m k i : ℕ}

open GraphTape

def headField (a : Data) := unaries (Keep.cut a - 1)

def third (a : Data) := headField (Keep.strip (Keep.strip a))

theorem projection : Nonempty (TM0ComputableInPolyTime id id third) := by
  obtain ⟨s⟩ := Series.compile (F := fun x => Keep.strip x.2)
    (Keep.strip_word home) (by decide) (by decide)
  have h := Series.unary ((Keep.counter home).sub (const home 1)) (by decide)
  obtain ⟨f⟩ := Series.compile (F := fun x => headField x.2) h (by decide) (by decide)
  exact ⟨(s.unary.comp s.unary).comp f.unary⟩

def count (a : Data) := result (third a)

theorem extract {N : ℕ} (B : Iterate.System N) : third (encode B) = unaries B.tests := by
  have h (k : ℕ) : Format.unary.write k = unaries k := rfl
  simp [third,encode,h,Keep.strip_ok,headField,Keep.cut_eq]

theorem count_eq {N : ℕ} (B : Iterate.System N) :
    count (encode B) = unaries (Nat.clog 2 B.tests) := by
  rw [count,extract,result,val,show (unaries B.tests).length = B.tests+1 from Format.length_nat _,
    Nat.add_sub_cancel]

def attach (a : Data) := pairBits (count a) a

theorem start : Nonempty (TM0ComputableInPolyTime id id attach) := by
  obtain ⟨p⟩ := projection
  obtain ⟨q⟩ := machine
  obtain ⟨w⟩ := Keep.both (p.comp q) (idComputableInPolyTime (id : Data → Data))
  exact ⟨Keep.retype w id (fun _ => rfl) (fun _ => rfl)⟩

theorem attach_eq (s : Seed) : attach (encode s.initial) = s.start := by
  rw [attach,count_eq]
  rfl
end FccHP.Halve
