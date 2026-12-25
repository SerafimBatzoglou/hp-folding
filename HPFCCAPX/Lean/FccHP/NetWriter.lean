module

public import FccHP.NetSchedule

/-! The exact circuit description with an independently supplied baseline is computable in polynomial time on binary strings. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {P : Source.Problem} (A : Algorithm P) (C : Context S)

noncomputable def emit (x : Data × Data) :=
  Flat.generate A.index x.1 (A.cap x.1) (limit x.1 (A.cap x.1)) (Flat.time A x.1) P.mode x.2

theorem split (u a : Data) :
    headBits A u ++ Flat.data (Flat.nodes A u) ++ tailBits A u a = emit A (u,a) := by
  obtain ⟨t,n,m⟩ := dimensions A u
  unfold headBits tailBits
  rw [← t,← n,← m,gates_eq]
  simp only [emit,generate,core,List.append_assoc]
  rfl

theorem writer :
    Series.Word C 29 66 (fun s => emit A (C.u s,C.a s)) := by
  have h := (columns A C).data (by decide) (by decide)
  have w := ((head_spec A C).append h (by decide)).append (tail_spec A C) (by decide)
  exact w.congr (fun _ => split A _ _)

theorem machine :
    Nonempty (TM0ComputableInPolyTime Machine.pair id (emit A)) :=
  Series.machine (writer A home) (by decide) (by decide)

theorem correct (u : Data) : emit A (u,A.solve u) = (A.input u).pack :=
  (Flat.exact A u).symm
end FccHP.Net
