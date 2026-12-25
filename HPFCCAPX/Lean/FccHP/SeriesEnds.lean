module

public import FccHP.SeriesPrefix

/-! Two actual raw-string machines for the description before and after its three gate columns. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

variable {P : Source.Problem} (A : Source.Algorithm P)

noncomputable def headBits (A : Source.Algorithm P) (u : Data) : Data :=
  Layout.header ((A.length+1).eval u.length) ((Layout.gatePoly A).eval u.length)
    ((A.L+A.T).eval u.length) ++ Format.sense.write P.mode

noncomputable def tailBits (u a : Data) : Data :=
  Flat.pins A.alphabet (A.input u).t (A.input u).n (A.input u).m ++ Layout.padded A.length (u,a)

theorem head_spec (C : Context S) : Word C 3 53 (fun s => headBits A (C.u s)) := by
  refine ((header A C).append (mode A C) (by decide)).congr ?_
  intro s
  unfold headBits Layout.pre
  obtain ⟨e,h,g⟩ := Layout.dimensions A (C.u s)
  rw [e,h,g]
  rfl

theorem tail_spec (C : Context S) : Word C 6 54 (fun s => tailBits A (C.u s) (C.a s)) :=
  (output_fields A C).append (suffix C A.length) (by decide)

theorem ends :
    Nonempty (TM0ComputableInPolyTime Machine.pair id (fun x => headBits A x.1)) ∧
    Nonempty (TM0ComputableInPolyTime Machine.pair id (fun x => tailBits A x.1 x.2)) :=
  ⟨machine (head_spec A home) (by decide) (by decide),
   machine (tail_spec A home) (by decide) (by decide)⟩

theorem factor (u : Data) :
    (A.input u).pack = headBits A u ++ Flat.data (Flat.nodes A u) ++ tailBits A u (A.solve u) := by
  have e : headBits A u = Layout.pre (A.input u) ++ Format.sense.write P.mode := by
    obtain ⟨a,h,g⟩ := Layout.dimensions A u
    rw [Layout.pre,a,h,g]; rfl
  rw [e,Layout.split,Flat.middle,List.append_assoc _ (Format.unaries _) _,Flat.pins_eq]
  have z : List.ofFn (Flat.entries (A.input u).obj.circuit) = Flat.nodes A u :=
    Flat.exact_schedule _ _ _ _ _ le_rfl
  simp only [z,tailBits,List.append_assoc]
  rfl

end FccHP.Series
