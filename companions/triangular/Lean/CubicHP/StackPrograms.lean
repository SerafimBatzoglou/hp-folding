module

public import CubicHP.StackRatio

/-! Discharge both ratio machines for the actual reduction. Isolate the two remaining programs. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin BinarySource Ratios Amplify Threshold

theorem precision_call {U : Type} {k : U → Factor} {x : U → Tape} (A : ℕ)
    (h : Fast k x (fun u => request (k u))) :
    Count k x (fun u => precision A (k u)) :=
  h.trans (Fast.pull (precision_fast A) k)

theorem levels_call {U : Type} {k : U → Factor} {x : U → Tape} (A : ℕ)
    (h : Fast k x (fun u => request (k u))) :
    Count k x (fun u => tests A (precision A (k u))) :=
  ((Count.const k x A).mul (precision_call A h)).succ

theorem parameter_call {U : Type} {k : U → Factor} {x : U → Tape} (q d A : ℕ)
    (h : Fast k x (fun u => request (k u))) :
    Count k x (fun u => parameter q d (tests A (precision A (k u)))) :=
  ((Count.const k x (4096+8*q*(10^50+192*d))).add
    ((Count.const k x 100).mul (levels_call A h))).pow2
      (Count.of_key k x (fun r => parameter q d (tests A (precision A r))))

variable {T : Task} (A : T.Approximation) (H : Hardware T)

/-- Two source-dependent programs remain. The order functions are already uniform. -/
structure Programs : Prop where
  word : Fast Prod.fst (given T.enc)
    (fun z => binary (Direction.target (H.family A z.1 z.2)))
  decode : Fast Prod.fst (given T.pair)
    (fun z => binary (Direction.solution (H.family A z.1 z.2.1) (source A z.2.1) z.2.2))

theorem implement (p : Programs A H) : (H.reduction A).Effective :=
  effective ⟨ratio_fast A.pos (Q threshold) 36,reverse_fast A.pos (Q threshold) 36,
    p.word,p.decode⟩

include A in
theorem transfer :
    ∃ F : Maps T, F.Correct ∧ Computes request request F.ratio ∧
      Computes request request F.ratio.symm ∧ ∀ r, ∃ p : Polynomial ℕ, ∀ x : T.Input,
        (F.target r x).length ≤ p.eval x.val.length ∧
        Bounded (Direction.hp (F.target r x)) (3*p.eval x.val.length) := by
  obtain ⟨D⟩ := hardware A
  exact ⟨D.reduction A,D.correct A,ratio_machine A.pos (Q threshold) 36,
    reverse_machine A.pos (Q threshold) 36,D.lengths A⟩

theorem of_programs (h : ∀ (S : Task) (B : S.Approximation), ∃ D : Hardware S, Programs B D) :
    APXHard := by
  intro S B
  obtain ⟨D,p⟩ := h S B
  exact ⟨D.reduction B,D.correct B,implement B D p⟩

end CubicHP.Machine.Stack
