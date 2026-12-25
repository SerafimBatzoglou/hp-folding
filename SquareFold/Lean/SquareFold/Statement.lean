module

public import SquareFold.Large
public import SquareHP.BinaryWalk
public import CubicHP.MachineTask

/-! The public theorem to be proved. The program must compute a sequence
of direction bits using a deterministic polynomial-time tape machine.
The physical guarantee is against every legal competitor. -/
@[expose] public section
namespace SquareFold
open SquareHP CubicHP.Machine CubicHP.BinarySource NPComplete.CookLevin

/-- One input bit per monomer. -/
def input (w : Word) : List Bool := w.map (fun x => decide (x = Letter.H))

@[simp] theorem input_length (w : Word) : (input w).length = w.length := by
  simp [input]

theorem input_injective : Function.Injective input := by
  apply List.map_injective_iff.mpr
  intro a b
  cases a <;> cases b <;> decide

def unit (x y : ℤ × ℤ) : Prop := (x.1-y.1).natAbs + (x.2-y.2).natAbs = 1

instance (x y : ℤ × ℤ) : Decidable (unit x y) := by unfold unit; infer_instance

def legal (w : Word) (p : Fin w.length → ℤ × ℤ) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin w.length, i.val + 1 = j.val → unit (p i) (p j)

def contacts (w : Word) (p : Fin w.length → ℤ × ℤ) : ℕ :=
  let h := Finset.univ.filter fun i : Fin w.length => w.get i = Letter.H
  ((h ×ˢ h).filter fun ij => ij.1.val+1 < ij.2.val ∧ unit (p ij.1) (p ij.2)).card

theorem unit_adj (x y : Site) : unit x y ↔ Adj x y := by
  simp only [unit,Adj,dirs,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,
    Prod.fst_sub,Prod.snd_sub]
  omega

theorem walk_ok {w : Word} (f : Fold w) : legal w f.pos :=
  ⟨f.unique,fun i j e => (unit_adj _ _).mpr (f.step i j e)⟩

def asFold {w : Word} (p : Fin w.length → ℤ × ℤ) (e : legal w p) : Fold w :=
  ⟨p,e.1,fun i j h => (unit_adj _ _).mp (e.2 i j h)⟩

theorem contacts_score {w : Word} (f : Fold w) : contacts w f.pos = f.score := by
  change ((hs w ×ˢ hs w).filter
    (fun ij => ij.1.val+1 < ij.2.val ∧ unit (f.pos ij.1) (f.pos ij.2))).card = _
  have count (s : Finset (Idx w × Idx w)) : s.card = ∑ _ ∈ s, (1 : ℕ) := by simp
  rw [count, Finset.sum_filter, Finset.sum_product, Fold.score]
  apply Finset.sum_congr rfl
  intro i _
  simp only [unit_adj, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]

/-- Full project target. In particular, the one algorithm works at all
lengths, on both possible letters with no promises on the endpoints. -/
def Certified : Prop :=
  ∃ algorithm : Word → Candidate,
    Nonempty (TM0ComputableInPolyTime input binary algorithm) ∧
    ∀ w, ∃ f : Fold w, Binary.decode w (algorithm w) = some f ∧ legal w f.pos ∧
      ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos

def Plans.answer (p : Plans) (w : Word) := Binary.encode (p.run w)

def Plans.Efficient (p : Plans) : Prop := Poly input binary p.answer

/-- Conditional assembly. Each hypothesis here must be discharged for
one and the same family of constructions. -/
theorem assemble (p : Plans) (s : p.Small) (m : p.Middle) (d : p.Drawings)
    (time : p.Efficient) : Certified := by
  refine ⟨p.answer,time,?_⟩
  intro w
  refine ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact Plans.approximation s m d w (asFold q legalQ)

end SquareFold
