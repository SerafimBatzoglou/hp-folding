import SquareHP.SquareHardness

/-! Check the public result against a separate formulation. This file is
    a downstream client. No part of SquareHP imports it. -/
namespace Scope
open SquareHP
open CubicHP.Machine CubicHP.BinarySource CubicHP.Ratios
open NPComplete.CookLevin

def unit (p q : ℤ × ℤ) :=
  (p.1-q.1).natAbs + (p.2-q.2).natAbs = 1

instance (p q : ℤ × ℤ) : Decidable (unit p q) := by unfold unit; infer_instance

theorem unit_iff (p q : ℤ × ℤ) : unit p q ↔ Adj p q := by
  simp only [unit,Adj,dirs,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,
    Prod.fst_sub,Prod.snd_sub]
  omega

def walk (w : List Letter) (p : Fin w.length → ℤ × ℤ) :=
  Function.Injective p ∧ ∀ i j : Fin w.length, i.val+1 = j.val → unit (p i) (p j)

def contacts (w : List Letter) (p : Fin w.length → ℤ × ℤ) : ℕ :=
  let h := (Finset.univ : Finset (Fin w.length)).filter fun i => w.get i = Letter.H
  ((h ×ˢ h).filter fun ij => ij.1.val + 1 < ij.2.val ∧ unit (p ij.1) (p ij.2)).card

variable {w : Word} {p : Fin w.length → ℤ × ℤ}

def liftWalk (h : walk w p) : Fold w where
  pos := p
  unique := h.1
  step i j e := (unit_iff _ _).mp (h.2 i j e)

theorem legal (f : Fold w) : walk w f.pos :=
  ⟨f.unique,fun i j h => (unit_iff _ _).mpr (f.step i j h)⟩

theorem count (f : Fold w) : contacts w f.pos = f.score := by
  change ((hs w ×ˢ hs w).filter
    (fun ij => ij.1.val+1 < ij.2.val ∧ unit (f.pos ij.1) (f.pos ij.2))).card = _
  have cardinal (s : Finset (Idx w × Idx w)) : s.card = ∑ _ ∈ s, (1 : ℕ) := by simp
  rw [cardinal,Finset.sum_filter,Finset.sum_product,Fold.score]
  apply Finset.sum_congr rfl
  intro i _
  simp only [unit_iff,Finset.sum_boole,Nat.cast_id]

def good (w : Word) (p : Fin w.length → ℤ × ℤ) (r : ℚ) :=
  ∀ q, walk w q → (contacts w q : ℚ) ≤ r * contacts w p

theorem good_iff (h : walk w p) (r : ℚ) :
    good w p r ↔ (optimum w : ℚ) ≤ r * (liftWalk h).score := by
  constructor
  · intro b
    have z := b _ (legal (best_exists w).choose)
    rw [count] at z
    have eq : contacts w p = (liftWalk h).score := count (liftWalk h)
    rw [eq] at z
    exact z
  intro b q hq
  have eq : contacts w q = (liftWalk hq).score := count (liftWalk hq)
  have ep : contacts w p = (liftWalk h).score := count (liftWalk h)
  rw [eq,ep]
  exact le_trans (Nat.cast_le.mpr (liftWalk hq).le_optimum) b

-- In this client, expose polynomial time as existence of the actual
-- single-tape machine and verify the time inputs independently.
def tape (s : Candidate) := s.map finTwoEquiv

def paired (q : Candidate × Candidate) := pairBits (tape q.1) (tape q.2)

theorem explicit (T : Task)
    (P : Polynomial ℕ)
    (short : ∀ (x : T.Input) y, T.feasible x.val y = true → y.length ≤ P.eval x.val.length)
    (test : Nonempty (TM0ComputableInPolyTime
      (fun q : T.Query => paired (q.1.val,q.2)) Computability.encodeBool
      (fun q => T.feasible q.1.val q.2)))
    (score : Nonempty (TM0ComputableInPolyTime
      (fun q : T.Feasible => paired (q.val.1.val,q.val.2)) Computability.encodeNat
      (fun q => T.value q.val.1.val q.val.2)))
    (B : ℕ) (pos : 0 < B) (seed : T.Input → Candidate)
    (time : Nonempty (TM0ComputableInPolyTime (fun x : T.Input => tape x.val) tape seed))
    (baseline : ∀ x : T.Input, T.feasible x.val (seed x) = true ∧
      ∀ z, T.feasible x.val z = true →
        if T.maximize then T.value x.val z ≤ B * T.value x.val (seed x)
        else T.value x.val (seed x) ≤ B * T.value x.val z) :
    ∃ F : Maps T,
      Nonempty (TM0Computable request request F.ratio) ∧
      Nonempty (TM0Computable request request F.ratio.symm) ∧
      Nonempty (TM0Computable
        (fun z : Factor × T.Input => pairBits (request z.1) (tape z.2.val))
        tape (fun z => F.target z.1 z.2)) ∧
      Nonempty (TM0Computable
        (fun z : Factor × T.Query => pairBits (request z.1) (paired (z.2.1.val,z.2.2)))
        tape (fun z => F.solution z.1 z.2.1 z.2.2)) ∧
      ∀ r : {r : ℚ // 1 < r},
        Nonempty (TM0ComputableInPolyTime (fun x : T.Input => tape x.val) tape (F.target r)) ∧
        Nonempty (TM0ComputableInPolyTime (fun q : T.Query => paired (q.1.val,q.2))
          tape (fun q => F.solution r q.1 q.2)) ∧
        ∀ x : T.Input, (∀ y, T.feasible x.val (F.solution r x y) = true) ∧
        ∀ p, ∀ h : walk (Binary.word (F.target r x)) p,
          good (Binary.word (F.target r x)) p (F.ratio r).val →
          let y := F.solution r x (Binary.encode (liftWalk h))
          ∀ z, T.feasible x.val z = true →
            if T.maximize then (T.value x.val z : ℚ) ≤ r.val * T.value x.val y
            else (T.value x.val y : ℚ) ≤ r.val * T.value x.val z := by
  have base (x : T.Input) : (T.instanceAt x (seed x)).ratio B 1 (seed x) := by
    refine ⟨(baseline x).1,?_⟩
    intro z hz
    simpa only [Task.instanceAt,one_mul] using (baseline x).2 z hz
  let A : T.Approximation := ⟨⟨P,short,test,score⟩,B,pos,seed,time,base⟩
  obtain ⟨F,c,e,h⟩ := square_hp_reduction.2 T A
  exact ⟨F,e.ratio,e.inverse,e.target,e.solution,fun r =>
    ⟨e.target_time r,e.solution_time r,fun x =>
      ⟨c.feasible r x,fun _ hp s => (h r x (liftWalk hp)).2 ((good_iff hp _).mp s)⟩⟩⟩

#print axioms Scope.explicit
#print axioms SquareHP.square_hp_apx_hard
#print axioms SquareHP.square_hp_reduction
end Scope

namespace Scope.Controls
open SquareHP SquareHP.Strip

-- Deliberately overlapping candidate frames. The readout must award
-- all three hits to the first surviving label, even on these arbitrary data.
def sections (i : ℕ) : Section :=
  if i < 2 then ⟨0,10,0,0⟩ else ⟨3,4,0,0⟩

def selected (D : Finset ℕ) :=
  readout {0,1} {2,3,4} ∅ D sections 1 (Frames.home {0,1} D sections 1)

example : 0 ∈ selected ∅ ∧ 1 ∉ selected ∅ := by decide +kernel
example : 0 ∉ selected {0} ∧ 1 ∈ selected {0} := by decide +kernel
example : (selected {3}).card = 0 := by decide +kernel
example : (selected {0,1}).card = 0 := by decide +kernel

-- An interval ending at the first kept integer only touches the trim.
example : ¬(Section.mk 0 1 0 0).Hit (sections 0) 1 ∧
    (Section.mk 0 2 0 0).Hit (sections 0) 1 := by decide +kernel

-- Order matters. Violations are precisely the off-diagonal pairs
-- involving label one. A left fold would discard zero instead of two.
def goodPair (i j : ℕ) := i = j ∨ (i ≠ 1 ∧ j ≠ 1)
instance (i j : ℕ) : Decidable (goodPair i j) := by unfold goodPair; infer_instance
example : 0 ∉ Sweep.scan goodPair (Sweep.pairs 3) ∧
    1 ∈ Sweep.scan goodPair (Sweep.pairs 3) ∧
    2 ∈ Sweep.scan goodPair (Sweep.pairs 3) := by decide +kernel

end Scope.Controls
