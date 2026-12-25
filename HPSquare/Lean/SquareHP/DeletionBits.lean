module

public import SquareHP.ReadScene

/-! A fixed number of bits represents the visible part of a deleted set. -/
@[expose] public section
namespace SquareHP.Binary.IO.Deletion
open CubicHP.Machine CubicHP.Machine.Stack Sweep
variable {U R : Type} {k : U → R} {x : U → Tape}

def window (n : ℕ) (D : Finset ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val ∈ D
def mask (n : ℕ) (D : Finset ℕ) := marks (window n D)

theorem mask_size (n : ℕ) (D : Finset ℕ) : (mask n D).length = n := by
  simp [mask,marks]

variable {D : U → Finset ℕ} {n i j : U → ℕ}

theorem masked (h : Fast k x (fun u => mask (n u) (D u))) (a : Count k x i)
    (b : ∀ u, i u < n u) : Fast k x (fun u => [decide (i u ∈ D u)]) := by
  have z := Fast.marked (s := fun u => window (n u) (D u))
    h (i := fun u => ⟨i u,b u⟩) a
  exact iffT z fun _ => by simp [window]

theorem writeMask (a : Count k x n)
    (t : ∀ (V : Type) (g : V → U) (z : V → Tape) (i : V → ℕ),
      Fast (fun v => k (g v)) z (fun v => x (g v)) → Count (fun v => k (g v)) z i →
      (∀ v, i v < n (g v)) → Fast (fun v => k (g v)) z (fun v => [decide (i v ∈ D (g v))])) :
    Fast k x (fun u => mask (n u) (D u)) := by
  apply Fast.marking (s := fun u => window (n u) (D u)) a
  intro V g z j src idx
  apply iffT (t V g z (fun v => (j v).val) src idx (fun v => (j v).isLt))
  intro v
  simp [window]

theorem emptyMask (a : Count k x n) : Fast k x (fun u => mask (n u) ∅) := by
  apply writeMask a
  intro V g z i src idx b
  apply (Fast.const _ _ [false]).congr
  intro v
  simp

theorem maskTests (a : Count k x n) (h : Fast k x (fun u => mask (n u) (D u)))
    (s : ∀ u, D u ⊆ Finset.range (n u)) : TestsSet k x D := by
  intro V g z i src idx
  have v := src.trans (h.pull g)
  apply (lessN idx (liftN a g src)).branch
  · exact masked (v.pull Subtype.val) (idx.pull Subtype.val)
      (fun u => of_decide_eq_true u.property)
  apply (Fast.const _ _ [false]).congr
  intro u
  have e : i u.val ∉ D (g u.val) :=
    fun m => of_decide_eq_false u.property (Finset.mem_range.mp (s _ m))
  simp [e]

variable {ok : U → ℕ → ℕ → Prop} [∀ u i j, Decidable (ok u i j)]

theorem updateMask (a : Count k x n) (h : Fast k x (fun u => mask (n u) (D u)))
    (p : Count k x i) (q : Count k x j) (b : ∀ u, i u < n u) (c : ∀ u, j u < n u)
    (t : Fast k x (fun u => [decide (ok u (i u) (j u))])) :
    Fast k x (fun u => mask (n u) (add (ok u) (i u,j u) (D u))) := by
  have e := eitherT (masked h p b) (eitherT (masked h q c) t)
  apply writeMask a
  intro V g z l src idx bound
  have old := masked (src.trans (h.pull g)) idx bound
  have new := eitherT (idx.eq (liftN p g src)) (eitherT (idx.eq (liftN q g src)) old)
  apply ((src.trans (e.pull g)).guard old new).congr
  intro v
  simp only [decide_eq_true_eq,add]
  split <;> simp only [Finset.mem_insert]

end SquareHP.Binary.IO.Deletion
