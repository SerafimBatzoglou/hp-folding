module

public import SquareHP.FirstHit

/-! Test assigned tokens and count the number received by a specified frame. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Strip Strip.Frames Strip.Occupancy
variable {U R : Type} {k : U → R} {x : U → Tape}

namespace Choice
variable {F T D : U → Finset ℕ} {S : U → ℕ → Section} {a : U → ℤ} {i j : U → ℕ}

structure Ready (k : U → R) (x : U → Tape) (F T D : U → Finset ℕ)
    (S : U → ℕ → Section) (a : U → ℤ) : Prop where
  frames : TestsSet k x F
  tokens : TestsSet k x T
  removed : TestsSet k x D
  hit : ∀ (V : Type) (g : V → U) (z : V → Tape) (i j : V → ℕ),
    Fast (fun v => k (g v)) z (fun v => x (g v)) → Count (fun v => k (g v)) z i →
    Count (fun v => k (g v)) z j →
    Fast (fun v => k (g v)) z (fun v => [decide
      ((S (g v) (i v)).Hit (S (g v) (j v)) (a (g v)))])

variable (d : Ready k x F T D S a)
include d

theorem Ready.take {V : Type} (g : V → U) {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    Ready (fun v => k (g v)) z (fun v => F (g v)) (fun v => T (g v)) (fun v => D (g v))
      (fun v => S (g v)) (fun v => a (g v)) :=
  ⟨d.frames.take g src,d.tokens.take g src,d.removed.take g src,
   fun W h y i j b => d.hit W (g ∘ h) y i j (b.trans (src.pull h))⟩

theorem Ready.member (b : Count k x i) (c : Count k x j) :
    Fast k x (fun u => [decide (j u ∈ Frames.candidates (F u) (D u) (S u) (a u) (i u))]) := by
  have m := d.frames U id x j (Fast.refl k x) c
  have n := d.removed U id x j (Fast.refl k x) c
  have t := d.hit U id x i j (Fast.refl k x) b c
  exact iffT (bothT (bothT m (notT n)) t) fun _ =>
    by simp only [Frames.candidates,Finset.mem_filter,Finset.mem_sdiff,id_eq]

theorem Ready.receives (b : Count k x i) (c : Count k x j) :
    Fast k x (fun u => [decide (first (T u) (F u) (D u) (S u) (a u) (i u) (j u))]) := by
  have m := d.tokens U id x i (Fast.refl k x) b
  have n := d.removed U id x i (Fast.refl k x) b
  have v := rangeT c (fun u l => l ∉ Frames.candidates (F u) (D u) (S u) (a u) (i u))
    (fun _ g _ _ src idx => notT ((d.take g src).member (liftN b g src) idx))
  exact bothT m (bothT (notT n) (bothT (d.member b c) v))

theorem Ready.read {n : U → ℕ} (bound : Count k x n) (sub : ∀ u, T u ⊆ Finset.range (n u))
    (C : U → Finset ℕ) :
    TestsSet k x (fun u => readout (F u) (T u) (C u) (D u) (S u) (a u)
      (home (F u) (D u) (S u) (a u))) := by
  intro V g z j src idx
  let c := Count.const (fun v => k (g v)) z
  have t := count_range (liftN bound g src)
    (fun v i => if first (T (g v)) (F (g v)) (D (g v)) (S (g v)) (a (g v)) i (j v)
      then 1 else 0) (by
      intro W h w i b hidx
      have r := (d.take g src).take h b
      exact pickN (r.receives hidx (liftN idx h b)) (Count.const _ _ 1) (Count.const _ _ 0))
  apply iffT (bothT (d.frames V g z j src idx) (t.eq (c 3)))
  intro v
  simp only [Strip.readout,Occupancy.full,Finset.mem_filter,load_eq _ _ _ _ _ _ _ (sub (g v))]

end Choice
end SquareHP.Binary.IO
