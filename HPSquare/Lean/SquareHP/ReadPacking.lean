module

public import SquareHP.ReadTests

/-! Finite piece tests given indexed measurements and positions. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

structure Scene where
  len : ℕ → ℕ
  rad : ℕ → ℕ → ℤ
  centers : ℕ → ℕ → Site
  axes : ℕ → Site
  Q : ℤ
  Z : ℤ
  error : ℤ

structure Observed (k : U → R) (x : U → Tape) (S : U → Scene) : Prop where
  Q : Signed k x (fun u => (S u).Q)
  unit : Signed k x (fun u => (S u).Z)
  error : Signed k x (fun u => (S u).error)
  single : ∀ (V : Type) (g : V → U) (z : V → Tape) (i : V → ℕ),
    Fast (fun v => k (g v)) z (fun v => x (g v)) → Count (fun v => k (g v)) z i →
    Count (fun v => k (g v)) z (fun v => (S (g v)).len (i v)) ∧
    Located (fun v => k (g v)) z (fun v => (S (g v)).axes (i v))
  entry : ∀ (V : Type) (g : V → U) (z : V → Tape) (i j : V → ℕ),
    Fast (fun v => k (g v)) z (fun v => x (g v)) → Count (fun v => k (g v)) z i →
    Count (fun v => k (g v)) z j →
    Signed (fun v => k (g v)) z (fun v => (S (g v)).rad (i v) (j v)) ∧
    Located (fun v => k (g v)) z (fun v => (S (g v)).centers (i v) (j v))

def Scene.adjacent (s : Scene) (i j : ℕ) :=
  s.centers i (j+1) = shift (s.centers i j) (s.axes i) (s.rad i j + s.rad i (j+1))

scoped instance (s : Scene) (i j : ℕ) : Decidable (s.adjacent i j) := by
  unfold Scene.adjacent
  infer_instance

namespace Observed
variable {S : U → Scene} {i j l : U → ℕ} (d : Observed k x S)
include d

theorem take {V : Type} (g : V → U) {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    Observed (fun v => k (g v)) z (fun v => S (g v)) :=
  ⟨d.Q.take g src,d.unit.take g src,d.error.take g src,
    fun W h y i b => d.single W (g ∘ h) y i (b.trans (src.pull h)),
    fun W h y i j b => d.entry W (g ∘ h) y i j (b.trans (src.pull h))⟩

theorem len (a : Count k x i) : Count k x (fun u => (S u).len (i u)) :=
  (d.single U id x _ (Fast.refl k x) a).1

theorem axes (a : Count k x i) : Located k x (fun u => (S u).axes (i u)) :=
  (d.single U id x _ (Fast.refl k x) a).2

theorem rad (a : Count k x i) (b : Count k x j) :
    Signed k x (fun u => (S u).rad (i u) (j u)) :=
  (d.entry U id x _ _ (Fast.refl k x) a b).1

theorem centers (a : Count k x i) (b : Count k x j) :
    Located k x (fun u => (S u).centers (i u) (j u)) :=
  (d.entry U id x _ _ (Fast.refl k x) a b).2

theorem next (a : Count k x i) :
    Fast k x (fun u => [decide (∀ t ∈ Finset.range (Nat.sub ((S u).len (i u)) 1),
      (S u).adjacent (i u) t)]) := by
  apply rangeT (d.len a).pred
  intro V g z t src idx
  have h := d.take g src
  have b := liftN a g src
  have e := (h.rad b idx).add (h.rad b idx.succ)
  exact (h.centers b idx.succ).eq ((h.centers b idx).translate (h.axes b) e)

theorem fits (a : Count k x i) :
    Fast k x (fun u => [decide (∀ t ∈ Finset.range ((S u).len (i u)),
      Strip.Fits (S u).Q (S u).Z (S u).error
        ((S u).rad (i u) t) ((S u).centers (i u) t))]) := by
  apply rangeT (d.len a)
  intro V g z t src idx
  have h := d.take g src
  have b := liftN a g src
  exact fitsT h.Q h.unit h.error (h.rad b idx) (h.centers b idx)

theorem apart (a : Count k x i) (b : Count k x j) :
    Fast k x (fun u => [decide (∀ t ∈ Finset.range ((S u).len (i u)),
      ∀ w ∈ Finset.range ((S u).len (j u)),
        (S u).rad (i u) t + (S u).rad (j u) w - (S u).error ≤
          supDist ((S u).centers (i u) t) ((S u).centers (j u) w))]) := by
  apply rangeT (d.len a)
  intro V g z t src idx
  apply rangeT (liftN (d.len b) g src)
  intro W h y' w src' idy
  have c := src'.trans (src.pull h)
  have m := d.take (g ∘ h) c
  have p := liftN a (g ∘ h) c
  have q := liftN b (g ∘ h) c
  have r := liftN idx h src'
  exact (((m.rad p r).add (m.rad q idy)).sub m.error).le
    ((m.centers p r).distance (m.centers q idy))

theorem test (a : Count k x i) (b : Count k x j) :
    Fast k x (fun u => [decide (Strip.test (S u).len (S u).rad
      ((S u).centers) ((S u).axes) (S u).Q (S u).Z
      (S u).error (i u) (j u))]) :=
  pickT (a.eq b) (bothT (d.axes a).direction (bothT (d.next a) (d.fits a))) (d.apart a b)

end Observed
end SquareHP.Binary.IO
