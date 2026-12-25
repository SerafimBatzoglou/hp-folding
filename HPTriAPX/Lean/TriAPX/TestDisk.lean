module
public import TriAPX.Supply

/-! A test disk has a high interior lattice point. This witness,
near the entry terminal, cannot lie in any disjoint gate. -/
@[expose] public section
namespace TriAPX
open Finset

structure TestDisk (X : Finset Site) (o t : Site) (M m : ℤ) : Prop where
  positive : 0 < m
  inner : ∀ z, 10*gauge (z-o) ≤ 9*m → z ∈ X
  height : ∀ z ∈ X, inBand M m z.2
  reach : ∀ z ∈ X, gauge (z-t) < 3*m
  high : ∃ z ∈ X, -2*M+m < z.2

theorem TestDisk.witness {X : Finset Site} {o t : Site} {M m : ℤ}
    (h : TestDisk X o t M m) :
    ∃ z ∈ X, -2*M+m < z.2 ∧ gauge (z-t) < 3*m := by
  obtain ⟨z,mem,high⟩ := h.high
  exact ⟨z,mem,high,h.reach _ mem⟩

namespace LocalUnit.Captured
variable {w : Word} {f : Fold w} {D : RoofData f} {P Q : ContactPair f}
  {U V : LocalUnit w} {E R e e' M m : ℤ} (h : U.Captured P) (cap : Isolated w)
  (sz : U.Sized e m) (reg : D.cycle.Registered D.time E R)
include h cap sz reg

theorem test {t : Idx w} (endpt : t = U.lo ∨ t = U.hi)
    (band : ∀ z ∈ P.circuit.disk, inBand M m (D.chart E R z).2) :
    TestDisk (D.interior E R P) (D.read E R P m) (D.locate E R t) M m := by
  have small := (Scale.of_size sz.minimum sz.large).sizes
  have i := (h.registered cap sz reg).1
  have height : ∀ z ∈ D.interior E R P, inBand M m z.2 := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (D.interior_sub E R P hz)
    exact band b hb
  refine ⟨by omega,fun _ g => i (mem_ball.mpr (by omega)),height,
    fun _ hz => h.close cap sz reg endpt (D.interior_sub E R P hz),?_⟩
  obtain ⟨u,v⟩ := poles (D.read E R P m) (r := m-10000*ceilRoot (e*m)) (by omega)
  have l := height _ (i u)
  unfold inBand at l
  exact ⟨_,i v,by omega⟩

theorem avoids (g : V.Captured Q) (vz : V.Sized e' M) {s : ℕ} (tail : Tailed w s)
    (ord : U.hi.val < V.lo.val ∨ V.hi.val < U.lo.val) :
    Disjoint (D.interior E R P) (D.body E R Q) := by
  apply Disjoint.mono_left (D.interior_sub E R P)
  apply RoofData.avoid reg
  rcases ord with l|r
  · exact h.apart cap sz g vz tail l
  exact (g.apart cap vz h sz tail r).symm

end LocalUnit.Captured
end TriAPX
