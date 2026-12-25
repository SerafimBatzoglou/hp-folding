module
public import TriAPX.Gate

/-! A surviving supply anchor pins a gate by the short approach to
either terminal. All approach costs are in the word and its targets. -/
@[expose] public section
namespace TriAPX
open Finset
variable {w : Word} {f : Fold w} {D : RoofData f} {P : ContactPair f}
  {U : LocalUnit w} {W : Wall w} {E R d e M m T q s : ℤ}

theorem FloorScale.fine (sz : FloorScale E R M m T q) (he : 10 ≤ E) :
    48000000*T ≤ m ∧ 0 < T := by
  obtain ⟨a,b,c,_⟩ := sz
  have t : 0 < T := by omega
  have := mul_le_mul_of_nonneg_right (show 48 ≤ q+1 by omega) t.le
  rw [mul_assoc] at c
  omega

theorem LocalUnit.Captured.attach (h : U.Captured P) (sz : U.Sized e M)
    (reg : D.cycle.Registered D.time E R)
    {t i : Idx w} (endpt : t = U.lo ∨ t = U.hi) {x : ℤ}
    (pin : gauge (D.locate E R i-(x,0)) ≤ 10*E)
    (cost : 10*E + |x-(s+M)| + |(t.val : ℤ)-i.val| + e ≤ 4*T) :
    ∃ z ∈ D.body E R P, gauge (z-(s+M,0)) ≤ 4*T := by
  obtain ⟨a,ha,b⟩ := h.reach sz endpt
  refine ⟨D.chart E R a,mem_image_of_mem _ (P.circuit.rim_subset ha),?_⟩
  have u := gauge_triangle (D.locate E R i) (x,0) (s+M,0)
  rw [axis_distance] at u
  have v := gauge_triangle (D.locate E R t) (D.locate E R i) (s+M,0)
  have z := gauge_triangle (D.chart E R a) (D.locate E R t) (s+M,0)
  have := f.either_distance t i
  unfold RoofData.chart at z ⊢
  unfold RoofData.locate at pin u v z
  rw [reg.metric] at v z
  omega

/-- A word condition, independent of the actual supply contact. -/
def LocalUnit.approach (U : LocalUnit w) (W : Wall w) (i : ℕ) (s M T E e : ℤ) :=
  ∀ j ∈ block w (W.copy i), ∃ t : Idx w, (t = U.lo ∨ t = U.hi) ∧
    10*E + |W.x i-(s+M)| + |(t.val : ℤ)-j.val| + e ≤ 4*T

theorem LocalUnit.Captured.column (h : U.Captured P)
    (cap : Isolated w) (sz : U.Sized e M) (sizes : FloorScale E R M m T q)
    (scale : Scale E R d) (lower : D.pair.onReturn D.patch.2)
    (reg : D.cycle.Registered D.time E R)
    (small : 10^5 * ceilRoot (e*M) < T)
    (band : ∀ z ∈ P.circuit.disk, inBand M m (D.chart E R z).2)
    (fit : W.Fits D E R) {i : ℕ} (hi : i < W.n) (good : i ∉ W.bad f)
    (cost : U.approach W i s M T E e) :
    Gate (D.body E R P) (D.read E R P M) M m s := by
  obtain ⟨a,ha⟩ := (W.chosen_iff hi).mp good
  obtain ⟨_,_,inside,_,_,_,loc⟩ := Wall.locate fit scale lower reg hi ha
  obtain ⟨t,stop,close⟩ := cost _ inside
  obtain ⟨z,mem,near⟩ := h.attach sz reg (i := W.innerEnd a) (x := W.x i) stop
    (by omega) close
  have fine := sizes.fine scale.minimum
  apply (h.round cap sz reg).gate _ _ mem (by omega)
  · omega
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact band b hb

end TriAPX
