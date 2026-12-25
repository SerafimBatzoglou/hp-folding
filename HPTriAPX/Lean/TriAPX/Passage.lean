module
public import TriAPX.TestDisk

/-! A vertical descent from a low site of a gate reaches a boundary
vertex at the same registered abscissa. Only lattice sites are used. -/
@[expose] public section
namespace TriAPX
open Finset

theorem Enclosed.below {X : Finset Site} {z v : Site} (h : Enclosed X z)
    (L : Site → Site) (unit : v ∈ dirs) (up : ∀ t, L (t+v) = L t + (0,1)) :
    ∃ t ∈ X, (L t).1 = (L z).1 ∧ (L t).2 ≤ (L z).2 := by
  obtain ⟨A,m,s⟩ := h
  let S := A.filter fun x => (L x).1 = (L z).1
  have a : z ∈ S := mem_filter.mpr ⟨m,rfl⟩
  obtain ⟨t,ht,best⟩ := exists_min_image S (fun y => (L y).2) ⟨z,a⟩
  obtain ⟨u,eq⟩ := mem_filter.mp ht
  refine ⟨t,?_,eq,best z a⟩
  by_contra n
  have step : Adj (t-v) t := by rw [Adj,sub_sub_cancel]; exact unit
  have e := up (t-v)
  rw [sub_add_cancel] at e
  have h : t-v ∈ S := mem_filter.mpr
    ⟨s t u n _ step.symm,by rw [e,Prod.fst_add,add_zero] at eq; exact eq⟩
  have b := best _ h
  rw [e,Prod.snd_add] at b
  omega

def Passage (M m s : ℤ) (z : Site) :=
  |z.1-s| ≤ 2*M ∧ 1000*(z.2+2*M) ≤ 3*m

/-- Use the bottom site on the center column. The rounding costs
at most one lattice step. -/
theorem Gate.bottom {X : Finset Site} {o : Site} {M m s : ℤ} (h : Gate X o M m s)
    (large : 1000 ≤ m) (size : m ≤ M) :
    ∃ z ∈ X, Passage M m s z := by
  let t := M-m/1000-1
  refine ⟨(o.1,o.2-t),h.inner _ ?_,?_⟩
  · simp only [gauge,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg,t]
    omega
  have a := h.horizontal
  have b := h.vertical
  simp only [Passage,abs_eq_max_neg,t] at b ⊢
  omega

variable {w : Word} {f : Fold w} {D : RoofData f} {C : Chord D.pair}
    {P : ContactPair f} {o : Site} {E R x y d M m T q s : ℤ} {n : ℕ}

/-- Find a real surviving vertex of the shortened insert path.
A contact shortcut introduces no new lattice vertex. -/
theorem Placed.passage (p : Placed D C E R x y) (K : Skips f C.lo C.hi)
    (scale : Scale E R d) (lower : D.pair.onReturn D.patch.2)
    (reg : D.cycle.Registered D.time E R) (tail : Tailed w n)
    (sizes : FloorScale E R M m T q)
    (gate : Gate (D.body E R P) o M m s) (u : C.hi < P.a.1) (v : P.last < D.pair.a.2) :
    ∃ j ∈ K.keep, Passage M m s (D.locate E R j) := by
  have fine := sizes.fine scale.minimum
  have ord := sizes.order
  have e := sizes.spacing
  obtain ⟨z,hz,pass⟩ := gate.bottom (by omega) ord
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  have enc := C.earlier_unit K tail P u v ha
  obtain ⟨b,hb,same,down⟩ := enc.below _ (normal_step _).1 reg.up
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  unfold Passage RoofData.chart at pass
  rcases mem_union.mp hj with wall|keep
  · have t := p.roof_bound scale lower reg wall
    rw [abs_lt] at t
    unfold RoofData.locate at t
    omega
  refine ⟨j,keep,?_⟩
  unfold Passage RoofData.locate
  rw [same]
  omega

end TriAPX
