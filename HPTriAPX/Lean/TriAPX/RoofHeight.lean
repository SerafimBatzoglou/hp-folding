module
public import TriAPX.HighSide

/-! At a highest disk site of a registered column, sealing forces
membership in the rim. The bound on the entire column follows. -/
@[expose] public section
namespace TriAPX
open Finset

theorem Circuit.highest_column (C : Circuit) (L : Site → Site) {z : Site} (hz : z ∈ C.disk)
    {v : Site} (unit : v ∈ dirs) (up : ∀ t, L (t+v) = L t + (0,1)) :
    ∃ t ∈ C.rim, (L t).1 = (L z).1 ∧ (L z).2 ≤ (L t).2 := by
  let S := C.disk.filter fun t => (L t).1 = (L z).1
  have a : z ∈ S := mem_filter.mpr ⟨hz,rfl⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image S (fun t => (L t).2) ⟨z,a⟩
  obtain ⟨inD,eq⟩ := mem_filter.mp ht
  refine ⟨t,?_,eq,maximal z a⟩
  by_contra off
  have h := C.sealed t inD off (t+v) (by rw [Adj,add_sub_cancel_left]; exact unit)
  have m : t+v ∈ S := mem_filter.mpr ⟨h,by rw [up,Prod.fst_add,add_zero,eq]⟩
  have q := maximal _ m
  rw [up,Prod.snd_add] at q
  omega

namespace Stops.Shift
variable {C : Circuit} {E R d τ : ℤ} {q : ℕ} {i : Ray} {W : Stops C R d}
  (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
  (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (h : W.Shift q i τ)
include s per mass h

theorem upward (z : Site) : C.roofMap q E R (z + vec (W.dir i)) = C.roofMap q E R z + (0,1) := by
  rw [h.mapped s per mass,h.mapped s per mass,add_sub_right_comm,axesMap.add,
    axesMap.vertical (W.neighbors s per i),add_right_comm]

theorem ceiling_bound {z : Site} (mem : z ∈ C.disk)
    (strip : inStrip R (C.roofMap q E R z).1) : (C.roofMap q E R z).2 < 5*E := by
  obtain ⟨y,rim,same,high⟩ :=
    C.highest_column _ mem (normal_step (W.dir i)).1 (h.upward s per mass)
  rw [←same] at strip
  by_contra! big
  have := s.minimum
  obtain ⟨u,win,rfl⟩ := h.on_roof s per mass rim strip (by omega)
  have e := h.position s per mass win
  have r := gauge_le.mp (le_refl
    (gauge (C.roofMap q E R (C.atTime ((q : ℤ)+u)) - (u,0))))
  simp only [Prod.snd_sub,sub_zero] at r
  omega

end Stops.Shift

namespace Circuit
variable (C : Circuit)

/-- Properties of the executable readout in the actual, unpinned fold. -/
structure Registered (q : ℕ) (E R : ℤ) : Prop where
  directions : NextRay (C.readCorners q E R).1 (C.readCorners q E R).2
  metric : ∀ x y, gauge (C.roofMap q E R x-C.roofMap q E R y) = gauge (x-y)
  wall : ∀ t, RoofTime R t → gauge (C.roofMap q E R (C.atTime ((q : ℤ)+t)) - (t,0)) < 5*E
  cap : ∀ z ∈ C.disk, inStrip R (C.roofMap q E R z).1 → (C.roofMap q E R z).2 < 5*E

end Circuit

theorem Roof.registered {w : Word} {k s : ℕ} {f : Fold w} {E R : ℤ} (U : Roof w k)
    (sz : U.Sized E R) (tail : Tailed w s)
    {P : Fin 3 → ContactPair f} (h : ∀ j, (U.unit j).Captured (P j))
    {a : Edge w} (link : U.patch.Link f a) :
    (P 2).circuit.Registered ((P 2).returnTime a.2) E R := by
  have scale := Scale.of_size (sz.unit 2).minimum (sz.unit 2).large
  obtain ⟨per,mass⟩ := (h 2).metric (sz.unit 2)
  obtain ⟨W⟩ := (P 2).circuit.stops scale per mass
  obtain ⟨i,τ,shift⟩ := U.phase sz tail h link W
  refine ⟨?_,shift.isometry scale per mass,fun _ => shift.position scale per mass,
    fun _ => shift.ceiling_bound scale per mass⟩
  rw [shift.read_exact scale per mass]
  exact W.neighbors scale per i

end TriAPX
