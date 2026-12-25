module
public import TriAPX.Patch

/-! Pinning applies to every choice of scanned guard links in the
prescribed intervals. A deterministic converter need not know the
noncomputable center or corner witnesses. -/
@[expose] public section
namespace TriAPX.Roof
variable {w : Word} {k s : ℕ} {f : Fold w} {E R : ℤ} (U : Roof w k)

theorem phase (sz : U.Sized E R) (tail : Tailed w s)
    {P : Fin 3 → ContactPair f} (h : ∀ j, (U.unit j).Captured (P j))
    {a : Edge w} (link : U.patch.Link f a)
    (W : Stops (P 2).circuit R (ceilRoot (E*R))) :
    ∃ i τ, W.Shift ((P 2).returnTime a.2) i τ := by
  obtain ⟨u,centers,_⟩ := U.point sz tail h link
  obtain ⟨hq,eq⟩ := (P 2).at_return (U.lower_patch (h 2) link)
  have hit := (U.reached sz h link).2.1
  rw [←eq] at hit
  have close := W.pin_near (centers 2) hit
  have scale := Scale.of_size (sz.unit 2).minimum (sz.unit 2).large
  exact ⟨_,W.corner_shift scale ((h 2).metric (sz.unit 2)).1 hq close⟩

theorem fine (sz : U.Sized E R) (tail : Tailed w s)
    {P : Fin 3 → ContactPair f} (h : ∀ j, (U.unit j).Captured (P j))
    {a : Edge w} (link : U.patch.Link f a) :
    let C := (P 2).circuit
    let q : ℤ := (P 2).returnTime a.2
    ∃ (W : Stops C R (ceilRoot (E*R))) (i : Ray) (τ : ℤ),
      W.Shift ((P 2).returnTime a.2) i τ ∧
      ∀ x y : ℤ, RoofTime R x → RoofTime R y →
        gauge (C.atTime (q+y) - (C.atTime (q+x) + scaleSite (y-x) (W.side i))) < 5*E ∧
        gauge (C.atTime (q-y) - (C.atTime (q-x) + scaleSite (x-y) (W.side (before i)))) < 5*E := by
  have scale := Scale.of_size (sz.unit 2).minimum (sz.unit 2).large
  obtain ⟨per,mass⟩ := (h 2).metric (sz.unit 2)
  obtain ⟨W⟩ := (P 2).circuit.stops scale per mass
  obtain ⟨i,τ,shift⟩ := U.phase sz tail h link W
  exact ⟨W,i,τ,shift,fun _ _ x y =>
    ⟨shift.roof scale per mass x y,shift.reverse_roof scale per mass x y⟩⟩

end TriAPX.Roof
