module

public import HP3D.Probes

/-! Three probes per vertical claim, four per cross-face claim.
The middle row of a vertical pair is automatically reserved. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Way
def verticalList (d : Bool) (i : Ix) : List Probe :=
  [(i,lead d),(nextZ i,lead d),(nextZ (nextZ i),reserved)]

def faceList (w : Way) (i : Ix) : List Probe :=
  [(i,firstD),(nextZ i,reserved),(peer w i,firstD),(nextZ (peer w i),reserved)]

def vPrice (r : Test → ℝ) (d b : Bool) :=
  r (oriented b (lead d)) * (r (oriented (!b) (lead d)) * r (oriented b reserved))

def fPrice (r : Test → ℝ) (w : Way) (b : Bool) :=
  let c := if w = high then !b else b
  r (oriented b firstD) * (r (oriented (!b) reserved) *
    (r (oriented c firstD) * r (oriented (!c) reserved)))

variable {s : Slide} {i : Ix}

theorem vertical_distinct (e : s.deep i) (d : Bool) :
    ((verticalList d i).map Probe.row).Nodup := by
  have h := s.target_ok (active_ok (deep_ok e))
  have k : s.active (target i.1) := active_ok (nextZ_ok e)
  have b := s.target_ok k
  have w : target (target i.1) ≠ i.1 := by
    intro f
    have p := b.2.1
    rw [f,targetZ,h.2.1,h.2.2.1,targetZ] at p
    have := side_ne (face i.1)
    omega
  simp [verticalList,Probe.row,nextZ,Ne.symm h.2.2.2,Ne.symm b.2.2.2,Ne.symm w]

theorem lateral_distinct (e : s.deep i) (w : Way) :
    ((faceList w i).map Probe.row).Nodup := by
  have a := s.target_ok (active_ok (deep_ok e))
  have b := s.target_ok (active_ok (peer_ok e w))
  have u := (peer_info e w).1
  have g : ∀ j l, color j = color i.1 → color l = 1-color i.1 → j ≠ l := by
    intro j l p q h
    subst j; omega
  have f := b.2.2.1.trans u
  simp [faceList,Probe.row,nextZ,Ne.symm a.2.2.2,Ne.symm b.2.2.2,
    g i.1 _ rfl u,g i.1 _ rfl f,g _ _ a.2.2.1 u,g _ _ a.2.2.1 f]

theorem vertical_price (e : s.deep i) (r : Test → ℝ) (d : Bool) :
    Probe.prod (Probe.price r) (verticalList d i) = vPrice r d (odd i.1) := by
  have k : s.active (target i.1) := active_ok (nextZ_ok e)
  simp [verticalList,vPrice,Probe.price,Probe.mask,Probe.row,nextZ,
    next_scan k,next_scan (active_ok (deep_ok e))]

theorem face_price (e : s.deep i) (r : Test → ℝ) (w : Way) :
    Probe.prod (Probe.price r) (faceList w i) = fPrice r w (odd i.1) := by
  simp [faceList,fPrice,Probe.price,Probe.mask,Probe.row,nextZ,
    next_scan (active_ok (deep_ok e)),next_scan (active_ok (peer_ok e w)),peer_scan e w]

theorem unit_mul (a b : Bool) : unitR (a && b) = unitR a * unitR b := by
  cases a <;> cases b <;> simp [unitR]

namespace Sample

def GoodExtra (t : Sample) := ∀ b, t.Good (oriented b reserved) ∧
  ∀ d, t.Good (oriented b (lead d))

variable {t : Sample} {h : 6 ≤ t.n}

theorem vertical_bits (t : Sample) (h : 6 ≤ t.n) (d : Bool) (i : Ix) (u : t.Shifts) :
    let s := t.sheet h u
    unitR (s.forced t.a t.s d i && s.forced t.a t.s d (nextZ i)) =
      Probe.prod (Probe.seen t h u) (verticalList d i) := by
  let y := t.sheet h u
  have p : (y.lookup reserved t.a t.s (target i.1) i.2 &&
      (y.lookup (lead d) t.a t.s (target i.1) i.2 &&
       y.lookup reserved t.a t.s (target (target i.1)) i.2)) =
      (y.lookup (lead d) t.a t.s (target i.1) i.2 &&
       y.lookup reserved t.a t.s (target (target i.1)) i.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true]
    exact ⟨And.right,fun g => ⟨lead_reserved (i:=nextZ i) g.1,g⟩⟩
  unfold y at p
  simp only [forced,nextZ,Bool.and_assoc,p]
  simp only [unit_mul,nextZ,verticalList,Probe.prod_cons,
    Probe.prod_nil,mul_one,Probe.seen,Probe.row]

theorem lateral_bits (t : Sample) (h : 6 ≤ t.n) (w : Way) (i : Ix) (u : t.Shifts) :
    let s := t.sheet h u
    unitR (s.forced t.a t.s false i && s.forced t.a t.s false (peer w i)) =
      Probe.prod (Probe.seen t h u) (faceList w i) := by
  simp [forced,lead,unit_mul,faceList,Probe.seen,Probe.row,nextZ,mul_assoc]

theorem fits_probe (e : (t.sheet h t.emptyShifts).interior i)
    {f : Test} (g : ∀ b, t.Good (oriented b f)) : Probe.fit t h (i,f) := by
  have l : i.1 ≤ 2*t.n-1 := (index_ok e).1
  exact ⟨by change i.1 < 2*t.n; have := t.pos; omega,(inner_ok e).1,g _⟩

theorem fits_next (e : (t.sheet h t.emptyShifts).interior i)
    (g : t.GoodExtra) : Probe.fit t h (nextZ i,reserved) := by
  have l : target i.1 ≤ 2*t.n-1 := ((t.sheet h t.emptyShifts).target_ok (active_ok e)).1
  exact ⟨by change target i.1 < 2*t.n; have := t.pos; omega,(inner_ok e).1,(g _).1⟩

theorem v_approx (e : (t.sheet h t.emptyShifts).deep i) (g : t.GoodExtra) (d : Bool) :
    |expect (fun u =>
      unitR ((t.sheet h u).forced t.a t.s d i && (t.sheet h u).forced t.a t.s d (nextZ i))) -
      vPrice t.overall d (odd i.1)| ≤ 6*(1/(t.n:ℝ)) := by
  simp only [vertical_bits]
  rw [← vertical_price e]
  have l : ∀ p ∈ verticalList d i, Probe.fit t h p := by
    simp only [verticalList,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
    exact ⟨fits_probe (deep_ok e) (fun b => (g b).2 d),
      fits_probe (nextZ_ok e) (fun b => (g b).2 d),fits_next (nextZ_ok e) g,fun _ => trivial⟩
  convert Probe.approx l (vertical_distinct e d) using 1
  norm_num [verticalList]

theorem f_approx (e : (t.sheet h t.emptyShifts).deep i) (g : t.GoodExtra) (w : Way) :
    |expect (fun u =>
      unitR ((t.sheet h u).forced t.a t.s false i &&
        (t.sheet h u).forced t.a t.s false (peer w i))) -
      fPrice t.overall w (odd i.1)| ≤ 8*(1/(t.n:ℝ)) := by
  simp only [lateral_bits]
  rw [← face_price e]
  have l : ∀ p ∈ faceList w i, Probe.fit t h p := by
    simp only [faceList,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
    have y : ∀ b, t.Good (oriented b firstD) := fun b => (g b).2 false
    exact ⟨fits_probe (deep_ok e) y,fits_next (deep_ok e) g,
      fits_probe (peer_ok e w) y,fits_next (peer_ok e w) g,fun _ => trivial⟩
  convert Probe.approx l (lateral_distinct e w) using 1
  norm_num [faceList]

end Sample
end
end HP3D.Profile
