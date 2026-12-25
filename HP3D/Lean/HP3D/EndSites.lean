module

public import HP3D.EndVacancy

/-! Identify the guaranteed H sites after simultaneous terminal crossings and vacancy replacements. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Endcap
variable {s : Slide} {a : Gaps} {r k i : ℕ} {x u : ℤ} {t : Tier}

def returned (h : r+s.len ≤ a.length) (k : ℕ) (x : ℤ) :=
  Release.lost h k x ∧ (extension h k x ∨ aperture s a r k x)

def back (h : r+s.len ≤ a.length) (i : Ix) := returned h i.1 i.2

variable {B : Finset Site} (h : r+s.len ≤ a.length)
  (b : Release.pays s (chart h) B) (hk : k ≤ s.last)
include b hk

theorem at_hole (e : hole h k x) : station k x ∈ B := by
  obtain ⟨j,d,p⟩ := s.frame_has hk e.1.1.1
  have g : changes h k j := ⟨hk,d,by rwa [p]⟩
  apply b k hk j d.le
  simp [chart,Board.updated,alter,g,Job.report,Duo.more,pathAt,point,p,station]

theorem present (g : s.band x) (e : Release.lost h k x → returned h k x) :
    station k x ∈ B := by
  by_cases v : hole h k x
  · exact at_hole h b hk v
  obtain ⟨i,l,p⟩ := s.frame_has hk g
  have w : ¬(row h k).used (i+1) := by
    rw [used h hk,p,← Release.paired_at h l p]
    rintro ⟨t,u⟩
    have n : ¬Release.vacancy s a r k x := fun y => v (admit h hk y)
    exact v ⟨(e ⟨t,n⟩).2.resolve_left u,t⟩
  have z : chart h k (i+1) ≠ .off := by
    unfold chart Board.updated alter
    split
    · simp
    exact ((row h k).active _).mpr (by simpa using w)
  apply b k hk (i+1) l
  have d := Job.holds z (color k) (pathAt s k (i+1))
  rwa [path_start,s.at_end,p] at d

theorem displaced_at (g : s.inner k x) (e : Release.lost h k x)
    (n : ¬returned h k x) (d : s.lookup oneNext a r k x) : displaced k x ∈ B := by
  obtain ⟨i,l,p⟩ := s.frame_has hk g.1
  have u : ¬changes h k i := fun f => n ⟨e,.inr (p ▸ f.2.2.1)⟩
  have m := job_pair h hk g l p e.1 (fun t => n ⟨e,.inl t⟩)
  rw [ite_eq_left d] at m
  have j : chart h k i = .two .save := by
    rw [chart,Board.updated,alter,ite_eq_right u]
    exact m
  apply b k hk i l.le
  rw [j,Job.report,Duo.more]
  apply mem_union_right
  simp [knob,pathAt,p,axis_plus (face k),displaced,later]

end Endcap
end
end HP3D.Lower.Patch
