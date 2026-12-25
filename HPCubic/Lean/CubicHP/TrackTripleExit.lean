module

public import CubicHP.TrackNarrowTime

/-! Extend a three-gap certificate by a contact from the second pin
to the penultimate vertex. The last detour need not have positive
height when this extra contact is not requested. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Ribbon
open Weave Elastic

structure Request (s : Board) (u d n k : ℕ) : Prop where
  ok : s.OK
  width : s.width = 3
  first : s.time 1 = u
  second : s.time 2 = d
  duration : s.duration = n
  budget : s.charge ≤ k ∨ (s.charge ≤ k+1 ∧ d+4 ≤ n ∧ s.H d ∧ s.H (n-1))

variable {s : Board} {u d n k p q : ℕ} {l : Trace} {hot : List ℕ} {es : List Edge}

theorem Request.draw (r : Request s u d n k) (free : Bool)
    (ok : check 3 (shape l) hot es) (ready : Ready l) (pay : k ≤ es.length)
    (len : Elastic.width l = n)
    (one : tick l p = u) (x : site 3 (shape l) p = Board.diag 1)
    (two : tick l q = d) (y : site 3 (shape l) q = Board.diag 2)
    (prev : tick l (q+1) = n-1) (z : site 3 (shape l) (q+1) = (2,3,0))
    (bound : ∀ j ∈ hot, j ≤ q) (marks : Hot s.H l hot) :
    s.Draw free (paint 3 l) := by
  let base : Board := {s with H := fun i => s.H i ∧ i ≤ d, due := fun i => if i = 0 then 0 else k}
  have v : base.OK := by
    refine ⟨r.ok.first,rfl,r.ok.strict,r.ok.even,?_⟩
    intro i j a _
    simp only [base]; split_ifs <;> omega
  have c : base.charge = k := by simp [Board.charge,base,r.width]
  have a : Hot base.H l hot :=
    fun i h => ⟨marks i h,((tick_strict l).monotone (bound i h)).trans_eq two⟩
  have g := three (s := base) (p := p) (q := q) ok ready v free r.width
    (r.duration.trans len.symm) ⟨r.first.trans one.symm,x⟩ ⟨r.second.trans two.symm,y⟩
    a (c.le.trans pay)
  refine ⟨g.run,g.zone,g.pins,?_⟩
  obtain ⟨E,m,h⟩ := g.score
  rw [c] at m
  have e : Wins (paint 3 l) d s.H k := by
    refine ⟨E,m,?_⟩
    intro j b
    obtain ⟨_,gap,f,t,adj⟩ := h j b
    exact ⟨t.2,gap,f.1,t.1,adj⟩
  rw [r.duration]
  rcases r.budget with b|⟨b,w,f,t⟩
  · have a : d < n := by
      rw [← r.second,← r.duration,Board.duration]
      exact r.ok.strict (by rw [r.width]; decide) le_rfl
    obtain ⟨F,m,h⟩ := e.extend (g := paint 3 l) a.le (fun _ _ => rfl)
    exact ⟨F,b.trans m,h⟩
  have last : Hit (paint 3 l) n s.H (d,n-1) := by
    apply hit_intro (by omega) (by omega) f t
    rw [← two,← prev,tick_site,tick_site,y,z]
    decide
  obtain ⟨F,m,h⟩ := e.late (fun _ _ => rfl) (by omega) (by omega) last
  exact ⟨F,b.trans m,h⟩

theorem shift_H {H : ℕ → Prop} {a b : ℕ} (h : H a) (e : b = a) : H b := e.symm ▸ h

end CubicHP.Ratio.Slide.Ribbon
