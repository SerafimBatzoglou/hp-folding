module

public import HP3D.Queries

/-! Quantitative approximation of a joint event with arbitrary fixed row offsets. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology
namespace Scene.Query

variable {l : List Query} {t : Sample} {h : 6 ≤ t.n} {i : Ix}

theorem good (L : Limit) (u : List Query) : ∀ᶠ t in L.net, ready u t := by
  induction u with
  | nil => simp [ready]
  | cons p l ih =>
    filter_upwards [ih,L.small (oriented false p.test),L.small (oriented true p.test)]
      with t s a b q e c
    rcases List.mem_cons.mp e with rfl|v
    · cases c <;> assumption
    exact s q v c

theorem bounds (u : List Query) (t : Sample) (b : Bool) :
    0 ≤ weight u t.overall b ∧ weight u t.overall b ≤ 1 := by
  induction u with
  | nil => simp [weight]
  | cons q u ih =>
    have r : 0 ≤ rate t.overall b q ∧ rate t.overall b q ≤ 1 := mean_bounds ..
    rw [show weight (q::u) t.overall b = rate t.overall b q * weight u t.overall b
      by simp [weight]]
    exact ⟨mul_nonneg r.1 ih.1,(mul_le_of_le_one_left ih.1 r.2).trans ih.2⟩

theorem cost (L : Limit) (u : List Query) (b : Bool) :
    Tendsto (fun t : Sample => weight u t.overall b) L.net (𝓝 (weight u L.rate b)) := by
  induction u with
  | nil => simp [weight]
  | cons q u ih =>
    have e (r : Test → ℝ) : weight (q::u) r b = r (oriented (q.atMove.scan b) q.test) *
        weight u r b := by simp [weight,rate]
    simp only [e]
    exact (L.tends _).mul ih

theorem query_fit {q : Query} (r : ready l t)
    (e : inside (margin l) (t.scene h t.emptyShifts i)) (b : q ∈ l) :
    Probe.fit t h (site i q) := by
  have m := q.atMove.safe (reach e b)
  change away (t.sheet h t.emptyShifts) (q.atMove.here i) 2 at m
  have u := m.2.1
  change (q.atMove.here i).1+2 < 2*t.n at u
  change (q.atMove.here i).1 < 2*t.n ∧
    (t.sheet h t.emptyShifts).band (q.atMove.here i).2 ∧
      t.Good (oriented (odd (q.atMove.here i).1) q.test)
  exact ⟨by omega,by unfold away at m; unfold band; omega,r q b _⟩

theorem probes_ready (r : ready l t)
    (e : inside (margin l) (t.scene h t.emptyShifts i)) :
    ∀ p ∈ l.map (site i), Probe.fit t h p := by
  intro p a
  obtain ⟨q,b,rfl⟩ := List.mem_map.mp a
  exact query_fit r e b

theorem rows_distinct (v : free l) (e : inside (margin l) (t.scene h t.emptyShifts i)) :
    ((l.map (site i)).map Probe.row).Nodup :=
  Eq.mp (congrArg (fun x => ((l.map (site x)).map Probe.row).Nodup)
    (show (t.scene h t.emptyShifts i).i = i from rfl)) (distinct e v)

theorem raw_approx (w : ∀ p ∈ l.map (site i), Probe.fit t h p)
    (n : ((l.map (site i)).map Probe.row).Nodup) :
    |expect (fun d => Probe.prod (Probe.seen t h d) (l.map (site i))) -
      Probe.prod (Probe.price t.overall) (l.map (site i))| ≤
      (2*l.length)*(1/(t.n:ℝ)) := by
  have a := Probe.approx (l:=l.map (site i)) (t:=t) (h:=h) w n
  rw [List.length_map] at a
  exact a

theorem approx (v : free l) (r : ready l t)
    (e : inside (margin l) (t.scene h t.emptyShifts i)) :
    |expect (fun d => flag (occurs l) (t.scene h d i)) - weight l t.overall (odd i.1)| ≤
      (2*l.length)*(1/(t.n:ℝ)) := by
  have p : Probe.prod (Probe.price t.overall) (l.map (site i)) =
      weight l t.overall (odd i.1) := priced e _
  have g := funext fun d => realize t h i d l
  rw [g,← p]
  exact raw_approx (probes_ready r e) (rows_distinct v e)

theorem cell_error (v : free l) (r : ready l t) (h : 6 ≤ t.n) (w : i ∈ t.cells) :
    |expect (fun d => flag (occurs l) (t.scene h d i)) - weight l t.overall (odd i.1)| ≤
      (2*l.length)*(1/(t.n:ℝ)) + t.strip (margin l) i := by
  by_cases e : inside (margin l) (t.scene h t.emptyShifts i)
  · exact le_add_of_le_of_nonneg (approx v r e) (t.strip_nonneg ..)
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  apply le_trans _ (le_add_of_nonneg_of_le (by positivity) (t.strip_full h _ _ _ w e))
  have a : expect (fun d => flag (occurs l) (t.scene h d i)) ≤ expect (fun _ : t.Shifts => 1) :=
    expect.mono fun _ => by unfold flag; split <;> norm_num
  have b : expect (fun _ : t.Shifts => 0) ≤ expect (fun d => flag (occurs l) (t.scene h d i)) :=
    expect.mono fun _ => by unfold flag; split <;> norm_num
  rw [expect.const] at a b
  have q := bounds l t (odd i.1)
  exact abs_le.mpr ⟨by linarith only [q,b],by linarith only [q,a]⟩

end Scene.Query
end
end HP3D.Profile
