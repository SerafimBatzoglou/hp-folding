module
public import Ratio.Select
public import Ratio.Layout

/-! Finite cases are tabulated by gap flags, never by the actual P lengths.
Keep a single orientation and sufficient credit for both comparisons. -/
@[expose] public section
namespace Ratio

def EitherPlan (w : Flags) (s : ℕ) :=
  ∃ b : Plan, b.Valid w s ∨ b.Valid w.reverse s

def ShortPlan (w : Flags) :=
  ∃ s, EitherPlan w s ∧ 2 * upper w ≤ 3 * s

theorem Paid.compare {w : Flags} {s : ℕ} (p : Paid w s) : 2 * upper w ≤ 3 * s := by
  have h : upper w ≤ ceiling w := by unfold upper; split; exact min_le_left _ _; exact le_rfl
  unfold ceiling at h
  unfold Paid at p
  omega

theorem Layout.short {b : Layout} (h : b.check) (rev : Bool) : ShortPlan (b.flags rev) := by
  obtain ⟨valid,f,r⟩ := b.checked h
  cases rev with
  | false => exact ⟨b.credit,⟨b.plan,Or.inl valid⟩,f⟩
  | true =>
    refine ⟨b.credit,⟨b.plan,Or.inr ?_⟩,r⟩
    simpa [flags]

def ShortTable := ∀ w : Flags, w ≠ [] → w.length ≤ 71 → ShortPlan w

variable {ι α σ : Type} {G : Graph ι} {F : Graph σ}
  (L : Graph.Lift F G) (M : F.Physical)

include L M in
theorem Graph.Lift.short {w : Flags} {s : ℕ} (h : G.Accept G.start w s)
    (p : 2 * upper w ≤ 3 * s) : ShortPlan w := by
  obtain ⟨b,v⟩ := M.plan (L.accept h)
  exact ⟨s,⟨b,Or.inl v⟩,p⟩

include L M in
theorem Graph.Lift.short_reverse {w : Flags} {s : ℕ} (h : G.Accept G.start w.reverse s)
    (p : 2 * upper w ≤ 3 * s) : ShortPlan w := by
  obtain ⟨b,v⟩ := M.plan (L.accept h)
  exact ⟨s,⟨b,Or.inr v⟩,p⟩

include L M in
theorem Profiles.Layers.table {P : Profiles G α} (B : P.Layers) (check : B.Check ShortPlan) :
    ShortTable := by
  intro w ne le
  rcases B.partition check w ne le with direct | ⟨s,h,pay⟩
  · exact direct
  · exact L.short M h pay.compare

theorem ShortTable.both (table : ShortTable) {w : Flags} (le : w.length ≤ 71)
    {s : ℕ} {b : Plan} (valid : b.Valid w s) (rate : Rate w s) :
    ∃ t, EitherPlan w t ∧ Rate w t ∧ (w ≠ [] → 2 * upper w ≤ 3 * t) := by
  by_cases e : w = []
  · exact ⟨s,⟨b,Or.inl valid⟩,rate,fun h => (h e).elim⟩
  obtain ⟨u,plan,ok⟩ := table w e le
  by_cases h : s ≤ u
  · exact ⟨u,plan,by unfold Rate at *; omega,fun _ => ok⟩
  · exact ⟨s,⟨b,Or.inl valid⟩,rate,fun _ => by omega⟩

theorem score_of_credit {l r t : ℕ} {ns : List ℕ} {f : Fold (spell l ns r)}
    (credit : t ≤ f.score) (rate : Rate (ns.map flag) t)
    (finite : (ns.map flag).length ≤ 71 → ns.map flag ≠ [] → 2 * upper (ns.map flag) ≤ 3*t)
    (g : Fold (spell l ns r)) : Guarantee f.score g.score := by
  cases ns with
  | nil => rw [g.small (by simp)]; unfold Guarantee; omega
  | cons n ns =>
    apply rate_conclusion g.conflict_gaps (by unfold Rate at *; omega)
    intro le
    have := finite le (by simp)
    have := g.upper_bound
    omega

end Ratio
