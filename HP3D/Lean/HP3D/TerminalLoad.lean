module

public import HP3D.Restoration

/-! The unused target directions and noninitial source bound the cost of a terminal restoration. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

open Way
namespace Bond

theorem incoming_start (k : Bond) : ∀ᶠ z in bulk, ¬F z → k.incoming z ≤ 1 := by
  filter_upwards [k.step.inverse.undo] with z e h
  rw [Move.inv_inv] at e
  unfold incoming
  rw [k.noninitial (by rw [e]; exact fun v => h v.2)]
  exact flag_le ..

theorem outgoing_end : ∀ᶠ z in bulk, ¬F z → ¬D (ahead.go z) → ¬Run.Late (below.go z) →
    direct.due z = 0 ∧ oblique.due z = 0 := by
  filter_upwards with z a b c
  have h : ¬Run.fromRow z := by simp [Run.fromRow,a,b,c]
  rw [direct.noninitial (fun t => a t.1),oblique.noninitial (fun t => a t.1)]
  exact ⟨flag_off (fun v => h v.1),flag_off (fun v => h v.1)⟩

theorem terminal : ∀ᶠ z in bulk, ¬F z → ¬D (ahead.go z) → ¬Run.Late (below.go z) →
    ¬T (below.go z) → load z ≤ 4 := by
  filter_upwards [direct.incoming_start,oblique.incoming_start,outgoing_end] with z d e g a b c t
  have u (w : Way) : due (opposite w) z ≤ 1 := by
    rw [(opposite w).noninitial (fun v => a v.1)]
    exact flag_le ..
  have k : due (opposite high) z = 0 := by
    rw [(opposite high).noninitial (fun v => a v.1)]
    exact flag_off (fun v => ((v.2 rfl).1).elim a t)
  obtain ⟨m,n⟩ := g a b c
  unfold load
  linarith only [m,n,k,d a,e a,u flat,u tilt]

theorem terminal_loss (L : Limit) (p : Event)
    (h : ∀ᶠ z in bulk, p z → ¬F z ∧ ¬D (ahead.go z) ∧ ¬Run.Late (below.go z) ∧ ¬T (below.go z)) :
    total L due ≤ total L (survive p) + 8*prob L p := by
  have m := Fixed.flag p
  have v := compare L (fixed_gate p load_fixed) (m.scale 4) (by
    filter_upwards [h,terminal] with z t u
    by_cases e : p z
    · obtain ⟨a,b,c,d⟩ := t e
      simpa [gate,flag,e] using u a b c d
    simp [gate,flag,e])
  rw [scale L m] at v
  unfold prob
  linarith only [restore_loss L p,v]

end Bond
end Scene
end
end HP3D.Profile
