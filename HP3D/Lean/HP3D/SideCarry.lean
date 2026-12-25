module

public import HP3D.SideTests

/-! Move an unpaid half-credit one column forward. No full credit can use that destination. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Run

open Way
variable {z : Scene}

theorem flat_ready (e : erased z) (n : ¬F z) (d : erased ((other flat).go z)) :
    paidSide z := .inl ⟨⟨e,d,fun p => n p.1⟩,by simp⟩

theorem tilt_ready (e : erased z) (n : ¬F z) (d : erased ((other tilt).go z)) :
    paidSide z := .inr ⟨⟨e,d,fun p => n p.1⟩,by simp⟩

theorem normal_pay : ∀ᶠ z in bulk, regular z → anyTest ((other flat).go z) →
    erased z → paidSide z := by
  filter_upwards [exclusions,(other flat).via any_info,tilt_eq] with z s q t h a e
  rcases q a with b|⟨_,b⟩
  · exact flat_ready e (s.2 h) b
  rw [← t] at b
  exact tilt_ready e (s.2 h) b

theorem strong_pay : ∀ᶠ z in bulk, strong z → paidSide z := by
  filter_upwards [anchored,normal_pay,first_info,(other flat).via regular_info,tilt_eq]
    with z n p f r t h
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact p (.inl a) b (n a)
  have e := (f a).1
  rcases r b with ⟨q,v⟩|⟨_,q,v⟩
  · exact .inl ⟨⟨e,q,fun m => v m.2⟩,by simp⟩
  rw [← t] at q v
  exact .inr ⟨⟨e,q,fun m => v m.2⟩,by simp⟩

theorem carried : ∀ᶠ z in bulk, carry z → paidSide (ahead.go z) ∧ ¬strong (ahead.go z) := by
  filter_upwards [double_info,advance_eq,(other flat).via any_info,
    below.via more_iff,ahead.via (below.via fresh_info),ahead.via backward,
    ahead.undo] with z d e a p t f g h
  obtain ⟨_,l,n⟩ := (d h.1.1).2.2.resolve_left h.2
  have m := (p.mp h.1.1.2).1.1
  change before.go (ahead.go z) = z at g
  constructor
  · rcases a h.1.2 with r|⟨r,_⟩
    · exact tilt_ready l n (by rw [e.2]; exact r)
    exact flat_ready l n (by rw [e.1]; exact r)
  rintro (b|b)
  · have u := (t b.1.2).2
    rw [← f,g] at u
    exact u m
  exact n b.1.1

def direct (z : Scene) := weak z ∧ erased z
theorem safe_budget : ∀ᶠ z in bulk, 2*flag strong z + flag direct z +
    flag carry (before.go z) ≤ 2*flag paidSide z := by
  filter_upwards [strong_pay,normal_pay,before.via carried,before.undo,exclusions]
    with z a b c e f
  change ahead.go (before.go z) = z at e
  rw [e] at c
  have d (v : direct z) := b (.inr v.1.1) v.1.2 v.2
  have g (v : strong z) : ¬direct z := by
    intro t
    rcases v with v|v
    · exact f.1 v.1 t.1.1
    exact f.2 (.inr t.1.1) v.1.1
  by_cases r : strong z
  · have t := mt (fun (h : carry (before.go z)) => (c h).2) (not_not.mpr r)
    simp [flag,a r,g r,r,t]
  rw [flag_off r]
  by_cases p : paidSide z
  · rw [flag_on p]; linarith only [flag_le direct z,flag_le carry (before.go z)]
  have t : ¬carry (before.go z) := fun h => p (c h).1
  simp [flag,p,t,mt d p]

end Run
end Scene
end
end HP3D.Profile
