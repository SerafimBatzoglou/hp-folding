module

public import HP3D.SwapSpare

/-! The EXCHANGE event and its local consequences. A guarded single is available whether or not the reference pairing erases its requester. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Exchange
open Run Terminal

def unitGap : Test := fun a i => decide (Scan.gap a i = 1)
abbrev Single := sees unitGap
def guard (z : Scene) := Single z ∧ (D (before.go z) → ¬M (below.go (before.go z)))
def inner (z : Scene) := Mid z ∧ ¬M (ahead.go (below.go z))
def outer (z : Scene) := NL z ∧ ¬D (below.inverse.go z)
def event (z : Scene) := guard (below.go z) ∧ (inner z ∨ outer z)

theorem single_info {z : Scene} (p : Single z) : M z ∧ ¬D z ∧ sees positive z := by
  rw [Single,read_test,unitGap,decide_eq_true_eq] at p
  simp [M,D,read_test,missed,reserved,positive,Scan.miss,p]

theorem single_no : ∀ᶠ z in bulk, Single (below.go z) → ¬payable z ∧ ¬access z := by
  filter_upwards [below.via donation,zero_iff] with z d e h
  have m := single_info h
  have v : ¬F (below.go z) := fun a => m.2.1 (F_info a).1
  have p : ¬access z := fun a => a.elim (fun b => v b.1) (fun b => (d b).2.2 m.2.2)
  refine ⟨?_,p⟩
  rintro ((⟨_,u|u⟩|⟨_,u⟩)|b)
  · exact p u
  · exact v (FL_info u.1).1
  · exact p u
  exact p (e.mp b).2.2.2

theorem flags : ∀ᶠ z in bulk, event z → D z ∧ ¬S z ∧ blocked z ∧
    ¬blocked (ahead.go z) ∧ (¬F z ∨ ¬D (below.inverse.go z)) := by
  filter_upwards [mid_iff,late_iff,late_no_head,long_partner,long_iff,forward,
    blocked_iff,ahead.via blocked_iff] with z m l n p q w b t h
  have u := (single_info h.1.1).1
  rcases h.2 with g|g
  · obtain ⟨y,a⟩ := m.mp g.1
    have d := (l.mp y).1
    exact ⟨d,p a,b.mpr ⟨d,u⟩,fun v => g.2 (w ▸ (t.mp v).2),.inl (n y)⟩
  obtain ⟨d,f,r⟩ := q.mp g.1
  exact ⟨d,f,b.mpr ⟨d,u⟩,fun v => r (t.mp v).1,.inr g.2⟩

theorem unused_event : ∀ᶠ z in bulk, event z → ¬erased z → ¬payable z ∧ remainder z = 9 := by
  filter_upwards [flags,single_no,balance_at,erase_iff] with z f t g b m w
  obtain ⟨_,s,d,a,_⟩ := f m
  refine ⟨(t m.1.1).1,?_⟩
  rw [g,ite_eq_left (And.intro d a)]
  by_cases c : canceled z
  · simp [s,c]
  have p : erased (before.go z) := not_not.mp (fun v => w (b.mpr ⟨⟨d,c⟩,v⟩))
  simp [c,p,award,s]

theorem guard_passes : ∀ᶠ z in bulk, guard z → ¬blocked (before.go z) := by
  filter_upwards [before.via blocked_iff] with z b h v
  exact h.2 (b.mp v).1 (b.mp v).2

end Exchange
end Scene
end
end HP3D.Profile
