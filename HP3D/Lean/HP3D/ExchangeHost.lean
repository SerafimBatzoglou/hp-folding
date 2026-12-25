module

public import HP3D.ExchangeTests

/-! Guarded singles start their own jobs. A free successor has no denial in the updated plan. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Exchange
open Run Terminal

def quietAt (z : Scene) := ∀ i < z.s.size z.i.1, (z.s.frame z.i.1).port i = z.i.2 →
  ¬(Endcap.row z.fits z.i.1).deniedAt i

theorem no_denial : ∀ᶠ z in bulk, ¬blocked z → quietAt z := by
  filter_upwards [interior,blocked_iff,target_read] with z e u m n i l b d
  have hk := (index_ok e).1
  have t := ((Endcap.denied z.fits hk i).mp d).1
  rw [Release.denied_at z.fits hk (inner_ok e) l b,
    Bool.and_eq_true,decide_eq_true_eq] at t
  have f : ¬M (below.go z) := fun v => n (u.mpr ⟨t.1,v⟩)
  rw [M,m,Bool.not_eq_true] at f
  have q : receives z.s z.a z.r z.i.1 z.i.2 :=
    ⟨active_ok e,(inner_ok e).1,.inl f⟩
  have a := t.2
  simp [Release.order,instructions,q] at a
  split_ifs at a

theorem not_used : ∀ᶠ z in bulk, ¬blocked z →
    ¬Release.paired z.fits z.i.1 z.i.2 := by
  filter_upwards [interior,erase_iff] with z v t g e
  have m : ¬Release.vacancy z.s z.a z.r z.i.1 z.i.2 := fun h =>
    g (Release.at_head z.fits (index_ok v).1 (.inr (.inr (.inr h)))).1
  exact g (t.mp ⟨e,m⟩).1.1

theorem single_job : ∀ᶠ z in bulk, guard z →
    ∀ j < z.s.size z.i.1, (z.s.frame z.i.1).port j = z.i.2 →
    (Endcap.row z.fits z.i.1).job j = .one .one := by
  filter_upwards [interior,before.via not_used,guard_passes,before_eq,no_denial,blocked_iff]
    with z v e g p n r h j l b
  have hk := (index_ok v).1
  have a := e (g h)
  simp only [Move.go,p.1,p.2] at a
  have u : (Endcap.row z.fits z.i.1).used j = false := by
    rw [← Bool.not_eq_true]
    cases j with
    | zero => simp [Line.used]
    | succ j =>
      intro t
      exact a ((Release.paired_before z.fits l b).mpr ((Endcap.used z.fits hk _).mp t).1)
  have m := n (fun f => (single_info h.1).2.1 (r.mp f).1) j l b
  have d := h.1
  rw [Single,sees,z.s.lookup_eq z.fits hk (inner_ok v).1 l b,unitGap,decide_eq_true_eq] at d
  have y : Scan.gap (Endcap.row z.fits z.i.1).a j = 1 :=
    (at_gap z.fits (Endcap.policy z.fits) hk l).trans d
  have q : (Endcap.row z.fits z.i.1).n = z.s.size z.i.1 :=
    sized z.fits (Endcap.policy z.fits) hk
  simp [Line.job,u,q,l.ne,m,Line.single,y]

end Exchange
end Scene
end
end HP3D.Profile
