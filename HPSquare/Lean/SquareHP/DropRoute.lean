module

public import SquareHP.DropRoom

/-! The entire departure, final return and upper bend are read on
    one printed spacer. The lower bend uses only the second spacer. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {S : Regions}

theorem drop_touch (room : ∀ r, r ≤ 4 → ∀ p, S r p → A.highZone r p) :
    Touch P.finalPrefix S (eastPort A.gateR A.lastY) := by
  apply P.prefix_run.last_touch
  intro r i s j p a b
  have w := P.prefix_room i a
  have z := room s j p b
  have e := le_antisymm w.2.1 z.2.1
  exact Prod.ext e (z.2.2.2.2 (e.trans_lt A.drop_limits.1))

theorem drop_route :
    ∃ R, Spelled (A.plan.timer 10) P.sacrificed (A.endAt A.lastObj)
      (A.plan.startRank 10 A.s.groups) (P.endPort A.lastObj)
      (eastPort (A.mobileW-3422) A.portY) R ∧
      ∀ r, r ≤ 4 → ∀ p, R r p → P.finalPrefix r p ∨ A.rightZone (A.mobileW-3422) r p := by
  obtain ⟨⟨n,U,u,e,a⟩,⟨V,v,b⟩⟩ := P.drop_bends
  have l := (P.prefix_run.join u (P.drop_touch a)).recost (m := fun _ => A.s.J.toNat) e
  have h (r) (i : r ≤ 4) (p) (w : mergeSites P.finalPrefix U r p) :
      A.dropY < p.2 ∨ p = southPort A.dropX A.dropY r := by
    rcases w with w|w
    · have := (P.prefix_room i w).2.2.1
      have := A.levels_room
      left
      unfold Instance.dropY
      omega
    exact (a r i p w).1
  obtain ⟨M,t,q⟩ := A.outer_join (j := A.s.groups) (.inr rfl) P.sacrificed l v h
    (fun r i p w => (b r i p w).1) (west_rack _ _) (east_rack _ _)
  rw [A.outer_last] at t
  refine ⟨_,t,?_⟩
  intro r i p w
  rcases w with ((w|w)|w)|w
  · exact .inl w
  · exact .inr (A.high_zone i (a r i p w))
  · exact .inr (A.marks_zone (q r i p w) r)
  exact .inr (A.low_zone (b r i p w))

theorem right_port :
    ∃ R, Spelled (A.plan.timer 10) P.sacrificed (A.endAt A.lastObj)
      (A.plan.finish 10) (P.endPort A.lastObj) (eastPort A.mobileW A.portY) R ∧
      ∀ r, r ≤ 4 → ∀ p, R r p → P.finalPrefix r p ∨ A.rightZone A.mobileW r p := by
  obtain ⟨R,t,g⟩ := P.drop_route
  have k := A.trailing_line P.sacrificed A.mobileW A.portY
  have mono (r : ℕ) (_ : r ≤ 4) := (A.plan.timer_mono 10 r).monotone
  have l : A.gateR < A.mobileW-3422 := by have := A.drop_limits; omega
  have touch : Touch R (eastLine (A.mobileW-3422) A.mobileW A.portY)
      (eastPort (A.mobileW-3422) A.portY) := by
    apply (k.paths mono).first_touch
    intro r i s j p a b
    rcases g r i p a with w|w
    · exact (l.not_ge (b.2.1.trans (P.prefix_room i w).2.1)).elim
    exact w.2.2.2.2.2 (le_antisymm w.2.1 b.2.1)
  refine ⟨_,t.join k mono touch,?_⟩
  intro r i p a
  rcases a with a|a
  · rcases g r i p a with w|⟨x,y,h,j,v,_⟩
    · exact .inl w
    exact .inr ⟨x,by omega,h,j,v,fun e => by omega⟩
  exact .inr (A.tail_zone i a)

end SquareHP.Rails.Instance.Assignment
