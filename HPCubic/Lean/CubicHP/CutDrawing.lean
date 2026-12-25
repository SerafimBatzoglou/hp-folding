module

public import CubicHP.CutContact

/-! A drawing pays its scheduled value if it reaches the centers and
realizes the local bonuses inside the two separate time intervals. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Scene
noncomputable section
open Circle Weave Finset

def WinsRow (c : Scene) (w : Word) (f : Line) (o : Bool) :=
  let a := c.mark w o 0
  Wins (fun i => f (a+i)) (c.finish w o - a)
    (fun i => letter w (c.zero w) (a+i)) (c.bonus o)

structure Drawn (c : Scene) (w : Word) (f : Line) : Prop where
  cycle : Circuit f (period w)
  place : c.Pinned w f
  earn : ∀ o, c.WinsRow w f o

variable {c : Scene} {w : Word} {f : Line}

namespace OK
variable (g : c.OK w)
include g

theorem row_clear (o : Bool) : c.finish w o + 1 < c.mark w o 0 + period w := by
  have v : c.finish w true < period w := g.small _ g.last_lt
  have a : c.mark w true 0 < c.finish w true :=
    g.mark_lt true (by have := g.pos; omega) g.last_lt
  have b := g.separated
  cases o <;> omega

theorem row_contacts (d : c.Drawn w f) (o : Bool) :
    ∃ E : Finset Weave.Edge, c.bonus o ≤ E.card ∧
      ∀ x ∈ E, c.mark w o 0 ≤ x.1 ∧ x.2 ≤ c.finish w o ∧
        Contact w (c.zero w) f x.1 x.2 := by
  let a := c.mark w o 0
  obtain ⟨s,p,h⟩ := d.earn o
  refine ⟨s.image (Weave.offset a),by rwa [card_image_of_injective _ (offset_injective a)],?_⟩
  intro x m
  obtain ⟨y,t,rfl⟩ := mem_image.mp m
  obtain ⟨l,z,r,v,q⟩ := h _ t
  have e : a ≤ c.finish w o := g.first_le _ g.last_lt
  have u : c.finish w o < period w := g.small _ g.last_lt
  have j : c.finish w o + 1 < a + period w := g.row_clear o
  change y.2 ≤ c.finish w o - a at l
  refine ⟨Nat.le_add_right _ _,show a+y.2 ≤ _ by omega,
    show a+y.2 < _ by omega,show a+y.1+1 < a+y.2 by omega,
    show a+y.2+1 < a+y.1+period w by omega,r,v,q⟩

theorem score (d : c.Drawn w f) : c.value ≤ (unroll d.cycle g.start_le).score := by
  obtain ⟨A,p,h⟩ := g.row_contacts d false
  obtain ⟨B,q,k⟩ := g.row_contacts d true
  have t := g.separated
  have left : Disjoint (c.links w) A := by
    rw [disjoint_left]
    intro x u v
    have := (g.split_link u).2
    have := (h x v).2.1
    omega
  have right : Disjoint (c.links w ∪ A) B := by
    rw [disjoint_left]
    intro x u v
    have := (k x v).1
    rcases mem_union.mp u with a|a
    · have := (g.split_link a).1
      omega
    have := (h x a).2.1
    have := (h x a).2.2.gap
    omega
  apply le_trans _ (unroll_score d.cycle g.start_le (c.links w ∪ A ∪ B) ?_)
  · rw [card_union_of_disjoint right,card_union_of_disjoint left]
    have := g.count_links
    unfold Schedule.value Schedule.demand
    omega
  intro x m
  rcases mem_union.mp m with a|a
  · rcases mem_union.mp a with u|u
    · exact g.contact d.place u
    exact (h x u).2.2
  exact (k x a).2.2

end OK
end
end CubicHP.Ratio.Slide.Scene
