module

public import CubicHP.CutGrid

/-! Turn all surviving center links into genuine contacts.
The exceptional endpoint pairs were removed in the grid definition,
so both the forward and the wrap gaps exceed one step. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Scene
noncomputable section
open Finset Circle Weave

def intact (c : Scene) :=
  Grid.intact c.n (fun a => c.s.dummy (c.pin false a)) (fun a => c.s.dummy (c.pin true a))

def times (c : Scene) (w : Word) (x : Grid.Pair) : Weave.Edge :=
  (c.mark w false x.1,c.mark w true x.2)

def links (c : Scene) (w : Word) := c.intact.image (c.times w)

def Pinned (c : Scene) (w : Word) (f : Line) :=
  ∀ o i, i < 2*c.n → f (c.mark w o i) = center (2*c.n) o i

def finish (c : Scene) (w : Word) (o : Bool) := c.mark w o (2*c.n-1)

variable {c : Scene} {w : Word} {f : Line} {o : Bool} {a b : ℕ}

namespace OK
variable (g : c.OK w)
include g

theorem last_lt : 2*c.n-1 < 2*c.n := by have := g.pos; omega

theorem initial_lt : 0 < 2*c.n := by have := g.pos; omega

theorem marked_le (o : Bool) (h : a < 2*c.n) : c.mark w o a ≤ c.finish w o := by
  rcases Nat.eq_or_lt_of_le (show a ≤ 2*c.n-1 by omega) with rfl|l
  · exact le_rfl
  exact (g.mark_lt _ l g.last_lt).le

theorem first_le (o : Bool) (h : a < 2*c.n) : c.mark w o 0 ≤ c.mark w o a := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le a) with rfl|l
  · exact le_rfl
  exact (g.mark_lt _ l h).le

theorem separated : c.finish w false < c.mark w true 0 := g.across g.last_lt g.initial_lt

theorem odd_gaps : (c.mark w true 0 - c.finish w false)%2 = 1 ∧
    (period w - c.finish w true)%2 = 1 := by
  have a : c.finish w false % 2 = 0 := g.even false g.last_lt
  have b : c.finish w true % 2 = 1 := g.even true g.last_lt
  have d : c.mark w true 0 % 2 = 1 := g.even true g.initial_lt
  have := period_even w
  have := g.separated
  have r : c.finish w true < period w := g.small true g.last_lt
  omega

theorem forward_gap (e : (a,b) ∈ Grid.links c.n) :
    c.mark w false a + 1 < c.mark w true b := by
  obtain ⟨x,y,u,_⟩ := Grid.span e
  rcases u with l|l
  · have := g.mark_lt false (show a < a+1 by omega) l
    have := g.across l y
    omega
  · have := g.across x g.initial_lt
    have := g.mark_lt true l y
    omega

theorem backward_gap (e : (a,b) ∈ Grid.links c.n) :
    c.mark w true b + 1 < c.mark w false a + period w := by
  obtain ⟨x,y,_,u⟩ := Grid.span e
  rcases u with l|l
  · have := g.mark_lt false l x
    have := g.small true y
    omega
  · have := g.mark_lt true (show b < b+1 by omega) l
    have := g.small true l
    omega

theorem contact (p : c.Pinned w f) {x : Weave.Edge} (e : x ∈ c.links w) :
    Contact w (c.zero w) f x.1 x.2 := by
  obtain ⟨⟨a,b⟩,m,rfl⟩ := mem_image.mp e
  obtain ⟨h,u,v⟩ := mem_filter.mp m
  obtain ⟨x,y,_,_⟩ := Grid.span h
  refine ⟨g.small true y,g.forward_gap h,g.backward_gap h,g.real false x u,g.real true y v,?_⟩
  change Adj (f (c.mark w false a)) (f (c.mark w true b))
  rw [p _ _ x,p _ _ y]
  exact Grid.adjacent h

theorem split_link {x : Weave.Edge} (e : x ∈ c.links w) :
    x.1 ≤ c.finish w false ∧ c.mark w true 0 ≤ x.2 := by
  obtain ⟨⟨a,b⟩,m,rfl⟩ := mem_image.mp e
  obtain ⟨x,y,_,_⟩ := Grid.span (mem_filter.mp m).1
  exact ⟨g.marked_le false x,g.first_le true y⟩

theorem inject (o : Bool) (x : a < 2*c.n) (y : b < 2*c.n) (e : c.mark w o a = c.mark w o b) :
    a = b := by
  rcases lt_trichotomy a b with l|l|l
  · exact ((g.mark_lt o l y).ne e).elim
  · exact l
  exact ((g.mark_lt o l x).ne e.symm).elim

theorem count_links :
    6*c.n ≤ (c.links w).card + c.debit := by
  have inj : Set.InjOn (c.times w) (c.intact : Set Grid.Pair) := by
    rintro ⟨i,j⟩ p ⟨k,l⟩ q e
    obtain ⟨a,b,_,_⟩ := Grid.span (mem_filter.mp p).1
    obtain ⟨d,r,_,_⟩ := Grid.span (mem_filter.mp q).1
    exact Prod.ext (g.inject false a d (congrArg Prod.fst e)) (g.inject true b r (congrArg Prod.snd e))
  rw [links,card_image_iff.mpr inj,Schedule.debit,← Nat.add_assoc]
  exact Grid.surviving g.pos _ _

end OK
end
end CubicHP.Ratio.Slide.Scene
