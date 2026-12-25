module

public import FccHP.Corner

/-! Complete classification of a good FCC boundary star and the two ends of a bend. -/
@[expose] public section
namespace FccHP
variable {w : Word} {x y a b : Site}

/-- The entire central edge and its four common neighbors, viewed at x. -/
def fan (x y : Site) := insert y (common x y)

theorem fan_card (e : Adj x y) : (fan x y).card = 5 := by
  have n : y ∉ common x y := fun h => adj_irrefl _ (mem_common.mp h).2
  rw [fan, Finset.card_insert_of_notMem n, four_common e]

theorem Tet.of_edge (h : Adj x y) : ∃ a b, Tet x y a b := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (common x y).card by rw [four_common h]; decide)
  exact ⟨a,complete_triangle h (mem_common.mp ha).1 (mem_common.mp ha).2⟩

namespace Fold
variable {f : Fold w}

def Profile (f : Fold w) (x y : Site) :=
  f.opps x = {y} ∨ (∃ a b, Tet x y a b ∧ f.opps x = {y,a,b}) ∨ f.opps x = fan x y

theorem Clear.types (g : f.Clear x) (o : y ∈ f.opps x) :
    ∃ u ∈ f.marks x, f.Profile x u := by
  obtain ⟨u,m,h⟩ := g.central o
  obtain ⟨a,b,q⟩ := Tet.of_edge (mark_adj m)
  obtain ⟨z,t,d⟩ := q.other
  have classify (p : Site) : p ∈ f.opps x ↔ p = u ∨
      (f.Opp x a ∧ (p = a ∨ p = b)) ∨ (f.Opp x z ∧ (p = z ∨ p = t)) := by
    constructor
    · intro hp
      obtain ⟨xp,op⟩ := f.mem_opps.mp hp
      rcases h p hp with e|up
      · exact Or.inl e
      rcases d.cases (mem_common.mpr ⟨xp,up⟩) with rfl|rfl|rfl|rfl
      · exact .inr (.inl ⟨op,.inl rfl⟩)
      · exact .inr (.inl ⟨g.pair q.flip (mark_opp m) op,.inr rfl⟩)
      · exact .inr (.inr ⟨op,.inl rfl⟩)
      · exact .inr (.inr ⟨g.pair d.second.flip (mark_opp m) op,.inr rfl⟩)
    · rintro (rfl|⟨ha,rfl|rfl⟩|⟨hz,rfl|rfl⟩)
      · exact f.marks_subset x m
      · exact f.mem_opps.mpr ⟨q.xa,ha⟩
      · exact f.mem_opps.mpr ⟨q.xb,g.pair q (mark_opp m) ha⟩
      · exact f.mem_opps.mpr ⟨d.second.xa,hz⟩
      · exact f.mem_opps.mpr ⟨d.second.xb,g.pair d.second (mark_opp m) hz⟩
  refine ⟨u,m,?_⟩
  by_cases ha : f.Opp x a <;> by_cases hz : f.Opp x z
  · right; right
    ext p
    rw [classify, fan, Finset.mem_insert]
    constructor
    · rintro (rfl|⟨_,rfl|rfl⟩|⟨_,rfl|rfl⟩)
      · exact .inl rfl
      · exact .inr q.left
      · exact .inr q.right
      · exact .inr d.second.left
      · exact .inr d.second.right
    · rintro (e|c)
      · exact .inl e
      rcases d.cases c with e|e|e|e
      · exact .inr (.inl ⟨ha,.inl e⟩)
      · exact .inr (.inl ⟨ha,.inr e⟩)
      · exact .inr (.inr ⟨hz,.inl e⟩)
      · exact .inr (.inr ⟨hz,.inr e⟩)
  · exact .inr (.inl ⟨a,b,q,by ext p; rw [classify]; simp [ha,hz]⟩)
  · exact .inr (.inl ⟨z,t,d.second,by ext p; rw [classify]; simp [ha,hz]⟩)
  · exact .inl (by ext p; rw [classify]; simp [ha,hz])

theorem Clear.degrees (g : f.Clear x) (o : y ∈ f.opps x) :
    (f.opps x).card = 1 ∨ (f.opps x).card = 3 ∨ (f.opps x).card = 5 := by
  obtain ⟨u,m,h|⟨a,b,q,h⟩|h⟩ := g.types o
  · exact .inl (by rw [h,Finset.card_singleton])
  · exact .inr (.inl (by rw [h]; simp [Adj.ne q.ya,Adj.ne q.yb,Adj.ne q.ab]))
  · exact .inr (.inr (by rw [h,fan_card (mark_adj m)]))

theorem Clear.bend (gx : f.Clear x) (gy : f.Clear y) (e : Adj x y) :
    f.opps x = {y} ↔ f.opps y = fan y x := by
  constructor
  · intro one
    have o : y ∈ f.opps x := by rw [one]; exact Finset.mem_singleton_self _
    have sub : fan y x ⊆ f.opps y := by
      intro t ht
      rw [fan, Finset.mem_insert] at ht
      rcases ht with rfl|h
      · exact f.opps_symm o
      obtain ⟨yt,xt⟩ := mem_common.mp h
      rcases (f.mem_opps.mp o).2.either t with u|u
      · have h' := f.mem_opps.mpr ⟨xt,u⟩
        rw [one,Finset.mem_singleton] at h'
        exact ((Adj.ne yt) h'.symm).elim
      · exact f.mem_opps.mpr ⟨yt,u⟩
    symm
    apply Finset.eq_of_subset_of_card_le sub
    rw [fan_card (adj_symm e)]
    have card := gy.degrees (f.opps_symm o)
    omega
  · intro all
    have o : y ∈ f.opps x := f.opps_symm (by rw [all]; exact Finset.mem_insert_self _ _)
    have avoid : ∀ u ∈ f.opps x, ¬ Adj y u := by
      intro u hu yu
      have c : u ∈ f.opps y := by
        rw [all]
        exact Finset.mem_insert_of_mem (mem_common.mpr ⟨yu,(f.mem_opps.mp hu).1⟩)
      exact (f.mem_opps.mp o).2.not_both (f.mem_opps.mp hu).2 (f.mem_opps.mp c).2
    obtain ⟨z,mz,h⟩ := gx.central o
    have eq : y = z := (h y o).resolve_right fun a => avoid z (f.marks_subset x mz) (adj_symm a)
    subst z
    ext t
    rw [Finset.mem_singleton]
    exact ⟨fun ht => (h t ht).resolve_right (avoid t ht), fun e => e.symm ▸ o⟩

end Fold
end FccHP
