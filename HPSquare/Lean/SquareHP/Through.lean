module

public import SquareHP.Footprint

/-! Charge a failed extension from a shared middle site to an unshared
    site in the same contact component. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open scoped Classical
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
    {x : HPos B.schedule.tape.word} {a b m o : ℕ}

def Through (x : HPos B.schedule.tape.word) (b o : ℕ) : Prop :=
  ∃ y z, B.lineNo y = b ∧ B.lineNo z = o ∧ f.graph.Adj x y ∧ f.graph.Adj y z

noncomputable def shared (m b a : ℕ) := B.pool m ∩ (B.hit f b ∩ B.hit f a)

theorem mem_shared : x ∈ B.shared f m b a ↔ B.lineNo x = m ∧ x ∈ B.hit f b ∧ x ∈ B.hit f a := by
  rw [shared,Finset.mem_inter,B.mem_pool,Finset.mem_inter]

theorem unshared (m b a : ℕ) :
    (B.pool m \ B.shared f m b a).card ≤
      (B.pool m \ B.hit f b).card + (B.pool m \ B.hit f a).card := by
  have h : B.pool m \ B.shared f m b a ⊆ (B.pool m \ B.hit f b) ∪ (B.pool m \ B.hit f a) := by
    intro i hi
    obtain ⟨r,ne⟩ := Finset.mem_sdiff.mp hi
    by_cases z : i ∈ B.hit f b
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨r,fun w =>
        ne ((B.mem_shared f).mpr ⟨B.mem_pool.mp r,z,w⟩)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨r,z⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem extension_cost (low : 672*(s.ceiling-f.score) < s.mobile) (fl : Flank b m o)
    (ne : b ≠ a) (hx : x ∈ B.shared f m b a) (blocked : ¬ B.Through f x b o) :
    ∃ z ∈ B.pool m \ B.hit f a, f.graph.connectedComponentMk z = f.graph.connectedComponentMk x := by
  obtain ⟨r,h,k⟩ := (B.mem_shared f).mp hx
  have dx := B.paired_full f ne h k
  obtain ⟨y,t,dy,edge⟩ := (B.mem_hit f).mp h
  obtain ⟨z,e,diff⟩ := f.other dy edge
  have rz : B.lineNo z = m := (B.sides_of f low fl t e).resolve_right
    (fun g => blocked ⟨y,z,t,g,edge.symm,e⟩)
  have eq := (B.adj_comp f e).symm.trans (B.adj_comp f edge)
  have hz : z ∈ B.hit f b := (B.mem_hit f).mpr ⟨y,t,dy,e⟩
  have miss : z ∉ B.hit f a := fun ha =>
    diff (B.unique_full f (B.paired_full f ne hz ha) dx (rz.trans r.symm) eq)
  exact ⟨z,Finset.mem_sdiff.mpr ⟨B.mem_pool.mpr rz,miss⟩,eq⟩

noncomputable def blocked (m b a o : ℕ) :=
  (B.shared f m b a).filter fun x => ¬ B.Through f x b o

theorem blocked_size (low : 672*(s.ceiling-f.score) < s.mobile) (fl : Flank b m o)
    (ne : b ≠ a) :
    (B.blocked f m b a o).card ≤ (B.pool m \ B.hit f a).card := by
  let g := f.graph.connectedComponentMk
  have inj : Set.InjOn g (↑(B.blocked f m b a o)) := by
    intro x hx y hy eq
    obtain ⟨rx,xb,xa⟩ := (B.mem_shared f).mp (Finset.mem_filter.mp hx).1
    obtain ⟨ry,yb,ya⟩ := (B.mem_shared f).mp (Finset.mem_filter.mp hy).1
    exact B.unique_full f (B.paired_full f ne xb xa) (B.paired_full f ne yb ya) (rx.trans ry.symm) eq
  have sub : (B.blocked f m b a o).image g ⊆ (B.pool m \ B.hit f a).image g := by
    intro q h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr (B.extension_cost f low fl ne u v)
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_card sub).trans Finset.card_image_le

end SquareHP.Rails.Size.Program
