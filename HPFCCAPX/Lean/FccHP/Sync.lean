module

public import FccHP.Reversals

/-! Orientation and reversal classification in an arbitrary fold.
The only new exceptional indices are determined entirely by the word.
One may use any exclusion radius at least 16M, including 2F in SEVEN. -/
@[expose] public section
namespace FccHP
variable {w : Word} {q k M R T n : ℕ}

open scoped Classical in
noncomputable def programSeeds (w : Word) (L : Alphabet q k M) : Finset (Idx w) :=
  Finset.univ.filter fun i : Idx w => Center i ∧ ¬ L.Programmed i

namespace Fold
variable {f : Fold w} {L : Alphabet q k M} {i : Idx w}

def neighborhood (f : Fold w) (E : Finset (Idx w)) (n : ℕ) :=
  Finset.univ.filter fun i => f.pos i ∈ (E.image f.pos).biUnion (box n)

theorem neighborhood_bound (f : Fold w) (E : Finset (Idx w)) (n : ℕ) :
    (f.neighborhood E n).card ≤ E.card * (2*n+1)^3 := by
  have size := thick_bound n (E.image f.pos)
  rw [Finset.card_image_of_injective _ f.unique] at size
  exact le_trans (Finset.card_le_card_of_injOn f.pos
    (fun _ h => (Finset.mem_filter.mp h).2) f.unique.injOn) size

theorem off_neighborhood {E : Finset (Idx w)} (outside : i ∉ f.neighborhood E n)
    {j : Idx w} (near : f.pos j ∈ box n (f.pos i)) : j ∉ E := by
  intro bad
  exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨_,Finset.mem_image.mpr ⟨j,bad,rfl⟩,box_symm near⟩⟩)

structure Synchronized (f : Fold w) (L : Alphabet q k M) (R T : ℕ) (i : Idx w) : Prop where
  exists_post : ∀ b : Piece w k M, b.finish ∈ bonded i →
    ∃ A : f.Post L R T, A.i = i ∧ A.b = b
  order : ∀ A B : f.Post L R T, A.i = i → A.Then B (4*M) → B.tag = A.tag.next
  classify : ∀ A : f.Post L R T, A.i = i →
    ∃ B : f.Post L R T, Along A.b.start B.b.start ∧ Tag.Join L.optional A.tag B.tag ∧
      (A.Turn B ∨ (B.tag = A.tag.target ∧ ∃ r s t, A.dock.Cross B.dock (8*M) r s t))

theorem Local.sync (ok : f.Local L R T (f.pos i) n) (scale : Scale R T M)
    (radius : 16*M ≤ n) (mid : Center i) : f.Synchronized L R T i := by
  have large : 100000000*M ≤ R := scale.large
  have := L.bounds
  have := L.large
  have active := ok i mid (box_refl _ _)
  refine ⟨?_,?_,?_⟩
  · intro b attach
    obtain ⟨x,h⟩ := active.program.assigned attach
    obtain ⟨D⟩ := active.docks b attach
    exact ⟨⟨i,b,x,h,D,active.clock⟩,rfl,rfl⟩
  · rintro A B rfl step
    exact Post.advances scale (ok.shrink radius) step
  · rintro A rfl
    obtain ⟨B,edge,pair,_⟩ := A.partner (by omega) (ok.shrink (by omega))
    exact ⟨B,edge,pair,Post.classify scale (ok.shrink radius) edge pair⟩

theorem sync (f : Fold w) (L : Alphabet q k M) (R T n : ℕ)
    (large : 10^8*M ≤ R) (align : 100*R ≤ T) (radius : 16*M ≤ n) :
    ∃ E F G : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (pieceSeeds w k M).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*(R/1000)+1) ≤ (hs w).card * 12 * tipCost M ∧
      G.card ≤ (E.card + F.card + (programSeeds w L).card) * (2*n+1)^3 ∧
      ∀ i : Idx w, i ∉ G → f.Local L R T (f.pos i) n ∧
        (Center i → f.Synchronized L R T i) := by
  classical
  obtain ⟨F,cost,count,ready⟩ := f.run_order R T k M (by have := L.large; omega)
    L.bounds large align
  let E := f.discarded (pieceSeeds w k M) R T
  let H := E ∪ F ∪ programSeeds w L
  refine ⟨E,F,f.neighborhood H n,cost,count,?_,?_⟩
  · apply (f.neighborhood_bound H n).trans
    apply Nat.mul_le_mul_right
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le E F) _)
  intro i outside
  have localClock : f.Local L R T (f.pos i) n := by
    intro j mid near
    have good := off_neighborhood outside near
    obtain ⟨a,b⟩ := ready _ mid (fun h => good (Finset.mem_union_left _ h))
    have pg : L.Programmed j := by
      by_contra fail
      exact good (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mid,fail⟩))
    exact ⟨pg,a.common,b⟩
  exact ⟨localClock,localClock.sync ⟨large,align⟩ radius⟩

end Fold
end FccHP
