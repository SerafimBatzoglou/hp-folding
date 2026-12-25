module

public import FccHP.RealizePlan

/-! The deficit from a plan depends only on unused strand IDs
and grid visits missing from the retained interior. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {G : Grid} {I J : Finset Grid.Key}
  {B u v y : ℤ} {x : Site} {w w' : Word} {S : Strand w} {T : Strand w'}
variable {m : ℕ} {D : Fin m → Finset Grid.Key} {X : Fin m → List (Tag (period bits))}

def Interior (J : Finset Grid.Key) (k : Grid.Key) :=
  ∀ z : ℤ, k.2.2-1 ≤ z → z ≤ k.2.2+1 →
    (k.1,k.2.1,z) ∈ J ∧ (k.1-1, Grid.prevU k.1 k.2.1,z) ∈ J ∧
      (k.1+1,Grid.nextU k.1 k.2.1,z) ∈ J

theorem Built.kept {f : Fold w} (b : Built pos p D f) {k : Grid.Key}
    (inside : Interior (Finset.univ.biUnion D) k) : (board pos).Kept f k := by
  have h := (inside k.2.2 (by omega) (by omega)).1
  refine ⟨?_,(b.present _ h).2⟩
  intro z l r
  obtain ⟨i,j,k⟩ := inside _ l r
  exact ⟨(b.present _ i).1,(b.present _ j).1,(b.present _ k).1⟩

theorem visit_black_bound (pos : 0 < bits) (k : Grid.Key) :
    ((board pos).part k).black.card ≤ cap bits+1 := by
  change (stripe (axisX pos (k.1-1)) (axisX pos (k.1+1)) _ _).card ≤ _
  rw [stripe_card,Int.card_Icc]
  obtain ⟨i,e⟩ := axis_gap pos (k.1-1)
  rw [sub_add_cancel] at e
  obtain ⟨j,g⟩ := axis_gap pos k.1
  have := (seven bits pos).upper i
  have := (seven bits pos).upper j
  omega

theorem core_bound (pos : 0 < bits) (I : Finset Grid.Key) :
    ((board pos).core I).card ≤ I.card * (cap bits + 1) := by
  apply Finset.card_biUnion_le.trans
  have eq : I.card * (cap bits+1) = ∑ _ ∈ I, (cap bits+1) := by simp
  rw [eq]
  exact Finset.sum_le_sum (fun i _ => visit_black_bound pos i)

theorem Built.loss {f : Fold w} (b : Built pos p D f)
    (inner : ∀ k ∈ I, Interior (Finset.univ.biUnion D) k) :
    f.deficit ≤ 24*(((Finset.univ.biUnion D \ I).card +
      (unused D).card*limit bits p)*(cap bits+1)) := by
  let J := Finset.univ.biUnion D
  let G := board pos
  have sub : f.black \ G.core I ⊆ G.core (J \ I) ∪ (f.black \ G.core J) := by
    intro x m
    obtain ⟨u,e⟩ := Finset.mem_sdiff.mp m
    by_cases h : x ∈ G.core J
    · obtain ⟨k,t,l⟩ := Finset.mem_biUnion.mp h
      have n : k ∉ I := fun i => e (Finset.mem_biUnion.mpr ⟨_,i,l⟩)
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k,Finset.mem_sdiff.mpr ⟨t,n⟩,l⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨u,h⟩)
  have deficit := G.cost I (fun k m => b.kept (inner k m))
  refine deficit.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans ?_)))
  rw [Nat.add_mul,Nat.mul_assoc (unused D).card]
  exact Nat.add_le_add (core_bound pos _) b.extra

theorem Plan.loss (h : Plan pos p g X D) (hp : 0 < p)
    (inner : ∀ k ∈ I, Interior (Finset.univ.biUnion D) k) :
    ∃ f : Fold (write bits pos p g (List.ofFn X)),
      f.deficit ≤ 24*(((Finset.univ.biUnion D \ I).card +
        (unused D).card*limit bits p)*(cap bits+1)) := by
  obtain ⟨f,b⟩ := h.realize hp
  exact ⟨f,b.loss inner⟩

end FccHP.Stack
