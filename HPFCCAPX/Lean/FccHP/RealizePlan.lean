module

public import FccHP.StackSpread

/-! Turn a plan for the original list of strands into an unrestricted
one-chain fold. A missing edge is assigned the empty key set. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {G : Grid} {I J : Finset Grid.Key}
  {B u v y : ℤ} {x : Site} {w w' : Word} {S : Strand w} {T : Strand w'}
variable {m : ℕ} {D : Fin m → Finset Grid.Key} {X : Fin m → List (Tag (period bits))}

def Scheduled (pos : 0 < bits) (p : ℕ) (xs : List (Tag (period bits))) (I : Finset Grid.Key) :=
  (∃ u v d, d ≤ 1 ∧ Slice pos u d (origin bits p) v xs I) ∨
    (I = ∅ ∧ 2 ≤ ((seven bits pos).strand xs).length)

def unused (D : Fin m → Finset Grid.Key) := Finset.univ.filter (fun i => D i = ∅)

structure Plan (pos : 0 < bits) (p g : ℕ) (X : Fin m → List (Tag (period bits)))
    (D : Fin m → Finset Grid.Key) : Prop where
  nonempty : 0 < m
  count : m ≤ 10*g
  length : ∀ i, (X i).length ≤ limit bits p
  range : ∀ i, ∀ k ∈ D i, Index (size bits p g) (origin bits p) k
  separate : ∀ i j, i ≠ j → Disjoint (D i) (D j)
  each : ∀ i, Scheduled pos p (X i) (D i)

structure Built (pos : 0 < bits) (p : ℕ) (D : Fin m → Finset Grid.Key) (f : Fold w) : Prop where
  present : ∀ k ∈ Finset.univ.biUnion D, ((board pos).part k).Present f
  extra : (f.black \ (board pos).core (Finset.univ.biUnion D)).card ≤
    (unused D).card * (limit bits p * (cap bits+1))

namespace Plan
variable (h : Plan pos p g X D)

include h in
theorem place (hp : 0 < p) (i : Fin m) :
    ∃ S : Strand ((seven bits pos).strand (X i)),
      Placed (size bits p g) (board pos) (origin bits p) i.val (D i) S := by
  rcases h.each i with ⟨u,v,d,par,sl⟩|⟨e,long⟩
  · obtain ⟨S,ok⟩ := on_grid hp sl par (h.range i)
    exact ⟨S,.inl ok⟩
  · have := (bounds_size pos hp g).2.2.2
    have := h.count
    obtain ⟨S,ok⟩ := straight_line (i := i.val) (by omega : 0 < size bits p g)
      (by omega) long (short_enough (h.length i))
    exact ⟨S,.inr ⟨e,ok⟩⟩

include h in
theorem realize (hp : 0 < p) :
    ∃ f : Fold (write bits pos p g (List.ofFn X)), Built pos p D f := by
  choose S ok using h.place hp
  have sizeBounds := bounds_size pos hp g
  have := h.count
  have spread : Spread (size bits p g) S :=
    Placed.spread S D ok h.separate (by omega) (by omega) (by simp [board,axisX,marker]) sizeBounds.1
  obtain ⟨f,sub,cover⟩ := Spread.assemble X S spread (size_spacing _ _ _) h.nonempty
  refine ⟨f,?_,?_⟩
  · intro k a
    obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp a
    rcases ok i with y|⟨e,_⟩
    · exact (y.pairs _ m).lift (sub i)
    · simp [e] at m
  · have inc : f.black \ (board pos).core (Finset.univ.biUnion D) ⊆
        (unused D).biUnion (fun i => (S i).walk.black) := by
      intro x a
      obtain ⟨m,e⟩ := Finset.mem_sdiff.mp a
      obtain ⟨i,y⟩ := cover x m
      rcases ok i with z|⟨z,_⟩
      · rw [z.black] at y
        obtain ⟨k,a,b⟩ := Finset.mem_biUnion.mp y
        exact (e (Finset.mem_biUnion.mpr ⟨k,Finset.mem_biUnion.mpr
          ⟨i,Finset.mem_univ _,a⟩,b⟩)).elim
      exact Finset.mem_biUnion.mpr ⟨i,by simp [unused,z],y⟩
    refine (Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans ?_)
    have eq : (unused D).card * (limit bits p * (cap bits+1)) =
        ∑ _ ∈ unused D, limit bits p * (cap bits+1) := by simp
    rw [eq]
    apply Finset.sum_le_sum
    intro i _
    rw [Fold.black,Finset.card_image_of_injective _ (Fold.unique _)]
    exact ((seven bits pos).strand_h (X i)).trans (Nat.mul_le_mul_right _ (h.length i))

end Plan
end FccHP.Stack
