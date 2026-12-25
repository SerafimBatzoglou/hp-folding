module

public import CubicHP.Packing

/-! Return a largest verified slice. The flag set is not required
    by the algorithm. Counting all AC packets covered by these slices
    gives an averaging inequality with no divisions or rounding. -/
@[expose] public section
namespace CubicHP
namespace Graph
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)
  (pos : 0 < w) (f : Fold (G.word name))

def bestOf (pos : 0 < w) (f : Fold (G.word name)) :
    List (Fin M) → Finset (EdgeTriple g)
  | [] => ∅
  | i::is =>
    let rest := bestOf pos f is
    let a := G.slice name pos f i
    if rest.card < a.card then a else rest

theorem bestOf_correct (is : List (Fin M)) :
    G.Packing (G.bestOf name pos f is) ∧
      ∀ i ∈ is, (G.slice name pos f i).card ≤ (G.bestOf name pos f is).card := by
  induction is with
  | nil => exact ⟨Packing.empty _,by simp⟩
  | cons i is ih =>
    simp only [bestOf]
    split
    next byMore =>
      refine ⟨G.slice_packing name pos f i,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact le_rfl
      · exact (ih.2 _ h).trans byMore.le
    next rest =>
      refine ⟨ih.1,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact Nat.le_of_not_lt rest
      · exact ih.2 _ h

def recover (pos : 0 < w) (f : Fold (G.word name)) :=
  G.bestOf name pos f (List.finRange M)

theorem recover_packing : G.Packing (G.recover name pos f) :=
  (G.bestOf_correct name pos f _).1

def covered (pos : 0 < w) (f : Fold (G.word name)) :=
  Finset.univ.biUnion fun i : Fin M => (G.slice name pos f i).image fun t => (t.1,i)

theorem average : (G.covered name pos f).card ≤ M * (G.recover name pos f).card := by
  let a (i : Fin M) := (G.slice name pos f i).image fun t => (t.1,i)
  have h (i : Fin M) (_hi : i ∈ Finset.univ) : (a i).card ≤ (G.recover name pos f).card :=
    Finset.card_image_le.trans ((G.bestOf_correct name pos f (List.finRange M)).2 i
      (List.mem_finRange _))
  have bound := Finset.sum_le_card_nsmul Finset.univ (fun i => (a i).card) _ h
  rw [Finset.card_fin,nsmul_eq_mul,Nat.cast_id] at bound
  exact (Finset.card_biUnion_le (s := Finset.univ) (t := a)).trans bound

theorem recover_bound : (G.recover name pos f).card ≤ g :=
  (G.recover_packing name pos f).bound

end Graph
end CubicHP
