module

public import FccHP.Consecutive

/-! Supply a dock for every actual incident arm outside the same
global exceptional sets. The dock radius accommodates a full adjacent
marker interval and the displacement of the next PP join. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word}

theorem run_order (f : Fold w) (R T k M : ℕ)
    (lower : 10000 ≤ 2*k) (upper : 2*k ≤ M) (large : 10^8*M ≤ R) (align : 100*R ≤ T) :
    ∃ F : Finset (Idx w),
      (f.discarded (pieceSeeds w k M) R T).card * (T+1) ≤
        (f.deficit + (pieceSeeds w k M).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*(R/1000)+1) ≤ (hs w).card * 12 * tipCost M ∧
      ∀ i : Idx w, Center i → i ∉ f.discarded (pieceSeeds w k M) R T ∪ F →
        f.Ready (pieceSeeds w k M) R T (R/4) (R/1000) k M i ∧
        ∀ b : Piece w k M, b.finish ∈ bonded i →
          Nonempty (f.Dock (pieceSeeds w k M) R T (R/4) i b) := by
  obtain ⟨F,l1,l2,g⟩ := f.pp_length R T k M lower upper large align
  change 100000000*M ≤ R at large
  refine ⟨F,l1,l2,?_⟩
  intro i mid out
  have good := g i mid out
  refine ⟨good,?_⟩
  intro b h
  exact good.dock mid (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Finset.Subset.refl _) (fun n => out (Finset.mem_union_left _ n)) h

theorem Dock.physical_join {f' : Fold w} {R T k M : ℕ} {i j : Idx w} {b c : Piece w k M}
    {S : Finset (Idx w)} (A : f'.Dock S R T (R/4) i b) (B : f'.Dock S R T (R/4) j c)
    (lower : 10000 ≤ 2*k) (upper : 2*k ≤ M) (large : 10^8*M ≤ R) (align : 100*R ≤ T)
    (edge : Along b.start c.start) :
    (B.d = A.d ∧ (f'.pos c.start = f'.pos b.start+A.v ∨ f'.pos c.start = f'.pos b.start-A.v)) ∨
    ∃ r s t, A.Cross B (8*M) r s t := by
  change 100000000*M ≤ R at large
  exact A.join B (by omega) (by omega) (by omega) (by omega) (by omega) edge

end FccHP.Fold
