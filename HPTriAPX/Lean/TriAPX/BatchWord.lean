module
public import TriAPX.WeightedHost
public import TriAPX.WeightedCopies

/-! One word for a family of tests. The decoder does not use the
location of the last satisfiable test. -/
@[expose] public section
namespace TriAPX.Patch.GapParameters
variable (G : GapParameters) {t : ℕ} (B : Batch t)

def pack := B.replicate (G.weights t)

theorem independent : (G.pack B).all.Independent (G.pack B).rows.level :=
  fun _ _ _ u v => (G.pack B).disjoint u v

def batchWord := G.combined (G.pack B).all (B.populated (G.weights t))
  (B.ordered (G.weights t)) (G.pack B).rows.level

def result (f : Fold (G.batchWord B)) :=
  G.read (G.pack B).all (B.populated (G.weights t))
    (B.ordered (G.weights t)) (G.pack B).rows.level f

def candidate (f : Fold (G.batchWord B)) (j : Fin t)
    (c : Fin ((G.weights t).copies B.m j)) : Assignment (B.v j) :=
  (G.pack B).project j (G.result B f) c

theorem batchShape : Isolated (G.batchWord B) ∧ 0 < ceiling (G.batchWord B) ∧
    ceiling (G.batchWord B) ≤ upperRate (G.maxTag t)*(G.pack B).rows.size :=
  G.inventory (G.pack B).all (B.populated (G.weights t))
    (B.ordered (G.weights t)) (G.pack B).rows.level

theorem good (bound : ∀ i, (B.F i).Bounded G.d) (f : Fold (G.batchWord B))
    (near : Approx f 1 (G.weights t).denom) (j : Fin t)
    (sat : ∀ i, i ≤ j → ∃ a, failures (B.F i) a = ∅) :
    ∃ c, G.g*(failures (B.F j) (G.candidate B f j c)).card < B.m j := by
  have all : ∀ i, ∃ a, i ≤ j → failures (B.F i) a = ∅ := by
    intro i
    by_cases h : i ≤ j
    · obtain ⟨a,e⟩ := sat i h
      exact ⟨a,fun _ => e⟩
    exact ⟨fun _ => false,fun g => (h g).elim⟩
  choose a ok using all
  let W := G.weights t
  let L := G.pack B
  have h := G.weighted L.all (B.populated W) (B.ordered W) L.rows.level
    (B.balanced W) (W.scalePos B.m B.live) j (L.combine a) (L.prefixSat j a ok)
    f near (B.bounded W bound) (G.independent B)
  apply L.goodCopy j (G.result B f)
  exact h.trans_eq (L.rows.fiber j)

end TriAPX.Patch.GapParameters
