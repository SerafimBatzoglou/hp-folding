module
public import Ratio.Lookup
public import Ratio.Short

/-! Reduce the entire binary machine statement to graph and certificate
facts. There are no running-time or solver hypotheses in the reduction. -/
@[expose] public section
namespace Ratio
open Cost

def Policy.Sufficient {A B : Type} (D : Policy A B) :=
  ∀ w, ∃ s, (D.plan w).Valid w s ∧ Rate w s

namespace Policy
variable {A B U : Type} {D : Policy A B} {x : U → Bits} {s : U → List ℕ} {l r : U → ℕ}

theorem Sufficient.fixed (ok : D.Sufficient) (table : ShortTable) (h : Parsed x l s r)
    (v : Flags) (le : v.length ≤ 71) (e : ∀ u, (s u).map flag = v) :
    Solution x (fun u => spell (l u) (s u) (r u)) := by
  obtain ⟨t,valid,rate⟩ := ok v
  obtain ⟨z,⟨b,choice⟩,pay,small⟩ := table.both le valid rate
  have bound (u : U) {f : Fold (spell (l u) (s u) (r u))} (hz : z ≤ f.score) :=
    score_of_credit hz (by rw [e u]; exact pay)
      (fun _ => by rw [e u]; exact small)
  rcases choice with front|back
  · apply Solution.of_walk (h.fixed b)
    intro u
    obtain ⟨walk,hz⟩ := Plan.realize (show b.Valid ((s u).map flag) z by rw [e u]; exact front)
      (l u) (r u)
    exact ⟨walk,bound u hz⟩
  · apply Solution.of_walk (h.reverse.fixed b).backward
    intro u
    obtain ⟨walk,hz⟩ := Plan.backward
      (show b.Valid ((s u).map flag).reverse z by rw [e u]; exact back) (l u) (r u)
    exact ⟨walk,bound u hz⟩

variable [Fintype A] [Fintype B]

theorem Sufficient.long (ok : D.Sufficient) (h : Parsed x l s r)
    (large : ∀ u, ¬(s u).length ≤ 71) :
    Solution x (fun u => spell (l u) (s u) (r u)) := by
  apply Solution.of_walk (D.render_time h)
  intro u
  obtain ⟨t,valid,rate⟩ := ok ((s u).map flag)
  obtain ⟨walk,hz⟩ := Plan.realize valid (l u) (r u)
  exact ⟨walk,score_of_credit hz rate (fun le =>
    (large u (by simpa using le)).elim)⟩

theorem Sufficient.compile (ok : D.Sufficient) (table : ShortTable) : TwoThirds := by
  apply Solution.allWords
  intro V y l r s h
  apply Solution.split (h.gaps.len.cmp (.lit _ 71))
  · intro W g le
    have parsed := h.via g (Writes.input _)
    apply Solution.lookup parsed.gaps 71 le
    intro Z j v bound eq
    exact ok.fixed table (parsed.via j (Writes.input _)) v bound eq
  · intro W g large
    exact ok.long (h.via g (Writes.input _)) large

end Policy

variable {ι α β σ : Type} [Fintype α] [Fintype σ] {G : Graph ι} {F : Graph σ}

theorem compile_profiles (L : Graph.Lift F G) (M : F.Physical)
    {A : Profiles G α} (a : A.Universal)
    {B : Profiles G β} (layers : B.Layers) (check : layers.Check ShortPlan) :
    TwoThirds :=
  Policy.Sufficient.compile (D := A.policy L M a)
    (A.selected L M a) (layers.table L M check)

end Ratio
