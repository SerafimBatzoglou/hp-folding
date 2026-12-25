module

public import CubicHP.StackGraphFamily

/-! Recover a candidate from every triangle mask and identify the exact retrieval function used by the word reduction. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Amplify Normalize Ratios
variable {T : Task} (A : T.Approximation) (H : Hardware T)

abbrev PackingInput := Patches.Packed (amplified A H amplifier)
def fromGraph (u : PackingInput A H) :=
  fromMatching A H (Patches.unpack (amplified A H amplifier) u)

theorem fromGraph_fast : Fast (fun u => u.1.ratio)
    (Patches.packedBits (payload A) (amplified A H amplifier)) (fun u => binary (fromGraph A H u)) :=
  Patches.withGraph (p := amplified A H amplifier) (matched_at A H)
    (b := fun u => binary (fromMatching A H u)) (fromMatching_fast A H)

theorem convert_mask {J : ℕ} {W : Type} (p : Fin J → Problem)
    (b : ∀ j, (p j).State → W) (j : Fin J) (s : Patches.Mask (p j)) :
    byTokens p b j (Patches.extract (p j) s) =
      Clause.extract (fun i => Forms.reduced (p i))
        (Clause.unsplit (Constraint.formulas (fun i => (p i).data))
          (Constraint.decode (k := 3) b)) j s := rfl

theorem retrieve_eq {J n R C : ℕ} (D : Amplifier R C)
    (c : Fin J → Circuit (BinarySource.bits n)) (j : Fin J)
    (s : Patches.Mask (encodedAt D c j).out) :
    byTokens (fun i => (encodedAt D c i).out) (candidate D c) j
        (Patches.extract (encodedAt D c j).out s) = retrieve D c j s :=
  convert_mask (fun i => (encodedAt D c i).out) (candidate D c) j s

include A in
theorem graph_source :
    ∃ D : Hardware T,
      Computes (given T.enc) graphBits (fun z => graphs A D z.1 z.2) ∧
      (∀ r, Poly T.enc graphBits (graphs A D r)) ∧
      Fast (fun u => u.1.ratio)
        (Patches.packedBits (payload A) (amplified A D amplifier)) (fun u => binary (fromGraph A D u)) := by
  obtain ⟨D⟩ := hardware A
  exact ⟨D,graphs_uniform A D,graphs_poly A D,fromGraph_fast A D⟩

end CubicHP.Machine.Stack.Pins
