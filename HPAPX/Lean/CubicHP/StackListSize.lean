module

public import CubicHP.StackCandidates

/-! Bound all recovered candidates by the existing output polynomial, including invalid encodings. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin BinarySource Ratios Amplify Normalize Threshold TransferSize

theorem sum_count {J r : ℕ} {s : Fin J → ℕ} (G : ∀ i, Graph (s i))
    (recover : ∀ i, Finset (EdgeTriple (s i)) → Candidate)
    (γ : Code.Family r) (big : 4096 ≤ r) (f : Fold (Threshold.word G γ)) :
    (Threshold.candidates G recover γ big f).length = ∑ i, Threshold.count r s i := by
  simp only [Threshold.candidates,List.length_flatMap,List.length_ofFn]
  rw [← List.sum_toFinset _ (List.nodup_finRange J),List.toFinset_finRange]

theorem list_size {J n : ℕ} (p : Fin J → Circuit (bits n)) (y : Candidate)
    (g : ℕ) (gate : ∀ i, (p i).gates ≤ g) :
    (listFor p y).length ≤ (TransferSize.outputBound J).eval g := by
  let r := Threshold.parameter (Q threshold) 36 J
  let s := partSize amplifier p
  have b := (Threshold.ready (Q threshold) 36 J).big
  have pos : ∀ i, 0 < s i := TransferSize.positive _ _
  have cap : ∑ i, Threshold.count r s i ≤ components fixed.scale r J g := by
    refine le_trans (b := Threshold.total r s) ?_ ((total_upper b pos).trans
      (union_limit amplifier p r g gate))
    exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (pos i)
  unfold listFor
  split
  · exact Nat.zero_le _
  · rename_i f _
    refine le_trans (le_of_eq (sum_count (s := s) (parts amplifier p) (retrieve amplifier p)
      (Tower.labels (Q threshold) J) b f)) ?_
    refine cap.trans ?_
    rw [outputBound,evaluated]
    let t := components fixed.scale r J g
    have e : t ≤ 6*t := Nat.le_mul_of_pos_left _ (by decide)
    exact (e.trans (Nat.le_mul_of_pos_right _
      (show 0 < Spell.perStrand t (K (r^4)*(2^(2*r)+6*t)) by unfold Spell.perStrand; omega))).trans
      (Nat.le_add_left _ _)

theorem list_bounds {T : Task} (A : T.Approximation) (H : Hardware T) :
    Bounds Prod.fst (given T.pair) (fun z => (lists A H z).length) := by
  intro r
  let P := (TransferSize.outputBound (Machine.levels A r)).comp (H.budget A.bound)
  refine ⟨P,?_⟩
  rintro ⟨u,i,y⟩ e
  change u = r at e
  subst u
  have len : i.val.length ≤ (given T.pair (r,i,y)).length := by
    simp only [given,Task.pair,pairBits_length,Task.enc,binary_length]
    omega
  refine le_trans ?_ (eval_mono_nat P len)
  unfold P
  rw [Polynomial.eval_comp]
  exact list_size (H.family A r i) y _ (fun j => H.gates i A.bound (A.seed i) _ _ j.val)

end CubicHP.Machine.Stack
