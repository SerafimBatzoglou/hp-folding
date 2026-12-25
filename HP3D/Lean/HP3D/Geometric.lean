module

public import HP3D.Reduction

/-! A bridge construction may count geometric pairs using the H set
alone. This separates the chaining cost from the lattice geometry. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Letter Finset

def volume (s : Finset Site) := ∑ x ∈ s, (star x ∩ s).card

theorem volume_score {w : Word} (f : Fold w) :
    volume f.black + 2*runs w = 2*f.score + 2*(hs w).card := by
  have e (x : Site) : (star x ∩ f.black).card + (f.opps x).card = 12 ∨ x ∉ f.black := by
    by_cases h : x ∈ f.black
    · left
      have r : f.opps x = star x \ f.black := by ext y; simp [Fold.Opp,h]
      rw [r,Nat.add_comm,card_sdiff_add_card_inter,card_star]
    exact .inr h
  have k : volume f.black + f.boundary = 12*(hs w).card := by
    unfold volume Fold.boundary
    rw [← sum_add_distrib,sum_congr rfl (fun x hx => (e x).resolve_right (not_not.mpr hx)),
      sum_const,smul_eq_mul,Fold.black,card_image_of_injective _ f.unique]
    omega
  have := f.boundary_score
  omega

private theorem p_tail (t : Test) (z : ∀ p n, t p P n = 0) (a : Gaps) (k : ℕ)
    (p : Option Letter) :
    tally t p (List.replicate k P ++ body a) =
    tally t (if k = 0 then p else some P) (body a) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,tally_cons,z,ih]

theorem h_body (a : Gaps) : (hs (body a)).card = a.length := by
  have e (p : Option Letter) : tally hydrophobic p (body a) = a.length := by
    induction a generalizing p with
    | nil => simp [body]
    | cons k a ih =>
      rw [body,tally_cons,p_tail _ (by intros; rfl),ih]
      simp [hydrophobic,Nat.add_comm]
  rw [h_tally,e]

theorem runs_body (a : Gaps) : positives a ≤ runs (body a) := by
  have e (p : Option Letter) :
      positives a ≤ tally begins p (body a) + (if p = some H then 1 else 0) := by
    induction a generalizing p with
    | nil => simp [body,positives]
    | cons k a ih =>
      rw [body,tally_cons,p_tail _ (by intros; rfl),positives]
      specialize ih (if k = 0 then some H else some P)
      by_cases hk : k = 0 <;> by_cases hp : p = some H <;>
        simp [begins,hk,hp] at ih ⊢ <;> omega
  rw [runs_tally]
  simpa using e none

/-- Double-counted geometric edge estimate, in units of 1/235040
contacts. The final outgoing P run is allowed to be nonempty. -/
def credit (a : Gaps) (s : Finset Site) : ℤ :=
  117520*(volume s : ℤ) + 322820*(positives a : ℤ) + 130140*(groups a : ℤ) +
    133920*(longs a : ℤ) - 1116440*(a.length : ℤ)

theorem credit_le {a : Gaps} {k : ℕ} {p : Path} (h : Fits (body a) (budget k a) p) :
    credit a (h.route.toRoute.walk h.span).black ≤ 10*gain k a + 176280 := by
  have e := volume_score (h.route.toRoute.walk h.span)
  rw [h_body,walk_hits] at e
  have := runs_body a
  have := le_value h
  unfold credit gain price
  omega

/-- A direct construction with any constant boundary cost. -/
def Direct : Prop := ∃ (k c : ℕ), ∀ a : Gaps, c ≤ a.length →
  ∃ (p : Path) (h : Fits (body a) (budget k a) p),
    2*(a.length : ℤ) ≤ credit a (h.route.toRoute.walk h.span).black + c

def plain : Family Unit where
  valid _ := True
  mark a := ⟨a.map (fun j => (j, fun _ => false)), trivial, by simp [raw,Function.comp_def]⟩
  inheritMarks _ _ := trivial

theorem homogeneous (h : Direct) : Homogeneous := by
  obtain ⟨k,c,b⟩ := h
  refine ⟨Unit,plain,k,1,c+176280,1,inferInstance,by decide,by omega,by norm_num,?_⟩
  intro m v l _ n _
  have len : (raw v).length = v.length := List.length_map _
  obtain ⟨p,ok,e⟩ := b (raw v) (by omega)
  have := credit_le ok
  have r : (v.length : ℤ) ≤ 10*gain k (raw v) := by omega
  unfold surplus
  exact_mod_cast r

/-- The same geometric test can be run only on uniform blocks.
The marks and the choice of the construction are arbitrary. -/
def OnUniform {J : Type} (F : Family J) (k q base : ℕ) (ε : ℝ) :=
  ∀ (m : ℕ) (v : Marked J), base ≤ m → F.valid v → v.length = q*m →
    (∀ (i : Fin q) (j : J), |density (piece v m i.val) j - density v j| < ε) →
    ∃ (p : Path) (h : Fits (body (raw v)) (budget k (raw v)) p),
      (v.length : ℤ) + 176280 ≤ credit (raw v) (h.route.toRoute.walk h.span).black

theorem homogeneous_uniform {J : Type} [Finite J] (F : Family J) (k : ℕ)
    {q base : ℕ} {ε : ℝ} (hq : 0 < q) (hb : 0 < base) (he : 0 < ε)
    (h : OnUniform F k q base ε) : Homogeneous := by
  refine ⟨J,F,k,q,base,ε,inferInstance,hq,hb,he,?_⟩
  intro m v l r n u
  obtain ⟨p,ok,e⟩ := h m v l r n u
  have := credit_le ok
  have a : (v.length : ℤ) ≤ 10*gain k (raw v) := by omega
  unfold surplus
  exact_mod_cast a

end HP3D.Lower
