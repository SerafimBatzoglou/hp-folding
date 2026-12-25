module

public import HP3D.RunQuotes

/-! The run constructions give 25 offers and the additional low-match bound. Isolate their geometric hypotheses. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

open Formula

variable {L : Limit}

theorem existsBand (L : Limit) : Covers L 0 1000 := by
  obtain ⟨x,h,e⟩ := locate L
  exact e _ _ (by simpa using h.1) (by simpa using h.2)

theorem offer1 (p : Physical menu L) : L.Achieves 1 := by
  obtain ⟨_,a,b⟩ := p _ _ (existsBand L) .steep rfl
  have w := ((((unit L).scale 744).sub ((gaps L).scale 138)).sub
    ((groups L).scale 145)).scale (1/200)
  rw [Limit.Achieves,Stats.offer,div_eq_inv_mul,← one_div,← mul_one (744:ℝ)]
  apply le_trans (w.compare a _) b
  intro i hi
  obtain ⟨e,f,g,_⟩ := fields i hi
  simp only [Bid.money,Bid.form,Formula.read,sub_price,mul_price,e,f,g,
    Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  push_cast
  exact le_of_eq (by ring)

theorem offer2 (p : Physical menu L) : L.Achieves 2 := by
  obtain ⟨_,a,b⟩ := p _ _ (existsBand L) .strip rfl
  have w := ((((unit L).scale 720).sub ((gaps L).scale 75)).sub
    ((groups L).scale 112)).scale (1/200)
  rw [Limit.Achieves,Stats.offer,div_eq_inv_mul,← one_div,← mul_one (720:ℝ)]
  apply le_trans (w.compare a _) b
  intro i hi
  obtain ⟨e,f,g,_⟩ := fields i hi
  have h : 0 ≤ (field .strip).price i := by
    change 0 ≤ ((Field.strip.value (z i) : ℤ) : ℝ)
    exact_mod_cast Nat.zero_le _
  simp only [Bid.money,Bid.form,Formula.read,add_price,sub_price,mul_price,e,f,g,
    Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  push_cast
  linarith only [h]

theorem offer4 (p : Physical menu L) : L.Achieves 4 := by
  obtain ⟨_,a,b⟩ := p _ _ (existsBand L) .skew rfl
  have w := ((((((unit L).sub (gaps L)).scale 543).add ((groups L).scale 270)).add
    (((groups L).sub (trips L)).scale 15)).sub ((streaks L).scale 208)).scale (1/128)
  rw [Limit.Achieves,Stats.offer]
  refine le_trans ?_ ((w.compare a ?_).trans b)
  · exact le_of_eq (by ring)
  intro i hi
  obtain ⟨e,f,g,h,j,_⟩ := fields i hi
  simp only [Bid.money,Bid.form,Formula.read,add_price,sub_price,mul_price,e,f,g,h,j,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  push_cast
  exact le_of_eq (by ring)

def indices : Finset ℕ := {1,2,4,8,9,10,11,12,13,14,15,16,17,18,21,22,23,24,25,26,27,28,29,30,31}

theorem layouts (p : ∀ L, Physical menu L) : Compact.Layouts indices := by
  intro L i h
  simp only [indices,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact offer1 (p L)
  · exact offer2 (p L)
  · exact offer4 (p L)
  · exact offer8 (p L)
  · exact offer9 (p L)
  · exact offer10 (p L)
  · exact offer11 (p L)
  · exact offer12 (p L)
  · exact offer13 (p L)
  · exact offer14 (p L)
  · exact offer15 (p L)
  · exact offer16 (p L)
  · exact offer17 (p L)
  · exact offer18 (p L)
  · exact offer21 (p L)
  · exact offer22 (p L)
  · exact offer23 (p L)
  · exact offer24 (p L)
  · exact offer25 (p L)
  · exact offer26 (p L)
  · exact offer27 (p L)
  · exact offer28 (p L)
  · exact offer29 (p L)
  · exact offer30 (p L)
  · exact offer31 (p L)

theorem extra (p : ∀ L, Physical menu L) : Compact.Extra := fun L => offer0 (p L)

end
end HP3D.Profile.Runs
