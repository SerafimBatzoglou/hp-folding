module

public import CubicHP.Flags

/-! Deletion and averaging, CROSSES (3). The algorithm is independent
    of the proof's collision flags. The code guarantee is a hypothesis. -/
@[expose] public section
namespace CubicHP.Graph
variable {g M w : ℕ} {G : Graph g} {name : Vertex → Name M w}
  {pos : 0 < w} {f : Fold (G.word name)} {flags : Finset (StreamPacket g M)}
  {p u v q u' v' : Fin g × Fin M} {x : StreamPacket g M}

theorem involved_unique (a : G.extract name pos f p = some (u,v))
    (b : G.extract name pos f q = some (u',v'))
    (i : Involved p u v x) (j : Involved q u' v' x) : p = q := by
  rcases i with e|e|e <;> rw [Involved,e] at j <;> simp at j
  · exact j
  · exact extract_unique a b (.inl j)
  · exact extract_unique a b (.inr j)

theorem Separates.loss (h : G.Separates name pos f flags) :
    (G.found name pos f \ G.covered name pos f).card ≤ flags.card := by
  classical
  let bad := G.found name pos f \ G.covered name pos f
  have charge (p : Fin g × Fin M) :
      ∃ x, p ∈ bad → x ∈ flags ∧
        ∃ u v, G.extract name pos f p = some (u,v) ∧ Involved p u v x := by
    by_cases miss : p ∈ bad
    · obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp miss
      obtain ⟨u,v,eq⟩ := (G.mem_found name pos f).mp yes
      have exists' : ∃ x, Involved p u v x ∧ x ∈ flags := by
        by_contra absent
        exact no (h.cover eq (fun x hx mem => absent ⟨x,hx,mem⟩))
      obtain ⟨x,intro',flag⟩ := exists'
      exact ⟨x,fun _ => ⟨flag,u,v,eq,intro'⟩⟩
    · exact ⟨(false,none,p),fun hp => (miss hp).elim⟩
  choose dest hit using charge
  refine Finset.card_le_card_of_injOn dest (fun a ha => (hit a ha).1) ?_
  intro a ha b hb eq
  obtain ⟨u,v,m,i⟩ := (hit a ha).2
  obtain ⟨u',v',n,j⟩ := (hit b hb).2
  exact involved_unique m n (eq ▸ i) j

theorem Separates.averaging (h : G.Separates name pos f flags) :
    (G.found name pos f).card ≤ M*(G.recover name pos f).card + flags.card := by
  have eq := Finset.card_sdiff_add_card_inter (G.found name pos f) (G.covered name pos f)
  have keep : ((G.found name pos f) ∩ G.covered name pos f).card ≤
      M*(G.recover name pos f).card :=
    (Finset.card_le_card Finset.inter_subset_right).trans (G.average name pos f)
  have := h.loss
  omega

/-- Multiplied form of (3), preserving integral counts. Both the
    choice of slice and the comparisons use the executable functions. -/
theorem recovery (h : G.Separates name pos f flags) :
    G.Packing (G.recover name pos f) ∧
    M * (g - (G.recover name pos f).card) ≤
      10^37 * (K w)^6 * (f.deficit+g) + flags.card := by
  refine ⟨G.recover_packing name pos f,?_⟩
  have h₁ := G.found_count name pos f
  have h₂ := h.averaging
  rw [Nat.mul_sub,Nat.mul_comm M g]
  omega

theorem recovery_scaled {r Δ : ℕ} (h : G.Separates name pos f flags)
    (small : 2^r * flags.card ≤ 648 * Δ * g * M) :
    2^r * (M * (g - (G.recover name pos f).card)) ≤
      2^r * (10^37 * (K w)^6 * (f.deficit+g)) + 648 * Δ * g * M := by
  have a := Nat.mul_le_mul_left (2^r) (recovery h).2
  rw [Nat.mul_add] at a
  exact a.trans (Nat.add_le_add_left small _)

end CubicHP.Graph
