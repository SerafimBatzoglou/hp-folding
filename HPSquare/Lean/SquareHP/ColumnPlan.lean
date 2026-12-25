module

public import SquareHP.DamageLimit

/-! Sufficient geometric data for the realizing direction. A column
    pairs equal local ranks in the body of each five-row program.
    The right guard is indexed instead by distance from the right end. -/
@[expose] public section
namespace SquareHP.Rails.Size

structure Columns (s : Size) (E : Finset ℕ) (v : ℕ → ℕ → Site) : Prop where
  inside : ∀ k ∈ E, s.InBody 10 k
  left : ∀ a, a < s.guards/2 → ∀ t, t < 20 → Adj (v t a) (v (t+1) a)
  right : ∀ a, a < s.guards/2 → ∀ t, t < 20 →
    Adj (v t (s.width t-1-a)) (v (t+1) (s.width (t+1)-1-a))
  body : ∀ l, Program.Block l → ∀ k, s.InBody l k → (l = 10 → k ∉ E) →
    ∀ t, l ≤ t → t < l+4 → Adj (v t k) (v (t+1) k)

namespace Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)

def Places (E : Finset ℕ) (v : ℕ → ℕ → Site) : Prop :=
  ∀ x : HPos B.schedule.tape.word, (10 ≤ B.lineNo x → B.lineNo x ≤ 14 → B.loc x ∉ E) →
    f.pos x.val = v (B.lineNo x) (B.loc x)

theorem placed_at {E v} (p : B.Places f E v) {l k : ℕ} (a : l ≤ 20) (b : k < s.width l)
    (safe : 10 ≤ l → l ≤ 14 → k ∉ E) :
    ∃ x : HPos B.schedule.tape.word,
      B.lineNo x = l ∧ B.loc x = k ∧ f.pos x.val = v l k := by
  obtain ⟨t,rfl⟩ := row_exists a
  let m : Mark s := ⟨t,⟨k,b⟩⟩
  let x := m.site B.schedule.tape
  have u : B.lineNo x = row t.val := by rw [lineNo,arm,B.arm_site]
  have w : B.loc x = k := B.loc_site m
  refine ⟨x,u,w,?_⟩
  rw [p x (by rwa [u,w]),u,w]

theorem apart_in_word (x y : HPos B.schedule.tape.word) : ¬Along x.val y.val := by
  let T := B.schedule.tape
  obtain ⟨a,u⟩ := (T.letters x.val).mp x.property
  obtain ⟨b,v⟩ := (T.letters y.val).mp y.property
  rw [← u,← v,Along,T.rank_val,T.rank_val]
  rcases lt_trichotomy a b with h|h|h
  · have := T.sep h a.isLt
    omega
  · rw [h]
    omega
  have := T.sep h b.isLt
  omega

theorem by_neighbors (x y z : HPos B.schedule.tape.word) (ne : B.lineNo y ≠ B.lineNo z)
    (a : Adj (f.pos y.val) (f.pos x.val)) (b : Adj (f.pos x.val) (f.pos z.val)) : f.Full x := by
  have pair : ({y.val,z.val} : Finset _) ⊆ f.mates x.val := by
    intro i h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact Finset.mem_filter.mpr ⟨y.property,B.apart_in_word x y,adj_symm a⟩
    rw [Finset.mem_singleton.mp h]
    exact Finset.mem_filter.mpr ⟨z.property,B.apart_in_word x z,b⟩
  have h := Finset.card_le_card pair
  rw [Finset.card_pair (show y.val ≠ z.val from fun e => ne (congrArg B.lineNo (Subtype.ext e)))] at h
  exact le_antisymm (f.degree_le B.schedule.tape.capped x.property) h

end Program
end SquareHP.Rails.Size
