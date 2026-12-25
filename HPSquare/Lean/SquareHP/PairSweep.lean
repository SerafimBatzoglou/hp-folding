module

public import SquareHP.FoldPacking

/-! A deterministic alternative to computing the exceptional set in
    the structural proof. Scan all ordered pairs, including loops.
    Delete both endpoints of each remaining violation. -/
@[expose] public section
namespace SquareHP.Sweep
abbrev Pair := ℕ × ℕ
variable (ok : ℕ → ℕ → Prop) [∀ i j, Decidable (ok i j)]

def add (t : Pair) (D : Finset ℕ) :=
  if t.1 ∈ D ∨ t.2 ∈ D ∨ ok t.1 t.2 then D else insert t.1 (insert t.2 D)

def scan (ts : List Pair) := ts.foldr (add ok) (∅ : Finset ℕ)

theorem grow (t : Pair) (D : Finset ℕ) : D ⊆ add ok t D := by
  intro i m
  unfold add
  split
  · exact m
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)

theorem covers (ts : List Pair) : ∀ t ∈ ts,
    t.1 ∈ scan ok ts ∨ t.2 ∈ scan ok ts ∨ ok t.1 t.2 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro u m
    change u.1 ∈ add ok t (scan ok ts) ∨ u.2 ∈ add ok t (scan ok ts) ∨ ok u.1 u.2
    rcases List.mem_cons.mp m with rfl|m
    · unfold add
      split
      · assumption
      simp
    rcases ih u m with h|h|h
    · exact .inl (grow ok t _ h)
    · exact .inr (.inl (grow ok t _ h))
    · exact .inr (.inr h)

theorem subset {I : Finset ℕ} (ts : List Pair)
    (locality : ∀ t ∈ ts, t.1 ∈ I ∧ t.2 ∈ I) : scan ok ts ⊆ I := by
  induction ts with
  | nil => exact Finset.empty_subset _
  | cons t ts ih =>
    have a := locality t (by simp)
    have b := ih (fun u m => locality u (List.mem_cons_of_mem _ m))
    change add ok t (scan ok ts) ⊆ I
    unfold add
    split
    · exact b
    exact Finset.insert_subset_iff.mpr ⟨a.1,Finset.insert_subset_iff.mpr ⟨a.2,b⟩⟩

theorem charge {U D : Finset ℕ} {t : Pair} (hit : t.1 ∈ U ∨ t.2 ∈ U ∨ ok t.1 t.2)
    (b : D.card ≤ 2*(D ∩ U).card) :
    (add ok t D).card ≤ 2*(add ok t D ∩ U).card := by
  unfold add
  split
  · exact b
  rename_i n
  obtain ⟨a,c,w⟩ := not_or.mp n |>.imp_right not_or.mp
  let E := insert t.1 (insert t.2 D)
  have sub : D ∩ U ⊂ E ∩ U := by
    constructor
    · intro x m
      obtain ⟨l,r⟩ := Finset.mem_inter.mp m
      exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem l),r⟩
    intro bad
    rcases hit with m|m|m
    · exact a (Finset.mem_inter.mp (bad (Finset.mem_inter.mpr ⟨by simp [E],m⟩))).1
    · exact c (Finset.mem_inter.mp (bad (Finset.mem_inter.mpr ⟨by simp [E],m⟩))).1
    exact w m
  have z := Finset.card_lt_card sub
  have k : E.card ≤ D.card+2 := by
    have := Finset.card_insert_le t.2 D
    have := Finset.card_insert_le t.1 (insert t.2 D)
    unfold E
    omega
  change E.card ≤ 2*(E ∩ U).card
  omega

theorem cost (ts : List Pair) {U : Finset ℕ}
    (hit : ∀ t ∈ ts, t.1 ∈ U ∨ t.2 ∈ U ∨ ok t.1 t.2) : (scan ok ts).card ≤ 2*U.card := by
  suffices h : (scan ok ts).card ≤ 2*(scan ok ts ∩ U).card from
    h.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.inter_subset_right))
  induction ts with
  | nil => simp [scan]
  | cons t ts ih =>
    exact charge ok (hit t (by simp)) (ih fun u m => hit u (List.mem_cons_of_mem _ m))

end SquareHP.Sweep
