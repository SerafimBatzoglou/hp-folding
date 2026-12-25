module

public import SquareHP.Spelled

/-! Alternate sections with connecting movements. Require pairwise
    exclusion except at the two ends of each link. -/
@[expose] public section
namespace SquareHP.Draw

def withinSeries (l h : ℕ) (S T : ℕ → Regions) (R : Regions) :=
  ∀ r, r ≤ 4 → ∀ p, R r p →
    (∃ i, l ≤ i ∧ i ≤ h ∧ S i r p) ∨ (∃ i, l ≤ i ∧ i < h ∧ T i r p)

structure Series (c : Times) (E : Finset ℕ) (l h : ℕ) (a b : ℕ → ℕ) (x y : ℕ → Ports)
    (S T : ℕ → Regions) : Prop where
  clock : ∀ r, r ≤ 4 → Monotone (c r)
  each : ∀ i, l ≤ i → i ≤ h → Spelled c E (a i) (b i) (x i) (y i) (S i)
  link : ∀ i, l ≤ i → i < h → Spelled c E (b i) (a (i+1)) (y i) (x (i+1)) (T i)
  fromSite : ∀ i, l ≤ i → i < h → Touch (S i) (T i) (y i)
  toSite : ∀ i, l ≤ i → i < h → Touch (T i) (S (i+1)) (x (i+1))
  bodies : ∀ i j, l ≤ i → i < j → j ≤ h → Apart (S i) (S j)
  links : ∀ i j, l ≤ i → i < j → j < h → Apart (T i) (T j)
  others : ∀ i j, l ≤ i → i ≤ h → l ≤ j → j < h → i ≠ j → i ≠ j+1 → Apart (S i) (T j)

theorem Series.assemble {c E l h a b x y S T} (g : Series c E l h a b x y S T)
    {k : ℕ} (lo : l ≤ k) (hi : k ≤ h) :
    ∃ R, Spelled c E (a l) (b k) (x l) (y k) R ∧ withinSeries l k S T R := by
  induction k, lo using Nat.le_induction with
  | base =>
    exact ⟨_,g.each l le_rfl hi,fun _ _ _ w => .inl ⟨l,le_rfl,le_rfl,w⟩⟩
  | succ k u ih =>
    obtain ⟨R,d,cover⟩ := ih (by omega)
    have A : Touch R (T k) (y k) := by
      intro r i s j p m n
      rcases cover r i p m with ⟨o,w,e,t⟩|⟨o,w,e,t⟩
      · rcases e.eq_or_lt with rfl|lt
        · exact g.fromSite o w hi r i s j p t n
        exact (g.others o k w (by omega) u hi lt.ne (by omega) r i s j p t n).elim
      exact (g.links o k w e hi r i s j p t n).elim
    have B : Apart R (S (k+1)) := by
      intro r i s j p m n
      rcases cover r i p m with ⟨o,w,e,t⟩|⟨o,w,e,t⟩
      · exact g.bodies o _ w (by omega) hi r i s j p t n
      exact g.others _ o (by omega) hi w (by omega) (by omega) (by omega) s j r i p n t
    have q := d.join (g.link k u hi) g.clock A
    refine ⟨_,q.join (g.each (k+1) (by omega) hi) g.clock ((g.toSite k u hi).prepend B),?_⟩
    intro r i p m
    rcases m with (z|z)|z
    · rcases cover r i p z with ⟨o,w,e,t⟩|⟨o,w,e,t⟩
      · exact .inl ⟨o,w,by omega,t⟩
      exact .inr ⟨o,w,by omega,t⟩
    · exact .inr ⟨k,u,by omega,z⟩
    exact .inl ⟨k+1,by omega,le_rfl,z⟩

end SquareHP.Draw
