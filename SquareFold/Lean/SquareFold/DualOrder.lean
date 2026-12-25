module

public import SquareFold.Suffix

/-! Color exchange and rotation can be used together on balanced
orders. Either operation preserves the set of physical gap vectors. -/
@[expose] public section
namespace SquareFold.Circle.Orbit
variable {n k r m : ℕ} {g : Fin n → ℕ} {c : Fin n → Bool} {l : List ℕ}

theorem flip_valid (v : valid m 0 c g) : valid m 0 (flip c) g := by
  have a := flip_count c
  have b := v.1
  have d := v.2.1
  refine ⟨v.1,by omega,v.2.2.1,?_,v.2.2.2.2⟩
  intro i
  rw [v.2.2.2.1]
  simp [flip]

def Least (c : Fin n → Bool) := Canonical c ∧ ∀ a, key c ≤ key (flip c ∘ rot a)

theorem least (all : ∀ (c : Fin n → Bool) (g : Fin n → ℕ),
    valid m 0 c g → Least c → Wins m g)
    (v : valid m 0 c g) : Wins m g := by
  suffices ∀ t, ∀ (b : Fin n → Bool) (h : Fin n → ℕ), valid m 0 b h →
      key b = t → Wins m h from this _ c g v rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro b h good e
    by_cases a : Canonical b
    · by_cases second : ∀ i, key b ≤ key (flip b ∘ rot i)
      · exact all _ _ good ⟨a,second⟩
      push Not at second
      obtain ⟨i,lt⟩ := second
      exact undo (ih _ (lt.trans_eq e) _ _ (valid_rot (flip_valid good) i) rfl)
    unfold Canonical at a
    push Not at a
    obtain ⟨i,lt⟩ := a
    exact undo (ih _ (lt.trans_eq e) _ _ (valid_rot good i) rfl)

def opposite (l : List ℕ) (a : Fin n) :=
  decide (key (flip (lowerBits n l) ∘ rot a) < key (lowerBits n l))

theorem discard (canon : Least c) (p : Incomplete c k r l) {a : Fin n}
    (h : opposite l a = true) : False := by
  have lo : ∀ i, lowerBits n l i = true → c i = true :=
    fun i e => ((p.acc i).mp (of_decide_eq_true e)).2
  have hi : key (flip c ∘ rot a) ≤ key (flip (lowerBits n l) ∘ rot a) := by
    apply mono
    intro i e
    simp only [Function.comp_apply,flip,Bool.not_eq_true'] at *
    cases he : lowerBits n l (rot a i) with
    | false => rfl
    | true => exact absurd (lo _ he) (by simp [e])
  exact (not_lt.mpr ((mono lo).trans ((canon.2 _).trans hi))) (of_decide_eq_true h)

end SquareFold.Circle.Orbit
