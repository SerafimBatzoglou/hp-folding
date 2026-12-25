module

public import SquareFold.Selection

/-! Section 2. Integer range reduction. The three construction
obligations below are explicit hypotheses of the reduction theorem. -/
@[expose] public section
namespace SquareFold
open SquareHP

def target (v : ℕ) := (69 * v + 199) / 200

theorem target_iff (v t : ℕ) : target v ≤ t ↔ 69 * v ≤ 200 * t := by
  unfold target
  omega

def firstCap (t : ℕ) := 1 + 200 * (t - 1) / 69

theorem firstCap_iff {t v : ℕ} (ht : 0 < t) : firstCap t ≤ v ↔ t ≤ target v := by
  unfold firstCap target
  omega

def request (B : ℕ) : ℕ :=
  let c := firstCap (target B)
  if special c ∧ c < B then c+1 else c

/-- Canonical index of each finite verification obligation. -/
def entry (i : Fin 292) : ℕ × ℕ :=
  if i.val < 290 then (firstCap (22 + i.val), 22 + i.val)
  else if i.val = 290 then (62,22) else (68,24)

theorem distinct_entries : Function.Injective entry := by
  intro i j h
  apply Fin.ext
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  clear h
  unfold entry at h₁ h₂
  split_ifs at h₁ h₂ <;> simp only [firstCap] at h₁ h₂ <;> omega

theorem request_le {B : ℕ} (l : 61 ≤ B) : request B ≤ B := by
  have h : firstCap (target B) ≤ B := by unfold firstCap target; omega
  simp only [request]
  split <;> omega

theorem finite_cover {B : ℕ} (l : 61 ≤ B) (u : B ≤ 900) :
    ∃ i, entry i = (request B,target B) := by
  have r : 22 ≤ target B ∧ target B ≤ 311 := by unfold target; omega
  simp only [request]
  split
  · rename_i h
    rcases h.1 with e|e
    · have ht : target B = 22 := by unfold firstCap at e; omega
      exact ⟨290,by rw [e,ht]; rfl⟩
    · have ht : target B = 24 := by unfold firstCap at e; omega
      exact ⟨291,by rw [e,ht]; rfl⟩
  · let i : Fin 292 := ⟨target B-22,by omega⟩
    have h : i.val < 290 := by simp only [i]; omega
    have e : 22 + i.val = target B := by simp only [i]; omega
    exact ⟨i,by rw [entry,ite_eq_left h,e]⟩

theorem budget_le (w : Word) : budget w ≤ cap w := by
  unfold budget
  split <;> omega

theorem request_special {w : Word} (l : 61 ≤ budget w)
    (h : special (request (budget w))) :
    twoEnds w ∧ selected w (request (budget w)) = hs w := by
  have eq : request (budget w) = budget w := by
    have e := request_le l
    simp only [request] at h e ⊢
    by_cases t : special (firstCap (target (budget w))) ∧ firstCap (target (budget w)) < budget w
    · rw [ite_eq_left t] at h
      unfold special at h t
      omega
    · rw [ite_eq_right t] at h e ⊢
      exact le_antisymm e (le_of_not_gt (fun v => t ⟨h,v⟩))
  have eb : budget w = cap w ∧ twoEnds w := by
    rw [eq] at h
    unfold budget at h ⊢
    by_cases t : special (cap w) ∧ ¬twoEnds w
    · rw [ite_eq_left t] at h
      unfold special at h t
      omega
    rw [ite_eq_right t] at h ⊢
    exact ⟨rfl, Classical.byContradiction fun n => t ⟨h,n⟩⟩
  refine ⟨eb.2,tie_all (eq.trans eb.1) ?_⟩
  unfold special at h
  omega

/-- A deterministic family of candidate searches, before proving its
running time. The population comparison uses only the input word. -/
structure Plans where
  small : (w : Word) → Fold w
  middle : (w : Word) → ℕ → Fold w
  large : (w : Word) → Fold w

namespace Plans
variable (p : Plans)

def run (w : Word) : Fold w :=
  if 450 ≤ lo w then p.large w
  else if 61 ≤ budget w then p.middle w (request (budget w))
  else p.small w

def Small : Prop :=
  (∀ w, lo w ≤ 25 → 3 * optimum w ≤ 8 * (p.small w).score) ∧
  (∀ w, 26 ≤ lo w → 21 ≤ (p.small w).score)

def Middle : Prop :=
  ∀ (i : Fin 292) (w : Word), (entry i).1 ≤ cap w →
    (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

def Large : Prop :=
  ∀ w, 450 ≤ lo w → 69 * cap w ≤ 200 * paid (p.large w) (selected w (cap w))

theorem small_bonus (h : p.Small) (w : Word) (v : optimum w ≤ 56) :
    3 * optimum w ≤ 8 * (p.small w).score := by
  by_cases m : lo w ≤ 25
  · exact h.1 w m
  have := h.2 w (by omega)
  omega

/-- Logical assembly only. No table outcomes or algorithms are assumed
as axioms in this library. -/
theorem reduce (s : p.Small) (m : p.Middle) (a : p.Large) (w : Word) :
    target (optimum w) ≤ (p.run w).score := by
  have e := optimum_bound w
  have d := budget_le w
  rw [target_iff,run]
  split
  · rename_i h
    have := a w h
    have := restore (p.large w) (selected_sub w (cap w))
    omega
  · rename_i h
    split
    · rename_i b
      have t : budget w ≤ 900 := by unfold cap at d; split at d <;> omega
      obtain ⟨i,eq⟩ := finite_cover b t
      have q := m i w
      rw [eq] at q
      have r := q ((request_le b).trans d) (request_special b)
      have v : target (budget w) ≤ (p.middle w (request (budget w))).score :=
        r.trans (restore _ (selected_sub w _))
      rw [target_iff] at v
      omega
    · by_cases u : lo w ≤ 25
      · have := s.1 w u
        omega
      have := s.2 w (by omega)
      omega

end Plans
end SquareFold
