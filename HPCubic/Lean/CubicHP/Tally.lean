module

public import CubicHP.Combined

/-! Prefix counts and their inverse. Timestamps always refer to the original
backbone. The inverse returns the length when the requested rank is absent. -/
@[expose] public section
namespace CubicHP.Ratio
open scoped Classical
noncomputable section

def tally (p : ℕ → Prop) (n : ℕ) : ℕ :=
  ((Finset.range n).filter p).card

namespace tally
variable {p q : ℕ → Prop} {i j n r : ℕ}

theorem sum (p : ℕ → Prop) (n : ℕ) :
    tally p n = ∑ i ∈ Finset.range n, if p i then 1 else 0 := by
  simp [tally]

@[simp] theorem zero (p : ℕ → Prop) : tally p 0 = 0 := by simp [tally]

theorem step (p : ℕ → Prop) (n : ℕ) :
    tally p (n+1) = tally p n + if p n then 1 else 0 := by
  rw [sum,sum,Finset.sum_range_succ]

theorem mono (p : ℕ → Prop) (h : i ≤ j) : tally p i ≤ tally p j :=
  Finset.card_le_card (Finset.filter_subset_filter p (Finset.range_mono h))

theorem bound (p : ℕ → Prop) (n : ℕ) : tally p n ≤ n := by
  simpa [tally] using Finset.card_le_card (Finset.filter_subset p (Finset.range n))

theorem congr (h : ∀ i < n, p i ↔ q i) : tally p n = tally q n := by
  unfold tally
  rw [Finset.filter_congr (fun i hi => h i (Finset.mem_range.mp hi))]

theorem split (p q : ℕ → Prop) (n : ℕ) :
    tally p n = tally (fun i => p i ∧ q i) n + tally (fun i => p i ∧ ¬ q i) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step,step,step,ih]
    by_cases h : q n <;> simp [h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem quota (p : ℕ → Prop) (m n : ℕ) :
    tally (fun i => p i ∧ tally p i < m) n = min (tally p n) m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step,step,ih]
    by_cases a : p n <;> by_cases b : tally p n < m <;> simp [a,b] <;> omega

def locate (p : ℕ → Prop) (n r : ℕ) : ℕ :=
  tally (fun j => tally p (j+1) ≤ r) n

theorem locate_end (h : tally p n ≤ r) : locate p n r = n := by
  rw [locate,tally]
  refine (congrArg Finset.card ?_).trans (Finset.card_range n)
  ext j
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  exact fun hj => (mono p (Finset.mem_range.mp hj)).trans h

theorem locate_spec (h : r < tally p n) :
    locate p n r < n ∧ p (locate p n r) ∧ tally p (locate p n r) = r := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    have e : locate p (n+1) r = locate p n r := by
      unfold locate
      rw [step,ite_eq_right (Nat.not_le.mpr h),Nat.add_zero]
    rw [e]
    by_cases a : r < tally p n
    · obtain ⟨hi,hp,hr⟩ := ih a
      exact ⟨by omega,hp,hr⟩
    rw [locate_end (by omega : tally p n ≤ r)]
    rw [step] at h
    split at h <;> first | omega | exact ⟨by omega,by assumption,by omega⟩

theorem before (a : i < j) (b : p i) : tally p i < tally p j := by
  have h := mono p (show i+1 ≤ j from a)
  rw [step,ite_eq_left b] at h
  exact h

theorem locate_tally (h : i < n) (a : p i) : locate p n (tally p i) = i := by
  obtain ⟨_,b,e⟩ := locate_spec (before h a)
  rcases lt_trichotomy (locate p n (tally p i)) i with l|l|l
  · exact False.elim ((before l b).ne e)
  · exact l
  · exact False.elim ((before l a).ne e.symm)

theorem locate_lt (hr : r < tally p n) :
    locate p n r < i ↔ r < tally p i := by
  obtain ⟨_,b,e⟩ := locate_spec hr
  exact ⟨fun l => e ▸ before l b,fun l => by
    by_contra! m
    have := mono p m
    omega⟩

/-- Count an arbitrary property on the rank interval or on the source. -/
theorem pull (p q : ℕ → Prop) (n : ℕ) :
    tally (fun r => q (locate p n r)) (tally p n) = tally (fun i => p i ∧ q i) n := by
  apply Finset.card_bij (fun r _ => locate p n r)
  · intro r hr
    simp only [Finset.mem_filter,Finset.mem_range] at hr ⊢
    obtain ⟨a,b,_⟩ := locate_spec hr.1
    exact ⟨a,b,hr.2⟩
  · intro r hr s hs e
    have a := (locate_spec (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).2.2
    have b := (locate_spec (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)).2.2
    exact a.symm.trans ((congrArg (tally p) e).trans b)
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi ⊢
    exact ⟨tally p i,⟨before hi.1 hi.2.1,by rw [locate_tally hi.1 hi.2.1]; exact hi.2.2⟩,
      locate_tally hi.1 hi.2.1⟩

end tally

namespace Cost
open CubicHP.Machine.Stack

variable {U : Type} {x : U → Bits} {n r : U → ℕ} {p : U → ℕ → Prop}

def Query (x : U → Bits) (p : U → ℕ → Prop) : Prop :=
  ∀ {V : Type} (g : V → U) {w : V → Bits} {j : V → ℕ},
    Writes w (fun v => x (g v)) → Num w j → Test w (fun v => p (g v) (j v))

theorem Query.via {V : Type} {w : V → Bits} (h : Query x p) (f : V → U)
    (s : Writes w (fun v => x (f v))) : Query w (fun v => p (f v)) :=
  fun {_} g {_ _} src j => h (f ∘ g) (Writes.via s g src) j

theorem Num.tallyOf (h : Num x n) (test : Query x p) :
    Num x (fun u => tally (p u) (n u)) := by
  apply (h.sum (f := fun u i => if p u i then 1 else 0)
    (fun {_} g {_ _} src j => (test g src j).cond (Num.lit _ 1) (Num.lit _ 0))).congr
  exact fun _ => (tally.sum _ _).symm

theorem Num.locate (h : Num x n) (a : Num x r) (test : Query x p) :
    Num x (fun u => tally.locate (p u) (n u) (r u)) := by
  apply h.tallyOf (p := fun u i => tally (p u) (i+1) ≤ r u)
  intro V g y j src t
  exact (Num.tallyOf t.succ (test.via g src)).cmp (a.via g src)

theorem Num.any (h : Num x n) (test : Query x p) :
    Test x (fun u => ∃ i < n u, p u i) := by
  have neg := h.all (p := fun u i => ¬p u i) (fun {_} g {_ _} src j => (test g src j).neg)
  exact neg.neg.iff fun _ => by simp

end Cost
end
end CubicHP.Ratio
