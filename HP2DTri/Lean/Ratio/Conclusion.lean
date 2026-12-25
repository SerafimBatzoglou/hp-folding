module
public import Ratio.Ledger
public import Ratio.Encoding

/-! The global target reduces to lower bounds on actual walks. -/
@[expose] public section
namespace Ratio
open Letter

theorem Fold.small {w : Word} (f : Fold w) (h : w.count H ≤ 1) : f.score = 0 := by
  rw [← hs_count] at h
  rw [score,Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨i,j⟩ m
  obtain ⟨a,b,_,sep⟩ := (f.mem_contacts).mp m
  have eq := Finset.card_le_one.mp h i (mem_hs.mpr a) j (mem_hs.mpr b)
  subst i
  omega

def Rate (w : Flags) (s : ℕ) : Prop := 5 * budget w ≤ 14 * (s : ℤ) + 43

def Paid (w : Flags) (s : ℕ) : Prop :=
  budget w + 7 ≤ 3 * (s : ℤ) + left w + right w

theorem Rate.long {w : Flags} {s : ℕ} (hs : Rate w s) (hn : 72 ≤ w.length) :
    Paid w s := by
  have := budget_ge w
  have := left_ge w
  have := right_ge w
  unfold Rate at hs
  unfold Paid
  omega

theorem rate_conclusion {w : Flags} {s t : ℕ}
    (cap : 2 * (t : ℤ) + left w + right w ≤ budget w + 7)
    (hs : Rate w s) (finite : w.length ≤ 71 → 2 * t ≤ 3 * s) : Guarantee s t := by
  have := left_ge w
  have := right_ge w
  constructor
  · by_cases h : 72 ≤ w.length
    · have p := hs.long h
      unfold Paid at p
      omega
    · exact finite (by omega)
  · unfold Rate at hs
    omega

abbrev Solver := (w : Word) → Fold w

def HasRate (solve : Solver) : Prop :=
  ∀ (l n : ℕ) (ns : List ℕ) (r : ℕ),
    Rate ((n::ns).map flag) (solve (spell l (n::ns) r)).score

def ShortCases (solve : Solver) : Prop :=
  ∀ (l n : ℕ) (ns : List ℕ) (r : ℕ), (n::ns).length ≤ 71 →
    ∀ f : Fold (spell l (n::ns) r), 2 * f.score ≤ 3 * (solve (spell l (n::ns) r)).score

theorem sufficient {solve : Solver} (time : Timed solve) (rate : HasRate solve)
    (short : ShortCases solve) : TwoThirds := by
  refine ⟨solve,time,?_⟩
  intro w f
  by_cases h : w.count H ≤ 1
  · rw [f.small h]
    unfold Guarantee
    omega
  rcases parse w with ⟨l,rfl⟩|⟨l,ns,r,rfl⟩
  · simp at h
  cases ns with
  | nil => simp at h
  | cons n ns =>
    apply rate_conclusion f.conflict_gaps (rate l n ns r)
    intro le
    rw [List.length_map] at le
    exact short l n ns r le f

end Ratio
