module

public import SquareFold.CloseSearch

/-! Retain one continuation for each first match. The complete
list of fixed-length chains is needed only in the correctness proof. -/
@[expose] public section
namespace SquareFold.Swing.Near
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {m p q : Matchup}
  {L R : List Matchup} {r : ℕ}

theorem trans (h : Approach m p) (k : Approach p q) : Approach m q := by
  have aux {a c : Matchup} (z : Approach a c) :
      a.x+2 ≤ c.x ∧ (c.x-a.x)%2 = 0 ∧ c.y+2 ≤ a.y ∧ (a.y-c.y)%2 = 0 := by
    rcases c with ⟨i,x,y⟩
    cases i <;> simp only [Approach,Bool.false_eq_true,↓reduceIte] at z ⊢ <;> omega
  have := aux h
  have := aux k
  rcases q with ⟨i,x,y⟩
  cases i <;> simp only [Approach,Bool.false_eq_true,↓reduceIte] at * <;> omega

def fits (m : Matchup) (L : List Matchup) :=
  match L.head? with
  | none => true
  | some p => decide (Approach m p)

theorem fits_ok (p : L.Pairwise Approach) :
    fits m L = true ↔ (m::L).Pairwise Approach := by
  cases L with
  | nil => simp [fits]
  | cons a L =>
    rw [List.pairwise_cons, List.forall_mem_cons]
    simp only [fits,List.head?_cons,decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h,fun _ i => trans h ((List.pairwise_cons.mp p).1 _ i)⟩,p⟩,
      fun h => h.1.1⟩

def extend (b : Board w) (T : List (List Matchup)) (m : Matchup) :=
  if checkPair b m then (T.find? (fits m)).map (m :: ·) else none

def table (b : Board w) : ℕ → List (List Matchup)
  | 0 => [[]]
  | k+1 => (alphabet b.n).filterMap (extend b (table b k))

theorem table_size (b : Board w) (r : ℕ) :
    (table b (r+1)).length ≤ 2*((2*b.n.toNat)*(2*b.n.toNat)) := by
  rw [table, ← alphabet_size]
  exact List.length_filterMap_le _ _

theorem table_ok (e : L ∈ table b r) :
    L.length = r ∧ (∀ m ∈ L, m.Close b) ∧ L.Pairwise Approach := by
  induction r generalizing L with
  | zero =>
    simp only [table,List.mem_singleton] at e
    subst L
    simp
  | succ r ih =>
    rw [table,List.mem_filterMap] at e
    obtain ⟨m,_,v⟩ := e
    unfold extend at v
    split at v
    · rename_i h
      obtain ⟨R,i,rfl⟩ := Option.map_eq_some_iff.mp v
      obtain ⟨len,g,p⟩ := ih (List.mem_of_find?_eq_some i)
      exact ⟨by simp [len],List.forall_mem_cons.mpr ⟨checkPair_ok.mp h,g⟩,
        (fits_ok p).mp (List.find?_some i)⟩
    contradiction

theorem representative (letters : ∀ m ∈ L, m ∈ alphabet b.n)
    (good : ∀ m ∈ L, m.Close b) (p : L.Pairwise Approach) :
    ∃ R ∈ table b L.length, R.head? = L.head? := by
  induction L with
  | nil => exact ⟨[],by simp [table],rfl⟩
  | cons m L ih =>
    obtain ⟨a,l⟩ := List.forall_mem_cons.mp letters
    obtain ⟨h,g⟩ := List.forall_mem_cons.mp good
    obtain ⟨R,i,k⟩ := ih l g (List.pairwise_cons.mp p).2
    have ok : fits m R = true := by
      rw [fits,k]
      exact (fits_ok (List.pairwise_cons.mp p).2).mpr p
    cases eq : (table b L.length).find? (fits m) with
    | none => exact (List.find?_eq_none.mp eq R i ok).elim
    | some S =>
      refine ⟨m::S,?_,rfl⟩
      rw [List.length_cons,table,List.mem_filterMap]
      exact ⟨m,a,by simp [extend,checkPair_ok.mpr h,eq]⟩

def solve (b : Board w) (r : ℕ) := (table b r).head?

theorem solve_none : solve b (r+1) = none ↔ Low b r := by
  rw [solve,List.head?_eq_none_iff]
  constructor
  · intro eq h
    obtain ⟨L,i,a,p⟩ := normalized h
    obtain ⟨len,g⟩ := (mem_chains _ _).mp i
    obtain ⟨S,j,_⟩ := representative g a p
    rw [len,eq] at j
    contradiction
  intro low
  by_contra no
  obtain ⟨L,i⟩ := List.exists_mem_of_ne_nil _ no
  obtain ⟨e,a,p⟩ := table_ok i
  exact low ⟨L,a,p,e⟩

theorem solve_some (h : solve b r = some L) :
    L.length = r ∧ (∀ m ∈ L, m.Close b) ∧ L.Pairwise Approach ∧
    ∃ f : Fold w, 2*(r:ℤ) ≤ 1 + paid f b.sites := by
  have i : L ∈ table b r := List.mem_of_mem_head? h
  obtain ⟨e,a,p⟩ := table_ok i
  exact ⟨e,a,p,(show ChainSize b r from ⟨L,a,p,e⟩).paid_bound⟩

end SquareFold.Swing.Near
