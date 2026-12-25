module

public import SquareFold.MixedSearch

/-! Work from inner to outer pairs. For each first pair at a
given length retain a continuation using the fewest singletons. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {m p q : Pair} {L R : List Pair} {r : ℕ}

theorem trans (h : m.Before p) (k : p.Before q) : m.Before q := by
  have grow {x y : ℤ} {i s j : Bool} (a : Gap x i s y j) :
      x+2 ≤ y ∧ (y-x)%2 = 0 := by
    unfold Gap at a
    split at a <;> omega
  have := grow h.1
  have := grow h.2
  have := grow k.1
  have := grow k.2
  unfold Pair.Before Gap
  split_ifs <;> omega

def fits (m : Pair) (L : List Pair) :=
  match L.head? with
  | none => true
  | some p => decide (m.Before p)

theorem fits_ok (p : L.Pairwise Pair.Before) :
    fits m L = true ↔ (m::L).Pairwise Pair.Before := by
  cases L with
  | nil => simp [fits]
  | cons a L =>
    rw [List.pairwise_cons, List.forall_mem_cons]
    simp only [fits,List.head?_cons,decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h,fun _ i => trans h ((List.pairwise_cons.mp p).1 _ i)⟩,p⟩,
      fun h => h.1.1⟩

def best (T : List (List Pair)) := T.argmin (List.countP Pair.single)

theorem best_le {T : List (List Pair)} (e : L ∈ T) :
    ∃ S, best T = some S ∧ S.countP Pair.single ≤ L.countP Pair.single := by
  cases h : best T with
  | none =>
    rw [best,List.argmin_eq_none] at h
    simp [h] at e
  | some S => exact ⟨S,rfl,List.le_of_mem_argmin e h⟩

def extend (b : Board w) (T : List (List Pair)) (m : Pair) :=
  if checkPair b m then (best (T.filter (fits m))).map (m :: ·) else none

def table (b : Board w) : ℕ → List (List Pair)
  | 0 => [[]]
  | k+1 => (alphabet b.n).filterMap (extend b (table b k))

theorem table_size (b : Board w) (r : ℕ) :
    (table b (r+1)).length ≤ 4*((2*b.n.toNat)*(2*b.n.toNat)) := by
  rw [table, ← alphabet_size]
  exact List.length_filterMap_le _ _

theorem table_ok (e : L ∈ table b r) :
    L.length = r ∧ (∀ m ∈ L, m.Valid b) ∧ L.Pairwise Pair.Before := by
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
      obtain ⟨j,k⟩ := List.mem_filter.mp (List.argmin_mem i)
      obtain ⟨len,g,p⟩ := ih j
      exact ⟨by simp [len],List.forall_mem_cons.mpr ⟨checkPair_ok.mp h,g⟩,(fits_ok p).mp k⟩
    contradiction

theorem representative (letters : ∀ m ∈ L, m ∈ alphabet b.n)
    (good : ∀ m ∈ L, m.Valid b) (p : L.Pairwise Pair.Before) :
    ∃ R ∈ table b L.length, R.head? = L.head? ∧ R.countP Pair.single ≤ L.countP Pair.single := by
  induction L with
  | nil => exact ⟨[],by simp [table],rfl,le_rfl⟩
  | cons m L ih =>
    obtain ⟨a,l⟩ := List.forall_mem_cons.mp letters
    obtain ⟨h,g⟩ := List.forall_mem_cons.mp good
    obtain ⟨R,i,k,lim⟩ := ih l g (List.pairwise_cons.mp p).2
    have ok : fits m R = true := by
      rw [fits,k]
      exact (fits_ok (List.pairwise_cons.mp p).2).mpr p
    obtain ⟨S,win,c⟩ := best_le (List.mem_filter.mpr ⟨i,ok⟩)
    refine ⟨m::S,?_,rfl,?_⟩
    · rw [List.length_cons,table,List.mem_filterMap]
      exact ⟨m,a,by simp [extend,checkPair_ok.mpr h,win]⟩
    simp only [List.countP_cons]
    omega

end SquareFold.Mixed
