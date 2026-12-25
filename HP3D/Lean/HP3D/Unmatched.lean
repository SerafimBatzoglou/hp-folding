module

public import HP3D.Ordered

/-! The loan count is exactly the number of chosen edges. The
unmatched-long count is independent of the order of the scan. -/
@[expose] public section
namespace HP3D.Scan
open Lower Lower.Menu Finset

def used (e : Edges) (i : ℕ) : Bool := e i || e (i+1)
def mate (e : Edges) (i : ℕ) : ℕ := if e i then i-1 else i+1
def miss (a : Gaps) (e : Edges) (i : ℕ) := decide (2 ≤ gap a i) && !used e i

def bits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.bit (f 0) (bits (fun i => f (i+1)) n)

def word (a : Gaps) (e : Edges) := bits (miss a e) a.length

variable {a : Gaps} {e : Edges} {i : ℕ}

theorem bit_eq (f : ℕ → Bool) {n : ℕ} (h : i < n) :
    (bits f n).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [bits]
    cases i with
    | zero => rw [Nat.testBit_bit_zero]
    | succ i => rw [Nat.testBit_bit_succ]; exact ih _ (by omega)

theorem Matching.partner (h : Matching a e) (u : used e i) :
    (mate e i + 1 = i ∨ mate e i = i+1) ∧ mate e (mate e i) = i ∧
    (gap a i = 0 ∧ 2 ≤ gap a (mate e i) ∨ 2 ≤ gap a i ∧ gap a (mate e i) = 0) := by
  by_cases t : e i = true
  · cases i with
    | zero => rw [h.zero] at t; contradiction
    | succ i =>
      have n : e i = false := by
        cases w : e i
        · rfl
        rw [h.separate i w] at t; contradiction
      simp only [mate,t,ite_true,Nat.add_sub_cancel,n,Bool.false_eq_true,ite_false]
      have := h.allowed i t
      unfold legal at this
      exact ⟨.inl trivial,trivial,by omega⟩
  have k : e (i+1) = true := by simpa [used,t] using u
  simpa [mate,t,k,legal] using h.allowed i k

theorem Matching.loans (h : Matching a e) : Loans a (word a e) := by
  have proof (j : ℕ) (l : j < a.length) (v : (word a e).testBit j = false)
      (m : 2 ≤ a[j]?.getD 0) : used e j ∧ 2 ≤ gap a j := by
    have r : 2 ≤ gap a j := by
      unfold gap; rw [List.getElem?_eq_getElem l] at m ⊢; exact m
    rw [word,bit_eq _ l] at v
    exact ⟨by simpa [miss,r] using v,r⟩
  refine ⟨mate e,?_,?_⟩
  · intro j l v m
    obtain ⟨u,r⟩ := proof j l v m
    obtain ⟨b,_,t⟩ := h.partner u
    refine ⟨b,?_⟩
    have w : gap a (mate e j) = 0 := by omega
    unfold gap at w
    cases q : a[mate e j]? <;> simp [q] at w ⊢
    exact w
  intro j l v m k d w n eq
  have r := (h.partner (proof j l v m).1).2.1
  have s := (h.partner (proof k d w n).1).2.1
  rw [eq,s] at r
  exact r.symm

def longSet (a : Gaps) := (range a.length).filter fun j => 2 ≤ gap a j

theorem long_card (a : Gaps) : (longSet a).card = longs a := by
  unfold longSet
  rw [card_filter]
  induction a with
  | nil => simp [longs]
  | cons k a ih =>
    rw [List.length_cons,sum_range_succ',longs,add_comm]
    simpa [gap] using! ih

def endpoint (a : Gaps) (j : ℕ) := if gap a j = 0 then j+1 else j

theorem Matching.long_end (h : Matching a e) (l : i ∈ pairs a e) :
    endpoint a i ∈ (longSet a).filter (fun j => used e j) := by
  have t := h.mem.mp l
  have w := h.allowed i t
  have z := legal_bound w
  simp only [longSet,mem_filter,mem_range,endpoint,used,Bool.or_eq_true]
  unfold legal at w
  split <;> simp [t] <;> omega

theorem Matching.matched (h : Matching a e) :
    (pairs a e).card = ((longSet a).filter fun j => used e j).card := by
  apply card_bij (fun i _ => endpoint a i)
  · exact fun _ t => h.long_end t
  · intro j p k q eq
    have := h.sep p q
    dsimp only [endpoint] at eq
    split_ifs at eq <;> omega
  intro j l
  simp only [longSet,mem_filter,mem_range,used,Bool.or_eq_true] at l
  rcases l with ⟨⟨_,g⟩,t|t⟩
  · cases j with
    | zero => rw [h.zero] at t; contradiction
    | succ j =>
      refine ⟨j,h.mem.mpr t,?_⟩
      have := h.allowed j t
      unfold legal at this
      unfold endpoint; split <;> omega
  exact ⟨j,h.mem.mpr t,by unfold endpoint; split <;> omega⟩

theorem ones_card (m n : ℕ) :
    ones m n = ((range n).filter fun i => m.testBit i).card := by
  rw [card_filter]
  induction n with
  | zero => simp [ones]
  | succ n ih => rw [ones,ih,sum_range_succ]

theorem Matching.total (h : Matching a e) :
    (pairs a e).card + ones (word a e) a.length = longs a := by
  rw [h.matched,← long_card,ones_card]
  have t : ((range a.length).filter fun j => (word a e).testBit j) =
      (longSet a).filter fun j => ¬used e j := by
    ext j
    simp only [longSet,mem_filter,mem_range]
    by_cases b : j < a.length
    · rw [word,bit_eq _ b]
      simp [b,miss]
    simp [b]
  rw [t]
  exact card_filter_add_card_filter_not _

def v (a : Gaps) := (pairs a (left a)).card
def x (a : Gaps) := longs a - v a

theorem left_misses (a : Gaps) : ones (word a (left a)) a.length = x a := by
  have := (left_ok a).total
  unfold x v; omega

theorem right_misses (a : Gaps) : ones (word a (right a)) a.length = x a := by
  have := (right_ok a).total
  unfold x v; rw [same]; omega

theorem rates (a : Gaps) :
    35*a.length + 12*positives a ≤ 12*value 4 a + 9*x a + 1438 ∧
    149*a.length + 50*positives a ≤ 50*value 4 a + 60*x a + 4402 := by
  have r := (left_ok a).loans.rows
  rw [← left_misses]
  exact ⟨offer33 a _ r,offer34 a _ r⟩

end HP3D.Scan
