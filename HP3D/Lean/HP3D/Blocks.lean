module

public import HP3D.Charged
public import HP3D.Join
public import Mathlib.Data.Nat.Find

/-! Blocks of complete H followed by P runs. An extra final zero records the last H.
Prices are in units of 1/5876 of an edge. -/
@[expose] public section
namespace HP3D
open FccHP Letter

def body : Gaps → Word
  | [] => []
  | k :: a => H :: (List.replicate k P ++ body a)

@[simp] theorem body_add (a b : Gaps) : body (a ++ b) = body a ++ body b := by
  induction a with
  | nil => rfl
  | cons k a ih => simp [body,ih,List.append_assoc]

theorem body_zero (a : Gaps) : body (a ++ [0]) = core a := by
  induction a with
  | nil => rfl
  | cons k a ih => rw [List.cons_append,body,ih,core]

theorem body_last (a : Gaps) (r : ℕ) :
    body (a ++ [r]) = core a ++ List.replicate r P := by
  induction a with
  | nil => simp [body,core]
  | cons k a ih => rw [List.cons_append,body,ih,core,List.cons_append,List.append_assoc]

theorem positives_add (a b : Gaps) : positives (a ++ b) = positives a + positives b := by
  induction a with
  | nil => simp [positives]
  | cons k a ih => simp [positives,ih,add_assoc]

theorem longs_add (a b : Gaps) : longs (a ++ b) = longs a + longs b := by
  induction a with
  | nil => simp [longs]
  | cons k a ih => simp [longs,ih,add_assoc]

theorem starts_bound (p : Bool) (a : Gaps) :
    starts p a ≤ groups a ∧ groups a ≤ starts p a + 1 := by
  cases a with
  | nil => simp [groups,starts]
  | cons k a =>
    cases p <;> cases k <;> simp [groups,starts]
    omega

theorem starts_add (p : Bool) (a b : Gaps) :
    starts p (a ++ b) ≤ starts p a + groups b ∧
    starts p a + groups b ≤ starts p (a ++ b) + 1 := by
  induction a generalizing p with
  | nil => simpa [starts] using starts_bound p b
  | cons k a ih =>
    simp only [List.cons_append,starts]
    have := ih (k != 0)
    omega

theorem groups_zero (a : Gaps) : groups (a ++ [0]) = groups a := by
  unfold groups
  suffices ∀ p, starts p (a ++ [0]) = starts p a from this _
  induction a with
  | nil => simp [starts]
  | cons k a ih => simp [starts,ih]

/-- The signed upper price, including one contact per block for the ends. -/
def price (a : Gaps) : ℤ :=
  29380 * (a.length : ℤ) + 5876 - 2926 * (positives a : ℤ) -
    4338 * (groups a : ℤ) - 4464 * (longs a : ℤ)

theorem price_add (a b : Gaps) : price (a ++ b) + 1538 ≤ price a + price b := by
  have e : groups a + groups b ≤ groups (a ++ b) + 1 := (starts_add false a b).2
  unfold price
  rw [positives_add,longs_add,List.length_append]
  omega

theorem price_zero (a : Gaps) :
    price (a ++ [0]) = 29380 * ((a.length:ℤ)+1) + 5876 - 2926 * (positives a : ℤ) -
      4338 * (groups a : ℤ) - 4464 * (longs a : ℤ) := by
  simp [price,positives_add,longs_add,groups_zero,positives,longs]

/-- Number of straight runs allowed per H is k+1. -/
def budget (k : ℕ) (a : Gaps) := (k+1) * a.length

theorem budget_add (k : ℕ) (a b : Gaps) : budget k (a ++ b) = budget k a + budget k b := by
  simp [budget, Nat.mul_add]

def feasible (k : ℕ) (a : Gaps) (t : ℕ) :=
  ∃ p, Fits (body a) (budget k a) p ∧ hits (body a) p = t

theorem fits_line (k : ℕ) (a : Gaps) :
    Fits (body a) (budget k a) (List.replicate (body a).length up) := by
  refine ⟨List.length_replicate, vertical _, ?_⟩
  cases a with
  | nil => exact ⟨[],Nat.zero_le _,rfl⟩
  | cons n a =>
    apply (short_vertical _).mono
    unfold budget
    rw [List.length_cons]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem hit_bound {k : ℕ} {w : Word} {p : Path} (ok : Fits w k p) :
    hits w p ≤ 6 * (hs w).card := (ok.route.toRoute.walk ok.span).score_le

noncomputable def value (k : ℕ) (a : Gaps) : ℕ := by
  classical
  exact Nat.findGreatest (feasible k a) (6 * (hs (body a)).card)

theorem attained (k : ℕ) (a : Gaps) : feasible k a (value k a) := by
  classical
  unfold value
  exact Nat.findGreatest_spec (hit_bound (fits_line k a)) ⟨_,fits_line k a,rfl⟩

theorem le_value {k : ℕ} {a : Gaps} {p : Path} (ok : Fits (body a) (budget k a) p) :
    hits (body a) p ≤ value k a := by
  classical
  unfold value
  exact Nat.le_findGreatest (hit_bound ok) ⟨_,ok,rfl⟩

theorem value_add (k : ℕ) (a b : Gaps) : value k a + value k b ≤ value k (a ++ b) := by
  obtain ⟨p,hp,ep⟩ := attained k a
  obtain ⟨q,hq,eq⟩ := attained k b
  have fits : Fits (body (a ++ b)) (budget k (a ++ b)) (p ++ q) := by
    rw [body_add,budget_add]
    exact hp.append hq
  rw [← ep, ← eq]
  apply le_trans _ (le_value fits)
  rw [body_add]
  exact hp.score_add hq

/-- Integer numerator of 4 times the margin against the signed upper price. -/
noncomputable def gain (k : ℕ) (a : Gaps) : ℤ := 23504 * (value k a : ℤ) - 3 * price a

theorem gain_add (k : ℕ) (a b : Gaps) :
    gain k a + gain k b + 4614 ≤ gain k (a ++ b) := by
  have := value_add k a b
  have := price_add a b
  unfold gain
  omega

theorem gain_floor (k : ℕ) (a : Gaps) :
    -88140 * (a.length:ℤ) - 17628 ≤ gain k a := by
  unfold gain price
  omega

end HP3D
