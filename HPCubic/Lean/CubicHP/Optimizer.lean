module

public import CubicHP.Schedules

/-! Bellman recursion on remaining sites. Each alternative uses the
optimal suffix in the phase determined by the number just emitted.
The finite row compiler need not expand this recursion in the kernel. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

def trial (r : Row) (i s n : ℕ) (next : ℕ → ℕ → ℕ → Plan) (x : Action) :=
  if x.Legal r i s ∧ x.width ≤ n then
    x :: next (i+x.width) ((s+x.kept)%4) (n-x.width)
  else straight n

def search (r : Row) : ℕ → ℕ → ℕ → ℕ → Plan
  | 0, _, _, n => straight n
  | depth+1, i, s, n =>
    champion r i (straight n) ((Action.menu n).map (trial r i s n (search r depth)))

def optimize (r : Row) (i s n : ℕ) := search r n i s n

variable {r : Row} {i s n m : ℕ} {xs : Plan}

theorem search_ok (r : Row) (d i s n : ℕ) : Allowed r i s n (search r d i s n) := by
  induction d generalizing i s n with
  | zero => exact straight_ok _ _ _ _
  | succ d ih =>
    rw [search]
    have a := (champion_spec r i (straight n)
      ((Action.menu n).map (trial r i s n (search r d)))).1
    generalize champion _ _ _ _ = out at a ⊢
    rcases List.mem_cons.mp a with e|e
    · rw [e]
      exact straight_ok _ _ _ _
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
    unfold trial
    split
    · rename_i h
      exact ⟨h.1,h.2,ih _ _ _⟩
    exact straight_ok _ _ _ _

theorem search_best (a : Allowed r i s n xs) {d : ℕ} (b : n ≤ d) :
    Beats r i (search r d i s n) xs := by
  induction d generalizing n i s xs with
  | zero =>
    have e := a.bounds
    have z : n = 0 := by omega
    rw [z,search]
    cases xs with
    | nil => simp [straight,Beats]
    | cons x xs =>
      have := x.size
      rw [emitted] at e
      omega
  | succ d ih =>
    rw [search]
    have best := (champion_spec r i (straight n)
      ((Action.menu n).map (trial r i s n (search r d)))).2
    cases xs with
    | nil =>
      have z : n = 0 := a
      apply best
      simp [z,straight]
    | cons x xs =>
      obtain ⟨h,l,t⟩ := a
      have test := best (trial r i s n (search r d) x)
        (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨x,Action.in_menu h l,rfl⟩)))
      rw [trial,ite_eq_left ⟨h,l⟩] at test
      have := x.size
      exact test.trans (Beats.cons x (ih t (by omega)))

theorem optimized (r : Row) (i s n : ℕ) : Allowed r i s n (optimize r i s n) :=
  search_ok _ _ _ _ _

theorem dominates (a : Allowed r i s n xs) : Beats r i (optimize r i s n) xs :=
  search_best a le_rfl

def best (r : Row) (i s n : ℕ) := value r i (optimize r i s n)

/-- An optimum on a prefix can be continued with any suffix fitting
its outgoing phase. No reserve is charged twice. -/
theorem continuation (ph : s < 4)
    (a : Allowed r (i+n) ((s+emitted (optimize r i s n))%4) m xs) :
    best r i s n + value r (i+n) xs ≤ best r i s (n+m) := by
  obtain ⟨g,e⟩ := (optimized r i s n).append a ph
  rw [best,← e]
  exact (dominates g).weaken

theorem monotone (r : Row) (i : ℕ) (ph : s < 4) (l : n ≤ m) :
    best r i s n ≤ best r i s m := by
  have := continuation (r := r) (i := i) (n := n) ph (straight_ok _ _ _ (m-n))
  rw [Nat.add_sub_of_le l] at this
  omega

/-- A last action preceded solely by ordinary sites. Only the
action's own payment is needed for this lower bound. -/
theorem terminal {x : Action} {k : ℕ} (ph : s < 4)
    (h : x.Legal r k ((s+k)%4)) (w : k+x.width = n) :
    x.gain r k ≤ best r 0 s n := by
  have b : Allowed r (0+k) ((s+emitted (straight k))%4) x.width [x] := by
    rw [Nat.zero_add,straight_size]
    exact ⟨h,le_rfl,show x.width-x.width = 0 by omega⟩
  obtain ⟨a,t⟩ := (straight_ok r 0 s k).append b ph
  have d := (dominates a).weaken
  rw [t,Nat.zero_add,value,value,w] at d
  unfold best
  omega

end CubicHP.Ratio.LocalPlan
