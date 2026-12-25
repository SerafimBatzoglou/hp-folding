module

public import CubicHP.Anchors

/-! Transfer the uniform geometric construction to arbitrary cubic folds
at their actual sequence indices. Endpoints are anchors even when polar. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

variable {n : ℕ} {v : Track} {w : Word}

def path (v : Track) (n : ℕ) := up :: steps v n

@[simp] theorem path_length : (path v n).length = n+1 := by simp [path]

theorem location (v : Track) (n i : ℕ) (h : i ≤ n) :
    point (path v n) i = (up - site (v 0)) + site (v i) := by
  induction i with
  | zero => simp [point,path]
  | succ i ih =>
    have t := point_step (path v n) (i := i) (by simp; omega)
    rw [ih (by omega)] at t
    have e : (path v n)[i+1]'(by simp; omega) = site (v (i+1)) - site (v i) := by
      exact steps_get v n i (by simp; omega)
    rw [e] at t
    rw [sub_eq_iff_eq_add.mp t]
    abel

theorem Original.route (h : Original v n) : Route (path v n) := by
  constructor
  · intro d hd
    rcases List.mem_cons.mp hd with rfl|mem
    · decide
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [steps_get]
    exact h.step i (by simpa using hi)
  intro i hi j hj e
  rw [path_length] at hi hj
  rw [location v n i (by omega),location v n j (by omega)] at e
  exact h.simple i (by omega) j (by omega) (site_injective (add_left_cancel e))

def original (f : Fold w) : Track :=
  fun i => if h : i < w.length then cell (f.pos ⟨i,h⟩) else 0

theorem original_site (f : Fold w) (i : Idx w) : site (original f i.val) = f.pos i := by
  rw [original,dite_eq_left i.isLt,site_cell]

theorem original_valid (f : Fold w) (h : w.length = n+1) : Original (original f) n := by
  constructor
  · intro i hi j hj e
    have a := congrArg site e
    rw [original_site f ⟨i,by omega⟩,original_site f ⟨j,by omega⟩] at a
    exact congrArg Fin.val (f.unique a)
  intro i hi
  rw [Step, original_site f ⟨i,by omega⟩,original_site f ⟨i+1,by omega⟩]
  exact f.step _ _ rfl

def anchors (s : Finset (Idx w)) :=
  insert 0 (insert (w.length-1) (s.image Fin.val))

theorem anchor {i : Idx w} {s : Finset (Idx w)} (h : i ∈ s) : i.val ∈ anchors s :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.val h))

theorem anchor_count (s : Finset (Idx w)) : (anchors s).card ≤ s.card + 2 := by
  unfold anchors
  refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le _)

theorem transfer (f : Fold w) (s : Finset (Idx w)) (sub : s ⊆ hs w)
    (len : w.length = n+1)
    (h : ∀ i ∈ anchors s, ∀ j ∈ anchors s, Step (original f i) (original f j) →
      Step (v i) (v j)) : marked f s ≤ hits w (path v n) := by
  unfold marked hits
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  apply Finset.sum_le_sum
  intro i hi
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨sub a,b,?_⟩
  rw [location _ _ _ (by omega),location _ _ _ (by omega)]
  simp only [Adj,add_sub_add_left_eq_sub]
  apply h _ (anchor hi) _ (anchor a)
  rw [Step,original_site,original_site]
  exact c

theorem compact (f : Fold w) (s : Finset (Idx w)) (sel : s ⊆ hs w)
    (len : w.length = n+1) {H : ℕ} (h : s.card ≤ H) :
    ∃ p, Candidate w (1 + reserve (H+2) (H+2)) p ∧ marked f s ≤ hits w p := by
  have sub : ∀ i ∈ anchors s, i ≤ n := by
    intro i hi
    simp only [anchors,Finset.mem_insert,Finset.mem_image] at hi
    rcases hi with rfl|rfl|⟨j,_,rfl⟩ <;> omega
  have last : n ∈ anchors s := by simp [anchors,len]
  have sz : (anchors s).card ≤ H+2 := (anchor_count s).trans (by omega)
  obtain ⟨u,t,b,p⟩ := uniform (original f) (original_valid f len)
    (A := anchors s) (by simp [anchors]) last sz sub
  exact ⟨path u n,⟨by rw [path_length,len],t.route,(short_vertical 1).append b⟩,
    transfer f s sel len p⟩

end CubicHP.Ratio.Grid

namespace CubicHP.Ratio

/-- A bound depending only on the number of marks. No computation of this
constant on inputs to the folding machine is required. -/
def budget (h : ℕ) := 1 + Grid.reserve (h+2) (h+2)

theorem budget_pos (h : ℕ) : 0 < budget h := Nat.add_pos_left Nat.one_pos _

theorem bounded_turns {H : ℕ} (w : Word) (s : Finset (Idx w))
    (sel : s ⊆ hs w) (h : s.card ≤ H) (f : Fold w) :
    ∃ p, Candidate w (budget H) p ∧ marked f s ≤ hits w p := by
  cases e : w.length with
  | zero =>
    have ok : Candidate w (budget H) [] :=
      ⟨e.symm,⟨by simp,by simp⟩,⟨[],Nat.zero_le _,rfl⟩⟩
    refine ⟨[],ok,?_⟩
    have z : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i => by have := i.isLt; omega
    simp [z,marked]
  | succ n => exact Grid.compact f s sel e h

theorem routing : Routing :=
  ⟨_,budget_pos _,fun w s sel h f => bounded_turns w s sel h f⟩

theorem exact_fallback : ∃ f, Timed f ∧ ExactSmall f := by
  obtain ⟨f,p,h⟩ := small_program routing
  exact ⟨f,p.timed,h⟩

/-- For each fixed bound K, one polynomial-time solver is exact on
all words with at most K hydrophobic residues of the minority parity.
The bound is fixed before choosing the machine and its polynomial. -/
theorem exact_fixed (K : ℕ) :
    ∃ f : Solver, Timed f ∧ ∀ w, minority w ≤ K → (f w).score = optimum w := by
  obtain ⟨b,hb,route⟩ : ∃ b, 0 < b ∧ ∀ (w : Word) (s : Finset (Idx w)),
      s ⊆ hs w → s.card ≤ 5*K+2 → ∀ f : Fold w,
        ∃ p, Candidate w b p ∧ marked f s ≤ hits w p :=
    ⟨_,budget_pos _,fun w s sel h f => bounded_turns w s sel h f⟩
  refine ⟨pick hb,pick_timed hb,?_⟩
  intro w h
  refine le_antisymm (pick hb w).le_optimum ?_
  let best := (best_exists w).choose
  obtain ⟨s,sel,sz,eq⟩ := small_support best
  obtain ⟨p,ok,le⟩ := route w s sel (sz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)) best
  exact eq.symm.le.trans (le.trans ((Search.maximizes hb w).2 p ok))

theorem large_suffices : LargePrograms → Target := combined routing

end CubicHP.Ratio
