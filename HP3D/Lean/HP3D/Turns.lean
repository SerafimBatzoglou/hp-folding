module

public import HP3D.Anchors
public import HP3D.SearchTime

/-! Transfer the uniform geometric construction to arbitrary FCC folds
at their actual sequence indices. Endpoints are anchors even when polar. -/
@[expose] public section
namespace HP3D.Grid
open FccHP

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
  rw [original,dite_eq_left i.isLt,site_cell (f.lattice _)]

theorem original_valid (f : Fold w) (h : w.length = n+1) : Original (original f) n := by
  constructor
  · intro i hi j hj e
    have a := congrArg site e
    rw [original_site f ⟨i,by omega⟩,original_site f ⟨j,by omega⟩] at a
    exact congrArg Fin.val (f.unique a)
  intro i hi
  rw [Step, original_site f ⟨i,by omega⟩,original_site f ⟨i+1,by omega⟩]
  exact f.step _ _ rfl

def anchors (w : Word) := insert 0 (insert (w.length-1) ((hs w).image Fin.val))

theorem anchor {i : Idx w} (h : i ∈ hs w) : i.val ∈ anchors w :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.val h))

theorem anchor_count (w : Word) : (anchors w).card ≤ (hs w).card + 2 := by
  unfold anchors
  refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le _)

theorem transfer (f : Fold w) (len : w.length = n+1)
    (h : ∀ i ∈ anchors w, ∀ j ∈ anchors w, Step (original f i) (original f j) →
      Step (v i) (v j)) : f.score ≤ hits w (path v n) := by
  apply Finset.sum_le_sum
  intro i hi
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨a,b,?_⟩
  rw [location _ _ _ (by omega),location _ _ _ (by omega)]
  simp only [Adj,add_sub_add_left_eq_sub]
  apply h _ (anchor hi) _ (anchor a)
  rw [Step,original_site,original_site]
  exact c

theorem compact (f : Fold w) (len : w.length = n+1) {H : ℕ} (h : (hs w).card < H) :
    ∃ p, Candidate w (1 + reserve (H+2) (H+2)) p ∧ f.score ≤ hits w p := by
  have sub : ∀ i ∈ anchors w, i ≤ n := by
    intro i hi
    simp only [anchors,Finset.mem_insert,Finset.mem_image] at hi
    rcases hi with rfl|rfl|⟨j,_,rfl⟩ <;> omega
  have last : n ∈ anchors w := by simp [anchors,len]
  have sz : (anchors w).card ≤ H+2 := (anchor_count _).trans (by omega)
  obtain ⟨u,t,b,p⟩ := uniform (original f) (original_valid f len)
    (A := anchors w) (by simp [anchors]) last sz sub
  exact ⟨path u n,⟨by rw [path_length,len],t.route,(short_vertical 1).append b⟩,transfer f len p⟩

end HP3D.Grid

namespace HP3D
open FccHP

theorem bounded_turns : BoundedTurns := by
  intro H
  refine ⟨1 + Grid.reserve (H+2) (H+2),fun w h => ?_⟩
  cases e : w.length with
  | zero =>
    have ok : Candidate w (1 + Grid.reserve (H+2) (H+2)) [] :=
      ⟨e.symm,Bridge.empty.toRoute,⟨[],Nat.zero_le _,rfl⟩⟩
    refine ⟨[],ok,?_⟩
    have p : hs w = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i => by have := i.isLt; omega
    exact (score_bound (best_exists w).choose).trans (by simp [p])
  | succ n => exact Grid.compact (best_exists w).choose e h

theorem two_estimates (upper : Halo) (lower : Homogeneous) : ThreeQuarters :=
  geometric_reduction upper lower bounded_turns

end HP3D
