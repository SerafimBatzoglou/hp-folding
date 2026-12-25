module

public import SquareFold.GapRuns

/-! Retain a set of whole units, and regroup from the same end.
The starting sites and masses of all retained units are unchanged. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

def keep (s R : Finset ℤ) := s.filter fun z => rep s z ∈ R

variable {s R : Finset ℤ} {z : ℤ}

theorem keep_step (m : z ∈ keep s R) (h : z ∈ pairs s) : z+2 ∈ keep s R := by
  have e : rep s z = z := (rep_eq (pair_head h)).mpr (Or.inl rfl)
  have t : rep s (z+2) = z := (rep_eq (pair_head h)).mpr (Or.inr ⟨h,rfl⟩)
  exact Finset.mem_filter.mpr ⟨finish h,by rw [t,← e]; exact (Finset.mem_filter.mp m).2⟩

theorem keep_pairs (s R : Finset ℤ) (z : ℤ) (m : z ∈ keep s R) :
    z ∈ pairs (keep s R) ↔ z ∈ pairs s := by
  let bad := (keep s R).filter fun x => ¬(x ∈ pairs (keep s R) ↔ x ∈ pairs s)
  by_contra n
  have ex : bad.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨m,n⟩⟩
  let x := bad.max' ex
  obtain ⟨a,b⟩ := Finset.mem_filter.mp (show x ∈ bad from Finset.max'_mem _ _)
  have good (h : x+2 ∈ keep s R) : x+2 ∈ pairs (keep s R) ↔ x+2 ∈ pairs s := by
    by_contra no
    have u : x+2 ≤ x := Finset.le_max' bad _ (Finset.mem_filter.mpr ⟨h,no⟩)
    omega
  apply b
  constructor
  · intro t
    exact (criterion _ _).mpr ⟨(Finset.mem_filter.mp a).1,
      (Finset.mem_filter.mp (finish t)).1,fun e => apart t ((good (finish t)).mpr e)⟩
  intro t
  exact (criterion _ _).mpr ⟨a,keep_step a t,fun e => apart t ((good (keep_step a t)).mp e)⟩

theorem keep_heads (sub : R ⊆ heads s) : heads (keep s R) = R := by
  ext x
  rw [heads,Finset.mem_filter]
  constructor
  · rintro ⟨m,no⟩
    obtain ⟨a,b⟩ := Finset.mem_filter.mp m
    unfold rep at b
    split at b
    · rename_i p
      have e : rep s (x-2) = x-2 := (rep_eq (pair_head p)).mpr (Or.inl rfl)
      have k : x-2 ∈ keep s R := Finset.mem_filter.mpr ⟨start p,by rwa [e]⟩
      exact (no ((keep_pairs _ _ _ k).mpr p)).elim
    exact b
  intro m
  have a := sub m
  have e : rep s x = x := (rep_eq a).mpr (Or.inl rfl)
  exact ⟨Finset.mem_filter.mpr ⟨head_mem a,by rwa [e]⟩,fun p =>
    (Finset.mem_filter.mp a).2 ((keep_pairs _ _ _ (start p)).mp p)⟩

theorem choose_units (s : Finset ℤ) (n : ℕ) (le : n ≤ count s) :
    ∃ t ⊆ s, heads t ⊆ heads s ∧ count t = n ∧ t.card = n + min n (pairs s).card := by
  have l : (pairs s) ⊆ heads s := fun _ h => pair_head h
  obtain ⟨P,p,e⟩ := Finset.exists_subset_card_eq (min_le_right n (pairs s).card)
  obtain ⟨U,pu,h,k⟩ := Finset.exists_subsuperset_card_eq (p.trans l)
    (e.trans_le (min_le_left _ _)) (le.trans_eq (card_heads s).symm)
  have countU : count (keep s U) = n := by rw [← card_heads,keep_heads h,k]
  refine ⟨keep s U,Finset.filter_subset _ _,(keep_heads h).trans_subset h,countU,?_⟩
  have low : P ⊆ pairs (keep s U) := by
    intro x i
    have y : x ∈ heads (keep s U) := by rw [keep_heads h]; exact pu i
    exact (keep_pairs _ _ _ (head_mem y)).mpr (p i)
  have hi : pairs (keep s U) ⊆ pairs s :=
    fun _ i => (keep_pairs _ _ _ (start i)).mp i
  have := Finset.card_le_card low
  have := Finset.card_le_card hi
  have := pair_count (keep s U)
  have := cover (keep s U)
  omega

theorem doubles_sub (t : Finset ℤ) (h : t ⊆ s) : (pairs t).card ≤ (pairs s).card := by
  apply Finset.card_le_card_of_injOn (fun x => if x ∈ pairs s then x else x+2)
  · intro x i
    change (if x ∈ pairs s then x else x+2) ∈ pairs s
    split
    · assumption
    rename_i no
    exact by_contra fun e => no ((criterion _ _).mpr ⟨h (start i),h (finish i),e⟩)
  intro x hx y hy e
  have := separate hx hy
  dsimp only at e
  split_ifs at e <;> omega

variable {w : Word} {A B : Finset (Idx w)}

theorem doubles_mono (h : A ⊆ B) : A.card + units B ≤ B.card + units A := by
  have p := doubles_sub _ (show X false A ⊆ X false B from Finset.image_mono _ h)
  have a := pair_count (X false A)
  have b := pair_count (X false B)
  rw [X_count,X_card] at a b
  omega

theorem chooseA (rev : Bool) (n : ℕ) (l : n ≤ units A) :
    ∃ T ⊆ A, armA rev T ⊆ armA rev A ∧ units T = n ∧
      T.card = n + min n (A.card - units A) := by
  obtain ⟨t,h,sub,e,k⟩ := choose_units (X rev A) n (by rwa [X_count])
  let T := A.filter fun i => coord rev i ∈ t
  have eq : X rev T = t := by
    unfold X T
    rw [← Finset.filter_image (p := fun z => z ∈ t)]
    ext z
    rw [Finset.mem_filter]
    exact ⟨And.right,fun k => ⟨h k,k⟩⟩
  have := pair_count (X rev A)
  rw [X_count,X_card] at this
  refine ⟨T,Finset.filter_subset _ _,?_,?_,?_⟩
  · rwa [armA,eq]
  · rwa [← X_count rev,eq]
  rw [← X_card rev T,eq]
  omega

theorem chooseB (rev : Bool) (n : ℕ) (l : n ≤ units B) :
    ∃ T ⊆ B, armB rev T ⊆ armB rev B ∧ units T = n ∧
      T.card = n + min n (B.card - units B) := by
  obtain ⟨t,h,sub,e,k⟩ := choose_units (Y rev B) n (by rwa [Y_count])
  let T := B.filter fun i => -1-coord rev i ∈ t
  have eq : Y rev T = t := by
    ext x
    rw [Y,reflected,X,Finset.mem_image]
    constructor
    · rintro ⟨i,m,a⟩
      have := (Finset.mem_filter.mp m).2
      rwa [a,show -1-(-1-x)=x by omega] at this
    intro m
    obtain ⟨i,j,a⟩ := Finset.mem_image.mp (reflected.mp (h m))
    exact ⟨i,Finset.mem_filter.mpr ⟨j,by rwa [a,show -1-(-1-x)=x by omega]⟩,a⟩
  have := pair_count (Y rev B)
  rw [Y_count,Y_card] at this
  refine ⟨T,Finset.filter_subset _ _,?_,?_,?_⟩
  · rw [armB,eq]
    exact Finset.image_mono _ sub
  · rwa [← Y_count rev,eq]
  rw [← Y_card rev T,eq]
  omega

end SquareFold.Units
