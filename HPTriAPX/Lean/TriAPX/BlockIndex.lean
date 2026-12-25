module
public import TriAPX.Spelling

/-! Exact inversion of the alternating-block spelling at every H index. -/
@[expose] public section
namespace TriAPX.Spelling
open Finset
variable {α : Type} [Fintype α] (B : Spelling α)

def point (a : α) (k : ℕ) (le : k ≤ 2*B.label a) : Idx B.word :=
  ⟨B.base a+2*k,by
    have t := B.place a k le
    rw [B.length,width]
    omega⟩

def first (a : α) := B.point a 0 (Nat.zero_le _)

theorem first_val (a : α) : (B.first a).val = B.base a := by simp [first,point]

theorem first_inj : Function.Injective B.first := by
  intro a b e
  have h := congrArg Fin.val e
  rw [B.first_val,B.first_val] at h
  by_contra ne
  have := B.apart a b ne
  unfold base at h
  omega

theorem marked (a : α) (k : ℕ) (le : k ≤ 2*B.label a) : B.point a k le ∈ hs B.word :=
  (B.hit _).mpr ⟨a,k,le,rfl⟩

theorem start (a : α) : B.first a ∈ starts B.word := by
  refine mem_filter.mpr ⟨B.marked a 0 _,?_⟩
  intro j hj
  obtain ⟨b,k,u,v⟩ := (B.hit j).mp hj
  rw [B.first_val,v]
  by_cases h : a = b
  · subst b
    omega
  have := B.separate a b h (k := 0) (by omega) u
  omega

theorem point_root (a : α) (k : ℕ) (le : k ≤ 2*B.label a) :
    root B.word (B.point a k le) = B.first a := by
  induction k with
  | zero => exact root_start (B.start a)
  | succ k ih =>
    have t : k ≤ 2*B.label a := by omega
    have eq : (B.point a k t).val+2 = (B.point a (k+1) le).val := by
      simp only [point]
      omega
    exact (root_step (B.marked a k t) eq).trans (ih t)

theorem points {i : Idx B.word} (h : i ∈ hs B.word) :
    ∃ a k, ∃ le : k ≤ 2*B.label a, i = B.point a k le := by
  obtain ⟨a,k,le,eq⟩ := (B.hit i).mp h
  exact ⟨a,k,le,Fin.ext eq⟩

theorem starts_iff {i : Idx B.word} : i ∈ starts B.word ↔ ∃ a, i = B.first a := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨a,k,le,rfl⟩ := B.points (mem_filter.mp h).1
    exact ⟨a,(root_start h).symm.trans (B.point_root a k le)⟩
  rintro ⟨a,rfl⟩
  exact B.start a

theorem block_iff {i : Idx B.word} {a : α} :
    i ∈ block B.word (B.first a) ↔ ∃ k, ∃ le : k ≤ 2*B.label a, i = B.point a k le := by
  rw [block,mem_filter]
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨b,k,le,rfl⟩ := B.points h
    obtain rfl := B.first_inj ((B.point_root b k le).symm.trans t)
    exact ⟨k,le,rfl⟩
  rintro ⟨k,le,rfl⟩
  exact ⟨B.marked a k le,B.point_root a k le⟩

theorem extent {i : Idx B.word} {a : α} (h : i ∈ block B.word (B.first a)) :
    B.base a ≤ i.val ∧ i.val ≤ B.base a+4*B.label a := by
  obtain ⟨k,le,rfl⟩ := B.block_iff.mp h
  simp only [point]
  omega

end TriAPX.Spelling
