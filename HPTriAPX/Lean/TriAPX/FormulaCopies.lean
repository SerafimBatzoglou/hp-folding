module
public import TriAPX.CopyIndex
public import TriAPX.ColumnKey

/-! A literal formula with fresh variable indices in every copy.
The sorted order and the occurrence bound survive renaming. -/
@[expose] public section
namespace TriAPX
open Finset

structure FormulaCopies (t : ℕ) where
  v : Fin t → ℕ
  m : Fin t → ℕ
  k : Fin t → ℕ
  F : ∀ i, Formula (v i) (m i)

namespace FormulaCopies
variable {t : ℕ} (B : FormulaCopies t)

abbrev vars : CopyIndex t := ⟨B.k,B.v⟩
abbrev rows : CopyIndex t := ⟨B.k,B.m⟩

def move (i : Fin t) (c : Fin (B.k i)) (a : Literal (B.v i)) : Literal B.vars.size :=
  ⟨B.vars.loc i c a.index,a.positive⟩

def place (i : Fin t) (c : Fin (B.k i)) (a : Clause (B.v i)) : Clause B.vars.size :=
  ⟨B.move i c a.first,B.move i c a.second,B.move i c a.third⟩

def all : Formula B.vars.size B.rows.size := fun r =>
  let x := B.rows.number.symm r
  B.place x.1 x.2.1 (B.F x.1 x.2.2)

theorem atRow (i : Fin t) (c : Fin (B.k i)) (a : Fin (B.m i)) :
    B.all (B.rows.loc i c a) = B.place i c (B.F i a) := by
  unfold all CopyIndex.loc
  rw [B.rows.number.symm_apply_apply]

theorem sorted (s : ∀ i, (B.F i).Sorted) : B.all.Sorted := by
  intro r
  obtain ⟨i,c,a,rfl⟩ := B.rows.cover r
  rw [B.atRow]
  exact ⟨B.vars.ordered i c (s i a).1,B.vars.ordered i c (s i a).2⟩

theorem source {i : Fin t} {c : Fin (B.k i)} {a : Fin (B.m i)} {x : Fin B.vars.size}
    (h : x ∈ (B.all (B.rows.loc i c a)).vars) :
    ∃ b ∈ (B.F i a).vars, B.vars.loc i c b = x := by
  rw [B.atRow] at h
  have e : (B.place i c (B.F i a)).vars = (B.F i a).vars.image (B.vars.loc i c) := by
    simp only [Clause.vars,place,move,image_insert,image_singleton]
  exact mem_image.mp (e ▸ h)

theorem disjoint {a b : Fin B.rows.size} {x : Fin B.vars.size}
    (u : x ∈ (B.all a).vars) (v : x ∈ (B.all b).vars) : B.rows.level a = B.rows.level b := by
  obtain ⟨i,c,r,rfl⟩ := B.rows.cover a
  obtain ⟨j,d,s,rfl⟩ := B.rows.cover b
  obtain ⟨z,_,rfl⟩ := B.source u
  obtain ⟨y,_,e⟩ := B.source v
  rw [B.rows.same,B.rows.same]
  exact (B.vars.same i c z).symm.trans ((congrArg B.vars.level e.symm).trans (B.vars.same j d y))

theorem occurrences (i : Fin t) (c : Fin (B.k i)) (x : Fin (B.v i)) :
    B.all.occurrences (B.vars.loc i c x) ⊆
      ((B.F i).occurrences x).image (B.rows.loc i c) := by
  intro r h
  obtain ⟨j,d,a,rfl⟩ := B.rows.cover r
  obtain ⟨y,m,e⟩ := B.source (mem_filter.mp h).2
  have eq := B.vars.number.injective e
  obtain rfl : j = i := (Sigma.mk.inj eq).1
  have g : (d,y) = (c,x) := eq_of_heq (Sigma.mk.inj eq).2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩

theorem bounded {d : ℕ} (pos : 1 ≤ d) (h : ∀ i, (B.F i).Bounded d) : B.all.Bounded d := by
  refine ⟨pos,?_⟩
  intro z
  obtain ⟨i,c,x,rfl⟩ := B.vars.cover z
  exact (card_le_card (B.occurrences i c x)).trans (card_image_le.trans ((h i).2 x))

end FormulaCopies
end TriAPX
