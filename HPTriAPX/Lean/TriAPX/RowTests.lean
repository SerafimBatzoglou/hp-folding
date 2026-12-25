module
public import TriAPX.Journey

/-! Build all shortcut edges of a row from a list of good local
tests in word order. Their terminals survive every shortening. -/
@[expose] public section
namespace TriAPX
open Finset

structure RowTests {w : Word} {f : Fold w} {P : ContactPair f}
    (C : Chord P) (e m : ℤ) where
  n : ℕ
  item : Fin n → LocalUnit w
  sized : ∀ i, (item i).Sized e m
  cap : Isolated w
  good : ∀ i, (item i).good f
  inside : ∀ i, C.lo ≤ (item i).lo ∧ (item i).hi ≤ C.hi
  order : ∀ i j, i < j → (item i).hi < (item j).lo

namespace RowTests
variable {w : Word} {f : Fold w} {P : ContactPair f} {C : Chord P}
  {e m : ℤ} {s : ℕ} (B : RowTests C e m)

def unit (i : Fin B.n) := (B.item i).unit B.cap f (B.good i)

theorem decoded (i : Fin B.n) :
    (B.item i).decode B.cap f = some (B.unit i) := by
  rw [LocalUnit.decode,dite_eq_left (B.good i)]
  rfl

theorem captured (tail : Tailed w s) (i : Fin B.n) : (B.item i).Captured (B.unit i) :=
  (B.item i).decoded B.cap tail (B.decoded i)

def edge (i : Fin B.n) := (B.unit i).a

theorem limits (i : Fin B.n) : (B.item i).lo ≤ (B.edge i).1 ∧
    (B.edge i).1 < (B.edge i).2 ∧ (B.edge i).2 ≤ (B.item i).hi := by
  have a : B.edge i ∈ (B.item i).A.pool f := ((B.item i).link (B.good i) 0).1
  obtain ⟨_,ct,x,y⟩ := (B.item i).A.in_blocks a
  obtain ⟨l,r,_⟩ := (B.sized i).terminals _ x _ y
  have lt := ((f.mem_contacts (i := (B.edge i).1) (j := (B.edge i).2)).mp ct).2.2.2
  exact ⟨l,Fin.lt_def.mpr (by omega),r⟩

theorem before {i j : Fin B.n} (t : i < j) : (B.edge i).2 < (B.edge j).1 :=
  lt_of_le_of_lt (B.limits i).2.2 (lt_of_lt_of_le (B.order _ _ t) (B.limits j).1)

def skips : Skips f C.lo C.hi where
  edges := univ.image B.edge
  contact _ h := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (B.unit i).ha
  within _ h := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨(B.inside i).1.trans (B.limits i).1,(B.limits i).2.2.trans (B.inside i).2⟩
  separate _ h _ k ne := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp k
    rcases lt_trichotomy i j with t|rfl|t
    · exact .inl (B.before t).le
    · exact (ne rfl).elim
    exact .inr (B.before t).le

theorem terminals (i : Fin B.n) :
    (B.item i).lo ∈ B.skips.keep ∧ (B.item i).hi ∈ B.skips.keep := by
  obtain ⟨l,r⟩ := B.inside i
  obtain ⟨x,y,z⟩ := B.limits i
  have e := x.trans (y.le.trans z)
  refine ⟨B.skips.survives ⟨l,e.trans r⟩ ?_,B.skips.survives ⟨l.trans e,r⟩ ?_⟩
  all_goals
    intro a h
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show a ∈ univ.image B.edge from h)
    rcases lt_trichotomy i j with t|t|t
    · have p := (B.order i j t).le.trans (B.limits j).1
      exact .inl (by first | exact p | exact e.trans p)
    · subst j
      first | exact .inl x | exact .inr z
    have p := (B.limits j).2.2.trans (B.order j i t).le
    exact .inr (by first | exact p | exact p.trans e)

theorem only (i : Fin B.n) :
    B.skips.betweenEdges (B.item i).lo (B.item i).hi = {B.edge i} := by
  ext a
  rw [Skips.betweenEdges,mem_filter,mem_singleton]
  constructor
  · rintro ⟨h,l,r⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show a ∈ univ.image B.edge from h)
    obtain ⟨u,v,q⟩ := B.limits j
    rcases lt_trichotomy i j with t|rfl|t
    · exact ((B.order i j t).not_ge (u.trans (v.le.trans r))).elim
    · rfl
    exact ((B.order j i t).not_ge (l.trans (v.le.trans q))).elim
  rintro rfl
  exact ⟨mem_image_of_mem B.edge (mem_univ i),(B.limits i).1,(B.limits i).2.2⟩

theorem time (i : Fin B.n) :
    B.skips.elapsed (B.item i).lo (B.item i).hi = (B.item i).bypass (B.unit i) := by
  obtain ⟨l,t,r⟩ := B.limits i
  have a := B.skips.length (B.terminals i).1 (B.terminals i).2 (l.trans (t.le.trans r))
  rw [Skips.saving,B.only,sum_singleton] at a
  unfold edge at a l r t
  rw [Fin.le_def] at l r
  rw [Fin.lt_def] at t
  unfold LocalUnit.bypass
  omega

theorem short (tail : Tailed w s) (i : Fin B.n) :
    B.skips.elapsed (B.item i).lo (B.item i).hi ≤ e := by
  rw [B.time]
  exact ((B.captured tail i).short (B.sized i)).1

end RowTests
end TriAPX
