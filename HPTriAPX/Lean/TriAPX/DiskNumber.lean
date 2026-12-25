module
public import TriAPX.LevelSound

/-! Local catalog order for one level. Read clauses in reverse,
with their 46 short checks preceding their main tests, then read
the gates in reverse order of their supply positions. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Part
open Formula
variable {v n : ℕ} {P : Dimensions} {F : Formula v n} (B : P.Part F)

def withinClause (i : Fin n) : Test ⊕ Advance → ℕ
  | .inl t => 46+(testNumber (B.row (i,none)).forward t).val
  | .inr (b,j) => 45-(23*b.val+j.val)

theorem range (i : Fin n) (t : Test ⊕ Advance) : B.withinClause i t < 95 := by
  rcases t with a|⟨b,j⟩ <;> simp only [withinClause] <;> omega

theorem distinct (i : Fin n) : Function.Injective (B.withinClause i) := by
  rintro (a|⟨b,j⟩) (a'|⟨b',j'⟩) h <;> simp only [withinClause] at h
  · exact congrArg Sum.inl ((testNumber (B.row (i,none)).forward).injective
      (Fin.ext (Nat.add_left_cancel h)))
  · omega
  · omega
  have x : b = b' := Fin.ext (by omega)
  have y : j = j' := Fin.ext (by omega)
  rw [x,y]

def ordinal : F.DiskId → ℕ
  | .inl col => 95*n+(Fintype.card F.ColumnId-1-(F.numbering col).val)
  | .inr (i,t) => 95*(n-1-i.val)+B.withinClause i t

theorem testsFirst (i : Fin n) (t : Test ⊕ Advance) : B.ordinal (.inr (i,t)) < 95*n := by
  have := B.range i t
  rw [ordinal]
  omega

theorem inRange (x : F.DiskId) : B.ordinal x < Fintype.card F.DiskId := by
  rw [F.disk_count]
  rcases x with c|⟨i,t⟩
  · have := (F.numbering c).isLt
    rw [ordinal]
    omega
  have := B.testsFirst i t
  omega

theorem unique : Function.Injective B.ordinal := by
  rintro (a|⟨i,t⟩) (b|⟨j,u⟩) h
  · have := (F.numbering a).isLt
    have := (F.numbering b).isLt
    simp only [ordinal] at h
    have e : F.numbering a = F.numbering b := Fin.ext (by omega)
    rw [F.numbering.injective e]
  · have := B.testsFirst j u
    rw [ordinal] at h
    omega
  · have := B.testsFirst i t
    rw [h,ordinal] at this
    omega
  have := B.range i t
  have := B.range j u
  simp only [ordinal] at h
  have e : i = j := Fin.ext (by omega)
  subst j
  rw [B.distinct i (Nat.add_left_cancel h)]

def listing (C : P.D.Catalog) (l : Fin P.D.levels) (size : C.count l = Fintype.card F.DiskId) :
    P.Listing F C where
  toPart := B
  level := l
  slot := (FiniteRank.number (fun x => ⟨B.ordinal x,(B.inRange x).trans_eq size.symm⟩)
    (fun _ _ h => B.unique (congrArg Fin.val h)) size.symm).symm

end TriAPX.Patch.Dimensions.Part
