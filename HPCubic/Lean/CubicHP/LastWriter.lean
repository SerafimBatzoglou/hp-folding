module

public import CubicHP.TemplateAssembly

/-! Access to the untrimmed schedules. Replay the last replacement of
a requested rank. A replacement overwrites the entire suffix, including
positions beyond the new end. -/
@[expose] public section
namespace CubicHP.Ratio
open Arm Suffix
noncomputable section

namespace Arm.Tag

def code : Tag → ℕ
  | .quiet b => if b then 1 else 0
  | .single c => 5*c+2
  | .double h b => 5*h+(if b then 4 else 3)

end Arm.Tag

namespace LocalPlan

def startAt (p : ℕ → Prop) (t : ℕ → ℕ) (n : ℕ) :=
  let u := incoming p t n
  u/2 - borrowed p n u

def updateRank (p : ℕ → Prop) (t : ℕ → ℕ) (r j old : ℕ) :=
  if startAt p t j ≤ r then j else old

def writer (p : ℕ → Prop) (t : ℕ → ℕ) (n r : ℕ) :=
  run p (updateRank p t r) 0 n

theorem writer_bound (p : ℕ → Prop) (t : ℕ → ℕ) (r n j : ℕ) :
    visit p (updateRank p t r) 0 n j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [visit]
    simp only [updateRank]
    split_ifs <;> omega

variable {p : ℕ → Prop} {t : ℕ → ℕ} {N n i r : ℕ}

theorem replace_at {A : Type} (xs ys : List A) (d : A) {b : ℕ}
    (h : i = xs.length - b) :
    ((xs.take (xs.length-b) ++ ys)[r]?).getD d =
      if i ≤ r then ys[r-i]?.getD d else xs[r]?.getD d := by
  have l : (xs.take (xs.length-b)).length = i := by rw [List.length_take]; omega
  split
  · rw [List.getElem?_append_right (by omega),l]
  · rw [List.getElem?_append_left (by omega),List.getElem?_take,ite_eq_left (by omega)]

def widthAt (ds : List ℕ) (r : ℕ) := ds[r]?.getD 0

def record (xs : Tags) (ds : List ℕ) (r : ℕ) :=
  ((Arm.read xs r).code,widthAt ds r)

def fetch (p : ℕ → Prop) (t : ℕ → ℕ) (j r : ℕ) :=
  if j = 0 then (0,0) else
    let u := incoming p t j
    record (fragment p t j u) (spans p t j u) (r-startAt p t j)

theorem writer_correct (a : Balanced p N) (l : n ≤ N) (t : ℕ → ℕ) (r : ℕ) :
    record (reconstruct p t n) (spanList p t n) r = fetch p t (writer p t n r) r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n = 0
    · subst n; rfl
    let i := prev p n
    let u := incoming p t n
    let b := borrowed p n u
    have piece := a.piece (by omega) l
    have lt : i < n := piece.lt
    have size : (reconstruct p t i).length = u/2 :=
      (scan_yield a (lt.le.trans l) t).1.size
    have width : (spanList p t i).length = u/2 :=
      (scan_frame a (lt.le.trans l) t).size.1.trans size
    have eq : reconstruct p t n = (reconstruct p t i).take ((reconstruct p t i).length-b)
        ++ fragment p t n u := piece.run_eq _ _
    have eq' : spanList p t n = (spanList p t i).take ((spanList p t i).length-b) ++
        spans p t n u := piece.run_eq _ _
    have w : writer p t n r = updateRank p t r n (writer p t i r) := piece.run_eq _ _
    have e : startAt p t n = (reconstruct p t i).length-b := by rw [size]; rfl
    have f : startAt p t n = (spanList p t i).length-b := by rw [width]; rfl
    rw [eq,eq',w,updateRank]
    unfold record Arm.read widthAt
    rw [replace_at _ _ _ e,replace_at _ _ _ f]
    split
    · rw [fetch,ite_eq_right z]; rfl
    · exact ih _ lt (lt.le.trans l)

end LocalPlan
end
end CubicHP.Ratio
