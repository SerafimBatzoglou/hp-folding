module

public import SquareFold.UnequalTable
public import SquareFold.BandScan

/-! Kernel check of the requests closed by paired charges. -/
@[expose] public section
namespace SquareFold.Middle

def pairedGroup : List (Fin 292) := [26,27] ++
  [33,34] ++
  [35,36,42] ++
  [43,49] ++
  [50,52] ++
  [58,59,68]
def pairedIndex (i : Fin 292) := decide (i ∈ pairedGroup)
def afterPaired (i : Fin 292) := afterUnequal i && !pairedIndex i

set_option Elab.async false

theorem paired_parts {i : Fin 292}
    (a : Scan.checked (chargeTest pairedReject) (((entry i).1-1:ℤ)/2)
      (((entry i).1-1:ℤ)/2) ((entry i).1/2) (2*((entry i).2:ℤ)-1) = true)
    (b : Scan.checked (chargeTest pairedReject) (((entry i).1-1:ℤ)/2)
      ((entry i).1/2) (((entry i).1-1:ℤ)/2) (2*((entry i).2:ℤ)-1) = true) :
    Scan.both pairedTest i = true :=
  Bool.and_eq_true_iff.mpr ⟨a,b⟩

set_option maxHeartbeats 10000000 in
theorem batch26 : ([26,27] : List (Fin 292)).all (Scan.both pairedTest) = true := by
  simp only [List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' apply And.intro
  all_goals apply paired_parts <;> apply Scan.bands <;> decide +kernel

set_option maxHeartbeats 10000000 in
theorem batch33 : ([33,34] : List (Fin 292)).all (Scan.both pairedTest) = true := by
  simp only [List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' apply And.intro
  all_goals apply paired_parts <;> apply Scan.bands <;> decide +kernel

set_option maxHeartbeats 10000000 in
theorem batch35 : ([35,36,42] : List (Fin 292)).all (Scan.both pairedTest) = true := by
  simp only [List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' apply And.intro
  all_goals apply paired_parts <;> apply Scan.bands <;> decide +kernel

set_option maxHeartbeats 10000000 in
theorem batch43 : ([43,49] : List (Fin 292)).all (Scan.both pairedTest) = true := by
  simp only [List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' apply And.intro
  all_goals apply paired_parts <;> apply Scan.bands <;> decide +kernel

set_option maxHeartbeats 10000000 in
theorem batch50 : ([50,52] : List (Fin 292)).all (Scan.both pairedTest) = true := by
  simp only [List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' apply And.intro
  all_goals apply paired_parts <;> apply Scan.bands <;> decide +kernel

set_option maxHeartbeats 10000000 in
theorem batch58 : ([58,59,68] : List (Fin 292)).all (Scan.both pairedTest) = true := by
  simp only [List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' apply And.intro
  all_goals apply paired_parts <;> apply Scan.bands <;> decide +kernel

theorem paired_table : pairedGroup.all (Scan.both pairedTest) = true := by
  simp only [pairedGroup,List.all_append,batch26,batch33,batch35,batch43,batch50,batch58,Bool.and_self]

theorem paired_checked {i : Fin 292} (h : pairedIndex i = true) :
    Scan.both pairedTest i = true :=
  List.all_eq_true.mp paired_table i (of_decide_eq_true h)

theorem afterPaired_count :
    ((List.finRange 292).filter afterPaired).length = 35 ∧
    ((List.finRange 292).filter fun i => !afterPaired i).length = 257 := by decide +kernel

theorem paired_list :
    ((List.finRange 292).filter afterPaired).map Fin.val =
      List.range 26 ++ [29,30,31,32,39,40,41,290,291] :=
  by decide +kernel

end SquareFold.Middle
