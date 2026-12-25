module
public import TriAPX.GuardRun

/-! Recover the four periodic families A,B,C,D from the physical
strip order. The first C strip is at the very left of the rack. -/
@[expose] public section
namespace TriAPX.Slots.Family
variable {k : ℕ}

def row (d : Fin 4) (back : Bool) : Fin 8 := Eight.visit false d back

def time (d : Fin 4) (i : Fin k) (back : Bool) : Fin (8*k) :=
  ⟨(row d back).val*k + if back then k-1-i.val else i.val,by
    have := Nat.mul_le_mul_right k (show (row d back).val + 1 ≤ 8 by omega)
    rw [Nat.add_mul,one_mul] at this
    split <;> omega⟩

def physical (d : Fin 4) (i : Fin k) : Fin (4*k) :=
  ⟨![2*k+i.val,1+i.val,if i.val = 0 then 0 else k+i.val,3*k+i.val] d,by
    fin_cases d <;> simp <;> first | omega | split_ifs <;> omega⟩

theorem decode (d : Fin 4) (i : Fin k) (back : Bool) :
    owner (time d i back) = (physical d i,back) := by
  apply index_inj
  rw [index_owner]
  apply Fin.ext
  fin_cases d <;> cases back <;> by_cases hi : i.val = 0 <;>
    simp [row,Eight.visit,time,index,physical,times,hi] <;> (repeat' first | omega | split)

def group (k r : ℕ) : Fin 4 :=
  if r = 0 then 2 else if r ≤ k then 1 else if r < 2*k then 2 else if r < 3*k then 0 else 3

def num (k r : ℕ) : ℕ :=
  if r = 0 then 0 else if r ≤ k then r-1 else if r < 2*k then r-k
  else if r < 3*k then r-2*k else r-3*k

theorem recover (d : Fin 4) (i : Fin k) :
    group k (physical d i) = d ∧ num k (physical d i) = i.val := by
  fin_cases d <;> by_cases hi : i.val = 0 <;>
    simp [group,num,physical,hi] <;> (repeat' first | omega | split)

theorem exhaustive (r : Fin (4*k)) : ∃ d i, r = physical d i := by
  let f : Fin 4 × Fin k → Fin (4*k) := fun p => physical p.1 p.2
  have inj : Function.Injective f := by
    rintro ⟨d,i⟩ ⟨c,j⟩ (h : physical d i = physical c j)
    have H := recover d i
    rw [h] at H
    exact Prod.ext (H.1.symm.trans (recover c j).1)
      (Fin.ext (H.2.symm.trans (recover c j).2))
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩).2
  obtain ⟨⟨d,i⟩,e⟩ := sur r
  exact ⟨d,i,e.symm⟩

end TriAPX.Slots.Family
