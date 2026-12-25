module
public import TriAPX.Overlap

/-! Traverse the two exposed intervals of overlapping contacts.
The second interval may run backwards along the backbone. -/
@[expose] public section
namespace TriAPX
open Finset

structure ContactPair {w : Word} (f : Fold w) where
  a : Edge w
  b : Edge w
  ha : a ∈ f.contacts
  hb : b ∈ f.contacts
  start : a.1.val < b.1.val
  overlap : b.1.val < a.2.val
  distinct : a.2 ≠ b.2

namespace ContactPair
variable {w : Word} {f : Fold w} (B : ContactPair f)

def first := B.b.1.val-B.a.1.val
def second := max B.a.2.val B.b.2.val - min B.a.2.val B.b.2.val
def length := B.first + B.second + 2

def index (i : ℕ) : Idx w :=
  if h : i ≤ B.first then ⟨B.a.1.val+i,by unfold first at h; omega⟩
  else if e : i < B.length then
    if p : B.b.2.val ≤ B.a.2.val then
      ⟨B.b.2.val + (i-(B.first+1)),by unfold length second at e; omega⟩
    else ⟨B.b.2.val - (i-(B.first+1)),by omega⟩
  else B.a.1

theorem start_index : B.index 0 = B.a.1 := by
  simp [index]

theorem first_end : B.index B.first = B.b.1 := by
  have := B.start
  simp [index,first,Fin.ext_iff]
  omega

theorem next_start : B.index (B.first+1) = B.b.2 := by
  simp [index,length]

theorem close_index : B.index B.length = B.a.1 := by
  rw [index,dite_eq_right (by unfold length; omega),dite_eq_right (by omega)]

theorem second_end : B.index (B.length-1) = B.a.2 := by
  rw [index,dite_eq_right (by unfold length; omega),dite_eq_left (by unfold length; omega)]
  unfold length second
  split <;> apply Fin.ext <;> dsimp only <;> omega

theorem forward_index {i : ℕ} (le : i ≤ B.first) : (B.index i).val = B.a.1.val+i := by
  simp only [index,dite_eq_left le]

theorem other_index {i : ℕ} (lo : B.first < i) (hi : i < B.length) :
    (B.index i).val = if B.b.2.val ≤ B.a.2.val then
      B.b.2.val + (i-(B.first+1)) else B.b.2.val - (i-(B.first+1)) := by
  simp only [index,dite_eq_right lo.not_ge,dite_eq_left hi]
  split <;> rfl

theorem later : B.b.1.val < B.b.2.val :=
  (Nat.lt_succ_self _).trans
    (((f.mem_contacts (i := B.b.1) (j := B.b.2)).mp B.hb).2.2.2)

theorem index_inj {i j : ℕ} (il : i < B.length) (jl : j < B.length)
    (h : B.index i = B.index j) : i = j := by
  have := B.start
  have := B.later
  have := B.overlap
  rw [Fin.ext_iff] at h
  rcases le_or_gt i B.first with l|l <;> rcases le_or_gt j B.first with r|r
  · rw [B.forward_index l,B.forward_index r] at h
    omega
  · rw [B.forward_index l,B.other_index r jl] at h
    unfold length second first at jl
    unfold first at l h
    split at h <;> omega
  · rw [B.other_index l il,B.forward_index r] at h
    unfold length second first at il
    unfold first at r h
    split at h <;> omega
  rw [B.other_index l il,B.other_index r jl] at h
  unfold length second at il jl
  split at h <;> omega

end ContactPair
end TriAPX
