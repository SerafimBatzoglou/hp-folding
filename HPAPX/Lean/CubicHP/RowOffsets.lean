module

public import CubicHP.Wings

/-! Transfer a row of the three-pass schedule to its exact letter
    coordinates inside the complete single-chain compiler. -/
@[expose] public section
namespace CubicHP
open Spell
variable {g m B o n i : ℕ} {ss : List Strand} {s : Strand}
  {gs : List Gate} {ds : List ℕ}

def baseOf (o : ℕ) (ds : List ℕ) (i : ℕ) := o + span (ds.take i)
def origin (g m : ℕ) (ss : List Strand) (n : ℕ) (s : Strand) :=
  offset g m (ss.take n) s

theorem at_origin (g m : ℕ) (a : ss[n]? = some s) :
    At (word g m ss) (origin g m ss n s) s.gates := by
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp a
  have split := (List.take_append_drop n ss).symm
  rw [List.drop_eq_getElem_cons lt,e] at split
  have h := located g m (ss.take n) s (ss.drop (n+1))
  rw [← split] at h
  exact h

theorem Spell.Occurs.coord {j : Idx (word g m ss)} (a : Occurs j n s i) :
    j.val = baseOf (origin g m ss n s) s.gates i + 2 := by
  obtain ⟨_,_,_,_,d,h,e⟩ := a
  have split := (congrArg (List.take n) d.strand).trans (List.take_left' h)
  rw [baseOf,origin,split,d.gates,List.take_left' e]
  exact d.index

namespace Row
variable (z : Row B gs ds)

def lead (o : ℕ) := o + span z.s.u

theorem first_eq (o : ℕ) : baseOf o ds z.first = z.lead o + span z.left := by
  have eq : ds = (z.s.u ++ z.left) ++
      (z.right ++ 1::(z.s.l.reverse ++ 1::(z.s.l ++ z.s.v))) := by
    refine z.s.full.trans ?_
    simp only [passes,List.append_assoc,List.cons_append,List.nil_append]
    rw [← List.append_assoc z.left z.right,z.cut]
  have len : (z.s.u ++ z.left).length = z.first := by
    rw [List.length_append,z.left_length]; rfl
  have e := (congrArg (List.take z.first) eq).trans (List.take_left' len)
  rw [baseOf,e,span_append,lead,Nat.add_assoc]

theorem back_eq (o : ℕ) :
    baseOf o ds z.back = z.lead o + span z.left + 2*span z.right + 11 := by
  have e := (congrArg (List.take z.back) z.split_return).trans (List.take_left' z.previous_length)
  have h := congrArg span z.cut
  rw [span_append] at h
  rw [baseOf,e,previous,span_append,span_append,span_append,span_rev,
    show span [1] = 11 by rfl,lead]
  omega

theorem third_eq (o : ℕ) :
    baseOf o ds z.third = z.lead o + 2*span z.s.l + 22 + span z.left := by
  let u := z.s.u ++ z.s.l ++ [1] ++ z.s.l.reverse ++ [1] ++ z.left
  have eq : ds = u ++ (z.right ++ z.s.v) := by
    refine z.s.full.trans ?_
    simp only [u,passes,List.append_assoc,List.cons_append,List.nil_append]
    rw [← List.append_assoc z.left z.right,z.cut]
  have len : u.length = z.third := by
    simp only [u,List.length_append,z.left_length,List.length_cons,List.length_nil,
      List.length_reverse,third]
    omega
  have e := (congrArg (List.take z.third) eq).trans (List.take_left' len)
  simp only [baseOf,e,u,span_append,span_rev,show span [1] = 11 by rfl,lead]
  omega

theorem wings {f : Fold (word g m ss)} (role : Roles B ss) (h : At (word g m ss) o ds)
    (p : Margin f B (z.lead o) (z.lead o+3*span z.s.l+22)) :
    f.Wing (baseOf o ds z.first) (baseOf o ds z.back) ∧
    f.Wing (baseOf o ds z.third) (baseOf o ds z.back) := by
  have a : At (word g m ss) (z.lead o) (passes (z.left ++ z.right) ++ z.s.v) := by
    rw [z.cut]
    exact At.skip z.s.u (by rw [z.s.full,List.append_assoc] at h; exact h)
  rw [z.first_eq,z.back_eq,z.third_eq]
  have v := a.wings role z.left_plain z.right_plain (f := f) (by rw [z.cut]; exact p)
  rwa [z.cut] at v

end Row
end CubicHP
