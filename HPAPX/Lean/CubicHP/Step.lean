module

public import CubicHP.PacketRows

/-! Advance from a return to the next logical level, including changes
    of interval. Gate indices are read in the expanded list. -/
@[expose] public section
namespace CubicHP
open Spell
variable {B i : ℕ} {gs : List Gate} {ds : List ℕ}

theorem read_after {α : Type} (l r : List α) (i : ℕ) :
    (l++r)[l.length+i]? = r[i]? := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem Layout.firstSheet (h : Layout B gs ds) :
    ∃ s : Sheet B gs ds, s.before = [] ∧ s.u = [] := by
  obtain ⟨s,a,_,e⟩ := h.locate (i := 0) (Nat.zero_le _)
  have := s.count
  exact ⟨s,List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega)⟩

namespace Sheet
variable (s : Sheet B gs ds)

theorem followingSheet {t : List Gate} {r : List ℕ} (eq : s.rest = trigger::t)
    (ev : s.v = 2::r) (lay : Layout B t r) :
    ∃ d : Sheet B gs ds, d.before = s.before ++ inactive s.l ++ [trigger] ∧
      d.u = s.u ++ passes s.l ++ [2] := by
  obtain ⟨d,b,u⟩ := lay.firstSheet
  have a := d.logical
  have c := d.full
  rw [b,List.nil_append] at a
  rw [u,List.nil_append] at c
  refine ⟨⟨s.before ++ inactive s.l ++ [trigger],s.u ++ passes s.l ++ [2],
    d.l,d.rest,d.v,?_,?_,?_,d.plain,d.short,?_,.inr ⟨_,rfl⟩,d.resume⟩,rfl,rfl⟩
  · exact s.logical.trans (by simp [eq,a])
  · exact s.full.trans (by simp [ev,c])
  · simp only [List.length_append,passes_length,inactive_length,List.length_cons,
      List.length_nil,s.count]
    omega
  · rw [span_append,span_append,show span [2] = 16 by rfl]
    have := s.plain.triple_even
    have := s.even
    omega

end Sheet

namespace Row
variable (z : Row B gs ds)

theorem back_read :
    0 < z.back ∧
    ds[z.back-1]? = if z.a < z.s.l.length then z.s.l[z.a]? else some 1 := by
  refine ⟨by have := z.order; omega,?_⟩
  have eq : ds = (z.s.u ++ z.s.l) ++
      1::(z.s.l.reverse ++ 1::(z.s.l ++ z.s.v)) :=
    z.s.full.trans (by simp [passes])
  have le := z.le
  have index : z.back-1 = (z.s.u ++ z.s.l).length + (z.s.l.length-z.a) := by
    rw [List.length_append,back]
    omega
  rw [index]
  refine (congrArg (fun l : List ℕ => l[(z.s.u ++ z.s.l).length + (z.s.l.length-z.a)]?) eq).trans ?_
  rw [read_after]
  split
  next lt =>
    rw [show z.s.l.length-z.a = z.s.l.length-1-z.a+1 by omega,
      List.getElem?_cons_succ,List.getElem?_append_left (by rw [List.length_reverse]; omega),
      List.getElem?_reverse (by omega),show z.s.l.length-1-(z.s.l.length-1-z.a) = z.a by omega]
  next ge => rw [show z.s.l.length-z.a = 0 by omega]; rfl

structure Step (z y : Row B gs ds) (a : Gate) : Prop where
  next : y.level = z.level+1
  entry : gs[z.level]? = some a
  positive : 0 < z.back
  read : ds[z.back-1]? = some (if a.hit then 1 else a.width)
  change : (a.hit = false ∧ z.back = y.back+1) ∨
    (a = trigger ∧ y.first = z.third+1 ∧ ds[z.third]? = some 2)

theorem step (lt : z.level < gs.length) :
    ∃ y : Row B gs ds, ∃ a, z.Step y a := by
  have eq : gs[z.level]? = (inactive z.s.l ++ z.s.rest)[z.a]? := by
    have list := z.s.logical
    rw [List.append_assoc] at list
    exact (congrArg (fun l : List Gate => l[z.level]?) list).trans (read_after ..)
  obtain ⟨pos,h⟩ := z.back_read
  by_cases small : z.a < z.s.l.length
  · rw [ite_eq_left small] at h
    rw [List.getElem?_append_left (by rw [inactive_length]; exact small),inactive,
      List.getElem?_map,List.getElem?_eq_getElem small] at eq
    rw [List.getElem?_eq_getElem small] at h
    refine ⟨⟨z.s,z.a+1,small⟩,⟨z.s.l[z.a],false⟩,?_,eq,pos,h,.inl ⟨rfl,?_⟩⟩
    · simp [level,add_assoc]
    · simp only [back]; omega
  · have le := z.le
    have last : z.a = z.s.l.length := by omega
    rw [ite_eq_right small] at h
    have len := congrArg List.length z.s.logical
    rw [List.length_append,List.length_append,inactive_length] at len
    unfold level at lt
    rcases z.s.resume with ⟨end',_⟩|⟨t,r,a,b,lay⟩
    · rw [end',List.length_nil] at len
      omega
    rw [a,List.getElem?_append_right (by rw [inactive_length]; omega),inactive_length,
      show z.a-z.s.l.length = 0 by omega] at eq
    obtain ⟨d,bef,u⟩ := z.s.followingSheet a b lay
    refine ⟨⟨d,0,Nat.zero_le _⟩,trigger,?_,eq,pos,h,.inr ⟨rfl,?_,?_⟩⟩
    · simp only [level,bef,List.length_append,List.length_cons,List.length_nil,inactive_length]; omega
    · simp only [first,third,u,List.length_append,List.length_cons,List.length_nil,passes_length]; omega
    · refine (congrArg (fun l : List ℕ => l[z.third]?) z.s.full).trans ?_
      have e : z.third = (z.s.u ++ passes z.s.l).length + 0 := by
        rw [third,List.length_append,passes_length]; omega
      change (z.s.u ++ passes z.s.l ++ z.s.v)[z.third]? = _
      rw [e,read_after,b]
      rfl

end Row
end CubicHP
