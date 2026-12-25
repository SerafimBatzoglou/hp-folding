module

public import SquareFold.AlignRow

/-! Emit the directed matches in column order. A partner is located
at its last site. When inserted, only this last site is used. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β γ : Type}

structure Match (α β : Type) where
  centerLeft : Bool
  center : α
  tip : β
  singleton : Bool
  insertion : Bool
  charge : ℤ
deriving Repr

def opt (f : α → β → ℤ) (a : Option α) (b : Option β) : ℤ :=
  match a,b with
  | some x,some y => f x y
  | _,_ => 0

def tax (u : Bool) (r : Run) (t : Stamp) := lost u r.flag t.1 r.singles.length t.2

def amount (m : Option (Match α β)) := (m.map Match.charge).getD 0

def insertEnd (u : Bool) (x y : α) (a b : Option (Ending β)) : Option (Match α β) :=
  match a,b with
  | some p,some q =>
    if supplies u p.run.singles.length q.run.singles.length then
      if p.run.flag then some ⟨false,y,p.tip,true,true,if q.run.flag then 2 else 1⟩ else none
    else
      if q.run.flag then some ⟨true,x,q.tip,true,true,if p.run.flag then 2 else 1⟩ else none
  | _,_ => none

theorem insert_price (u : Bool) (x y : α) (a b : Option (Ending β)) :
    amount (insertEnd u x y a b) = opt (extra u) (a.map Ending.run) (b.map Ending.run) := by
  cases a with
  | none => rfl
  | some p =>
    cases b with
    | none => rfl
    | some q =>
      simp only [insertEnd,opt,Option.map_some,extra,recovery]
      split_ifs <;> rfl

def emit (sa sb : β → Bool) (u : Bool) : Cell α β → Cell α β → Option (Match α β)
  | .plain x a,.plain y b => insertEnd u x y a b
  | .plain x a,.marked _ y j =>
    some ⟨true,x,y,sb y,false,face (sb y,j) - opt (tax u) (a.map Ending.run) (some (sb y,j))⟩
  | .marked _ x i,.plain y b =>
    some ⟨false,y,x,sa x,false,face (sa x,i) - opt (tax (!u)) (b.map Ending.run) (some (sa x,i))⟩
  | .marked x a i,.marked y b j =>
    if supplies u i j then some ⟨true,x,b,sb b,false,face (sb b,j)⟩
    else some ⟨false,y,a,sa a,false,face (sa a,i)⟩

theorem emit_price (sa sb : β → Bool) (u : Bool) (x y : Cell α β) :
    amount (emit sa sb u x y) =
      paidColumn u (stamp sa x.slot) (stamp sb y.slot) -
      opt (tax u) x.prior (stamp sb y.slot) -
      opt (tax (!u)) y.prior (stamp sa x.slot) +
      opt (extra u) x.prior y.prior := by
  cases x with
  | plain x a =>
    cases y with
    | plain y b =>
      cases a <;> cases b <;> simp only [emit,insert_price,Cell.slot,Cell.prior,stamp,
        Option.map_none,Option.map_some,opt,paidColumn,sub_zero,zero_add]
    | marked y b j =>
      cases a <;> simp [emit,amount,Cell.slot,Cell.prior,stamp,opt,paidColumn]
  | marked x a i =>
    cases y with
    | plain y b =>
      cases b <;> simp [emit,amount,Cell.slot,Cell.prior,stamp,opt,paidColumn]
    | marked y b j =>
      simp only [emit,amount,Cell.slot,Cell.prior,stamp,opt,Option.map_some,paidColumn,
        sub_zero,add_zero]
      split <;> rfl

end SquareFold.Alignment
