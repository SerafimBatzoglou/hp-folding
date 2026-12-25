module

public import SquareFold.RowBox

/-! A constant drawing instruction on each run of the same row status.
A horizontal reversal would identify two different monomers. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP

variable {w : Word} {p : Idx w → ℕ × ℕ} {K : ℕ}

def rising (p : Idx w → ℕ × ℕ) (i : Idx w) : Prop :=
  ∃ u v : Idx w, u.val+1 = v.val ∧ (i = u ∨ i = v) ∧
    (p u).2 = (p v).2 ∧ (p u).1 + 1 = (p v).1

instance (p : Idx w → ℕ × ℕ) (i : Idx w) : Decidable (rising p i) := by
  unfold rising
  infer_instance

theorem no_rise (h : legal w (sites p)) {i j : Idx w} (e : i.val+1 = j.val)
    (same : (p i).2 = (p j).2) (down : (p j).1+1 = (p i).1) :
    ¬rising p i ∧ ¬rising p j := by
  have inj {u v : Idx w} (x : (p u).1 = (p v).1) (y : (p u).2 = (p v).2) : u = v :=
    h.1 (by simp only [sites,x,y])
  constructor
  · rintro ⟨u,v,t,rfl|rfl,y,x⟩
    · have a : v = j := Fin.ext (by omega)
      subst v
      omega
    have a : u = j := inj (by omega) (by omega)
    have := congrArg Fin.val a
    omega
  rintro ⟨u,v,t,rfl|rfl,y,x⟩
  · have a : i = v := inj (by omega) (by omega)
    have := congrArg Fin.val a
    omega
  have a : u = i := Fin.ext (by omega)
  subst u
  omega

structure Ink where
  below : Bool
  here : Bool
  right : Bool
  offset : ℕ
deriving DecidableEq, Repr, Inhabited

def Ink.atIndex (t : Ink) (n i : ℕ) : Cell :=
  ⟨t.below,t.here,if t.here then
    (if t.right then t.offset+i-n else t.offset-i) else 0⟩

def ink (p : Idx w → ℕ × ℕ) (y : ℕ) (i : Idx w) : Ink :=
  if (p i).2 = y then
    if rising p i then ⟨false,true,true,(p i).1+w.length-i.val⟩
    else ⟨false,true,false,(p i).1+i.val⟩
  else ⟨decide ((p i).2 < y),false,false,0⟩

theorem ink_exact (p : Idx w → ℕ × ℕ) (y : ℕ) (i : Idx w) :
    (ink p y i).atIndex w.length i.val = read p y i := by
  by_cases e : (p i).2 = y
  · by_cases l : rising p i <;> simp [ink,e,l,Ink.atIndex,read]
    omega
  simp [ink,e,Ink.atIndex,read]

theorem ink_bound (a : Inside p) (y : ℕ) (i : Idx w) :
    (ink p y i).offset ≤ 3*w.length := by
  have z := (a i).2.1
  unfold side at z
  unfold ink
  split_ifs <;> dsimp only <;> omega

theorem same_ink (h : legal w (sites p)) (y : ℕ) {i j : Idx w}
    (e : i.val+1 = j.val) (lo : (p i).2 < y ↔ (p j).2 < y)
    (hi : (p i).2 < y+1 ↔ (p j).2 < y+1) : ink p y i = ink p y j := by
  by_cases a : (p i).2 = y
  · have b : (p j).2 = y := by omega
    have eq := a.trans b.symm
    have z := h.2 _ _ e
    simp only [sites,unit] at z
    rcases (show (p i).1+1 = (p j).1 ∨ (p j).1+1 = (p i).1 by omega) with u|d
    · have l : rising p i := ⟨i,j,e,.inl rfl,eq,u⟩
      have r : rising p j := ⟨i,j,e,.inr rfl,eq,u⟩
      simp [ink,a,b,l,r]
      omega
    obtain ⟨l,r⟩ := no_rise h e eq d
    simp [ink,a,b,l,r]
    omega
  have b : (p j).2 ≠ y := by omega
  simp only [ink,ite_eq_right a,ite_eq_right b,lo]

theorem Thin.breaks (t : Thin (sites p) K) (h : legal w (sites p)) (y : ℕ) :
    ∃ s : Finset (Idx w), s.card ≤ 2*K ∧
      ∀ i j : Idx w, i.val+1 = j.val → j ∉ s → ink p y i = ink p y j := by
  obtain ⟨a,u,l⟩ := t y
  obtain ⟨b,v,r⟩ := t (y+1 : ℕ)
  refine ⟨a ∪ b,(Finset.card_union_le _ _).trans (by omega),?_⟩
  intro i j e out
  simp only [Finset.mem_union,not_or] at out
  exact same_ink h y e (by simpa [sites] using l i j e out.1)
    (by simpa only [sites,Int.ofNat_lt] using r i j e out.2)

end SquareFold.Sweep
