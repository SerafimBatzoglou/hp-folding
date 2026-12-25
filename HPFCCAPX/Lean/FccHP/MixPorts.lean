module

public import FccHP.MixPadding

/-! Two equally weighted port families, and a reversible wrapper for arbitrary permutations. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {X I : Type}

def tag (b : Bool) (e : X × I) : X × Bool × I := (e.1,b,e.2)

def layer (P Q : Equiv.Perm (X × I)) : X × Bool × I → X × Bool × I
  | (x,true,i) => tag true (P (x,i))
  | (x,false,i) => tag false (Q (x,i))

def blend (P Q : Equiv.Perm (X × I)) : Equiv.Perm (X × Bool × I) where
  toFun := layer P Q
  invFun := layer P.symm Q.symm
  left_inv := by
    rintro ⟨x,b,i⟩
    cases b <;> simp [layer,tag]
  right_inv := by
    rintro ⟨x,b,i⟩
    cases b <;> simp [layer,tag]

def flip (P : Equiv.Perm (X × I)) : X × Bool × I → X × Bool × I
  | (x,true,i) => tag false (P (x,i))
  | (x,false,i) => tag true (P.symm (x,i))

theorem twice (P : Equiv.Perm (X × I)) : Function.Involutive (flip P) := by
  rintro ⟨x,b,i⟩
  cases b <;> simp [flip,tag]

def turn (P : Equiv.Perm (X × I)) : Equiv.Perm (X × Bool × I) where
  toFun := flip P
  invFun := flip P
  left_inv := twice P
  right_inv := twice P

theorem reversible {P Q : Equiv.Perm (X × I)}
    (h : Function.Involutive P) (k : Function.Involutive Q) : Function.Involutive (blend P Q) := by
  rintro ⟨x,b,i⟩
  change layer P Q (layer P Q (x,b,i)) = _
  cases b <;> simp [layer,tag,h _,k _]

def stay (P : Equiv.Perm (X × I)) := blend P (Equiv.refl _)

theorem stay_inv {P : Equiv.Perm (X × I)} (h : Function.Involutive P) :
    Function.Involutive (stay P) := reversible h (fun _ => rfl)

end FccHP.Mix
