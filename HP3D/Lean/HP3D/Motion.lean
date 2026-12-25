module

public import HP3D.Digits

/-! A path can be emitted using any fixed code on the twelve directions.
In particular, it can supply its coordinate signs and its final output bits. -/
@[expose] public section
namespace HP3D.Cost
open FccHP CubicHP.Machine.Stack

variable {U V : Type} {x : U → Bits} {w : V → Bits}
  {p q : U → Path} {n t : U → ℕ}

def Motion (x : U → Bits) (p : U → Path) :=
  ∀ code : Site → Bits, Writes x (fun u => (p u).flatMap code)

theorem Motion.via (h : Motion x p) (g : V → U) (s : Writes w (fun v => x (g v))) :
    Motion w (fun v => p (g v)) := fun code => (h code).via g s

theorem Motion.append (a : Motion x p) (b : Motion x q) :
    Motion x (fun u => p u ++ q u) :=
  fun code => ((a code).append (b code)).congr fun _ => (List.flatMap_append ..).symm

theorem Motion.map (a : Motion x p) (f : Site → Bool) :
    Writes x (fun u => (p u).map f) := by
  apply (a (fun d => [f d])).congr
  intro u
  induction p u with
  | nil => rfl
  | cons d ds ih => simp [ih]

theorem Motion.len (a : Motion x p) : Num x (fun u => (p u).length) :=
  (a.map (fun _ => true)).len.congr fun _ => List.length_map _

theorem Motion.bits (a : Motion x p) :
    Writes x (fun u => (p u).tail.flatMap encode) := by
  apply ((a encode).drop (Num.lit _ 4)).congr
  intro u
  cases p u <;> rfl

theorem Num.run (h : Num x n) (d : Site) :
    Motion x (fun u => List.replicate (n u) d) := by
  intro code
  apply (h.collect (f := fun _ _ => code d)
    (fun {_} _ {_ _} _ _ => Writes.fixed _ _)).congr
  intro u
  dsimp only
  induction n u with
  | zero => rfl
  | succ j ih => simp [collect_step, List.replicate_succ', ih]

theorem Num.dynamic (a : Num x n) (b : Num x t) :
    Motion x (fun u => List.replicate (n u) (Search.face (t u))) := by
  intro code
  let v (u : U) : Fin 12 := ⟨t u % 12,Nat.mod_lt _ (by decide)⟩
  have iv : Num x (fun u => (v u).val) := b.mod (Num.lit _ 12)
  have inj : Function.Injective (fun i : Fin 12 => unary i.val) := by
    intro i j e
    exact Fin.ext (by simpa using congrArg List.length e)
  apply Fast.casesOf (value := v) inj iv
  intro i
  have h : Num _ _ := a.pull (fun u : {u // v u = i} => u.val)
  apply (h.run (Search.face i.val) code).congr
  intro u
  dsimp only
  rw [← congrArg Fin.val u.property]
  simp [Search.face,v]
  rfl

theorem decoded (a : Num x n) (b : Num x t) (k : ℕ) :
    Motion x (fun u => Search.decode (n u) k (t u)) := by
  induction k generalizing t with
  | zero => exact fun _ => Writes.fixed _ []
  | succ k ih =>
    have hi := b.div (Num.lit _ 12)
    have hs := hi.mod a.succ
    exact (hs.dynamic b).append (ih (hi.div a.succ))

theorem Num.count (a : Num x n) (k : ℕ) : Num x (fun u => Search.count (n u) k) :=
  Num.pow ((Num.lit _ 12).mul a.succ) k

end HP3D.Cost
