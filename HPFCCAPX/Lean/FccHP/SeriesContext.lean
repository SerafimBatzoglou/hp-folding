module

public import FccHP.FlatMain

/-! A bounded sum may be used in any environment agreeing on its free indices. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

structure Context (S : Type) where
  u : S → Data
  a : S → Data
  depth : ℕ
  slots : S → Env

variable {C : Context S} {f g : S → ℕ}

def Context.ok (C : Context S) (s : S) (e : Env) := ∀ i < C.depth, e i = C.slots s i

def Num (C : Context S) (w : ℕ) (f : S → ℕ) :=
  ∃ z : Term, Machine.width z ≤ w ∧ ∀ s e, C.ok s e → z.eval (C.u s) (C.a s) e = f s

theorem Num.widen (p : Num C b f) (h : b ≤ c) : Num C c f := by
  obtain ⟨t,l,r⟩ := p
  exact ⟨t,l.trans h,r⟩

theorem Num.congr (p : Num C b f) (h : ∀ s, f s = g s) : Num C b g := (funext h) ▸ p

theorem const (C : Context S) (v : ℕ) : Num C 0 (fun _ => v) :=
  ⟨.num v,le_rfl,fun _ _ _ => rfl⟩

theorem lengths (C : Context S) : Num C 0 (fun s => (C.u s).length) ∧
    Num C 0 (fun s => (C.a s).length) :=
  ⟨⟨.len false,le_rfl,fun _ _ _ => rfl⟩,⟨.len true,le_rfl,fun _ _ _ => rfl⟩⟩

theorem polynomial (C : Context S) (p : Polynomial ℕ) :
    Num C 2 (fun s => p.eval (C.u s).length) := by
  obtain ⟨t,h,e⟩ := Layout.numeric false p
  exact ⟨t,h,fun s v _ => e _ _ v⟩

theorem Num.read (p : Num C b f) (t : Bool) :
    Num C b (fun s => cell (if t then C.a s else C.u s) (f s)) := by
  obtain ⟨z,h,e⟩ := p
  exact ⟨.bit t z,h,by intro s v l; rw [Term.eval,e _ _ l]⟩

theorem Num.op (p : Num C b f) (q : Num C c g) (o : Op) :
    Num C (max b (c+1)) (fun s => o.apply (f s) (g s)) := by
  obtain ⟨x,l,a⟩ := p
  obtain ⟨y,r,m⟩ := q
  refine ⟨.op o x y,?_,?_⟩
  · rw [Machine.width]; omega
  intro s e h
  rw [Term.eval,a _ _ h,m _ _ h]

theorem Num.add (p : Num C b f) (q : Num C c g) :
    Num C (max b (c+1)) (fun s => f s + g s) := p.op q .add
theorem Num.sub (p : Num C b f) (q : Num C c g) :
    Num C (max b (c+1)) (fun s => f s - g s) := p.op q .sub
theorem Num.mul (p : Num C b f) (q : Num C c g) :
    Num C (max b (c+1)) (fun s => f s * g s) := p.op q .mul
theorem Num.lt (p : Num C b f) (q : Num C c g) :
    Num C (max b (c+1)) (fun s => flag (f s < g s)) := p.op q .lt
theorem Num.eq (p : Num C b f) (q : Num C c g) :
    Num C (max b (c+1)) (fun s => flag (f s = g s)) := p.op q .eq

end FccHP.Series
