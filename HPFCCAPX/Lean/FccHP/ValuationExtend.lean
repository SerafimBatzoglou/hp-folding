module

public import FccHP.ValuationDigit

/-! Maintain the feasibility output and the objective wires while building an accumulator. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

open Threshold

structure Bundle (t n : ℕ) where
  C : Circuit t n
  ok : Wire t n
  data : ℕ → Wire t n

namespace Bundle
variable (B : Bundle t n)

def status (w : Bits t) := B.C.state w B.ok
def digits (w : Bits t) := B.C.state w ∘ B.data

def add (j : Wire t n) (op : Bool → Bool → Bool) : Bundle t (n+1) where
  C := push B.C B.C.out j op
  ok := keep B.ok
  data := keep ∘ B.data

theorem extend (j : Wire t n) (op : Bool → Bool → Bool) (w : Bits t) :
    (B.add j op).status w = B.status w ∧ (B.add j op).digits w = B.digits w ∧
    (B.add j op).C.accept w = op (B.C.accept w) (B.C.state w j) :=
  ⟨previous _ _ _ _ _ _,funext (fun _ => previous _ _ _ _ _ _),output _ _ _ _ _⟩

def loop (d : Mode) (z : ℕ) : (i : ℕ) → Bundle t (n+1+i)
  | 0 => B.add B.ok (fun _ _ => true)
  | i+1 =>
    let s := loop d z i
    s.add (s.data i) (test d (bit z i))

theorem invariant (d : Mode) (z : ℕ) (w : Bits t) (i : ℕ) :
    let s := B.loop d z i
    s.status w = B.status w ∧ s.digits w = B.digits w ∧
    s.C.accept w = decide (d.dominates (low (B.digits w) i) (z % 2^i)) := by
  induction i with
  | zero =>
    obtain ⟨u,v,e⟩ := B.extend B.ok (fun _ _ => true) w
    refine ⟨u,v,e.trans ?_⟩
    simp [low,Nat.mod_one,d.refl]
  | succ i ih =>
    obtain ⟨u,v,e⟩ := ih
    let s := B.loop d z i
    obtain ⟨a,b,q⟩ := s.extend (s.data i) (test d (bit z i)) w
    refine ⟨a.trans u,b.trans v,q.trans ?_⟩
    rw [show s.C.accept w = _ from e,show s.C.state w (s.data i) = _ from congrFun v i]
    exact test_ok _ _ _ _

end Bundle
end FccHP.Valuation
