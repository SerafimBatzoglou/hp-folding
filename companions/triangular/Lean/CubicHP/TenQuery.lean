module

public import CubicHP.MaskedProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! Five equations checked with ten Boolean reads. All coins are independent. -/
@[expose] public section
namespace CubicHP.LongCode

open Mix
abbrev Pair (B : Type) := B × B
abbrev Seed (B : Type) := Word (Pair B) × Word (Pair B) × Word (Pair B) × Word B
variable {B : Type}

def check (r : Word (Pair B)) (f : Proof (Pair B)) (u v : Proof B) (s : Seed B) : Bool :=
  let (a,b,c,p) := s
  decide (f a + f b = f (a+b) ∧ diff f (a*b) c = f a * f b ∧ diff f r c = 1 ∧
    diff f (p ∘ Prod.fst) c = u p ∧ diff f (p ∘ Prod.snd) c = v p)

def miss (b : Bool) : ℚ := if b then 0 else 1

theorem perfect {r : Word (Pair B)} {x y : B} (h : r (x,y) = 1) (s : Seed B) :
    check r (atPoint (x,y)) (atPoint x) (atPoint y) s = true := by
  rcases s with ⟨a,b,c,p⟩
  have z : ∀ a b : Bit, a+b+a=b := by decide
  simp [check,atPoint,diff,h,z]

theorem charges (r : Word (Pair B)) (f : Proof (Pair B)) (u v : Proof B)
    (a b c : Word (Pair B)) (p : Word B) :
    let d := miss (check r f u v (a,b,c,p))
    err f a b ≤ d ∧ cost (diff f (a*b) c) (f a * f b) ≤ d ∧
      cost (diff f r c) 1 ≤ d ∧ cost (diff f (p ∘ Prod.fst) c) (u p) ≤ d ∧
      cost (diff f (p ∘ Prod.snd) c) (v p) ≤ d := by
  dsimp only [miss,err]
  split
  · rename_i e
    simp only [check,decide_eq_true_eq] at e
    obtain ⟨h,i,j,k,l⟩ := e
    simp [h,i,j,k,l]
  · have le (x y : Bit) : cost x y ≤ 1 := by unfold cost; split <;> norm_num
    exact ⟨le ..,le ..,le ..,le ..,le ..⟩

variable [Fintype B] [DecidableEq B]
def loss (r : Word (Pair B)) (f : Proof (Pair B)) (u v : Proof B) :=
  mean fun s => miss (check r f u v s)

def link (f : Proof (Pair B)) (w : Proof B) (π : Pair B → B) :=
  mean fun p => masked f (p ∘ π) (w p)

theorem bounds (r : Word (Pair B)) (f : Proof (Pair B)) (u v : Proof B) :
    let η := loss r f u v
    addError f ≤ η ∧ productError f ≤ η ∧ masked f r 1 ≤ η ∧
    link f u Prod.fst ≤ η ∧ link f v Prod.snd ≤ η := by
  have go (q : Word (Pair B) → Word (Pair B) → Word (Pair B) → Word B → ℚ)
      (h : ∀ a b c p, q a b c p ≤ miss (check r f u v (a,b,c,p))) :
      (mean fun a => mean fun b => mean fun c => mean fun p => q a b c p) ≤
      loss r f u v := by
    simp only [loss,Seed,mean_pair]
    exact mean_mono fun a => mean_mono fun b => mean_mono fun c => mean_mono (h a b c)
  have t := charges r f u v
  have i := go _ (fun a b c p => (t a b c p).1)
  have j := go _ (fun a b c p => (t a b c p).2.1)
  have k := go _ (fun a b c p => (t a b c p).2.2.1)
  have l := go _ (fun a b c p => (t a b c p).2.2.2.1)
  have m := go _ (fun a b c p => (t a b c p).2.2.2.2)
  simp only [mean_const] at i j k l m
  rw [avg_flip] at l m
  exact ⟨i,j,k,l,m⟩

end CubicHP.LongCode
