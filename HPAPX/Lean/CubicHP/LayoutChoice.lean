module

public import CubicHP.LayoutWindow

/-! Flat selection in the original length order, and low-to-high comparison using indexed cutoff gates. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Clause Amplify

variable {X I : Type}

def join (op : Bool → Bool → Bool) := @combine X (operation op)

def choose (t v : I → Gen X) (a : Gen X) : List I → Gen X
  | [] => a
  | i::l => join (· || ·) (join (· && ·) (t i) (v i))
      (join (fun x y => (!x) && y) (t i) (choose t v a l))

theorem makes_choose {t v : I → Device X} {a : Device X}
    {s w : I → Gen X} {b : Gen X}
    (ht : ∀ i, Makes (t i) (s i)) (hv : ∀ i, Makes (v i) (w i))
    (ha : Makes a b) (l : List I) :
    Makes (Device.choose t v a l) (choose s w b l) := by
  induction l with
  | nil => exact ha
  | cons i l ih =>
    exact Makes.join _ (Makes.join _ (ht i) (hv i)) (Makes.join _ (ht i) ih)

def constant (x : X) (b : Bool) : Gen X := expr (Expr.lit x (flag (b = true)))

def chain (f : ℕ → Gen X) (c : ℕ) (a : Gen X) : ℕ → Gen X
  | 0 => a
  | i+1 => join (advance (c / 2^i)) (f i) (chain f c a i)

theorem scan_tail (x : X) (f : ℕ → Device X) (c : ℕ) (b : ℕ → Gen X)
    (h : ∀ i, Makes (f i) (b i)) (initial : Gen X)
    (t i : ℕ) (a : Device X) (ha : Makes a (chain b c initial i)) :
    Makes (Device.scan x t (fun j => f (i+j)) (c / 2^i) a)
      (if c / 2^(i+t) = 0 then chain b c initial (i+t) else constant x true) := by
  induction t generalizing a i with
  | zero =>
    rw [Device.scan,Nat.add_zero]
    split
    · exact ha
    · exact Makes.last _
  | succ t ih =>
    rw [Device.scan,Nat.div_div_eq_div_mul,← pow_succ,
      show i+t.succ = i+1+t by omega]
    have e : (fun j => f (i+(j+1))) = (fun j => f (i+1+j)) :=
      funext fun j => congrArg f (by omega)
    rw [e]
    intro n ρ
    exact ih (i+1) _ (Makes.join _ (h i) ha) ρ

def compare (x : X) (w c : ℕ) (b : ℕ → Gen X) :=
  if c / 2^w = 0 then chain b c (constant x true) w else constant x true

theorem makes_compare (x : X) (w c : ℕ) (f : ℕ → Device X) (b : ℕ → Gen X)
    (h : ∀ i, Makes (f i) (b i)) :
    Makes (Device.scan x w f c (Device.constant x true)) (compare x w c b) := by
  intro n ρ
  have m := scan_tail x f c b h (constant x true) w 0 (Device.constant x true) (Makes.last _) ρ
  simpa only [compare,Nat.zero_add,pow_zero,Nat.div_one] using m

end CubicHP.Wires.Layout
