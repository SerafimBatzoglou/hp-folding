module

public import HP3D.WindowRate

/-! An expression describes a Boolean mask on gap types and the arrows of the matching. Its bounds are checked at every relative read. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

inductive Atom
  | positive | single | long | left | right
  deriving DecidableEq

namespace Atom
def input : Atom → Test
  | positive => Profile.positive
  | single => Scene.Exchange.unitGap
  | long => Profile.long
  | left => fun a i => Scan.left a i
  | right => fun a i => Scan.left a (i+1)

def decode : Atom → Label → Bool
  | positive => fun x => decide (x.kind ≠ 0)
  | single => fun x => decide (x.kind = 1)
  | long => fun x => decide (x.kind = 2)
  | left => Label.fl
  | right => Label.fr

theorem correct (p : Atom) (a : Gaps) (i : ℕ) : p.decode (mark a i) = p.input a i := by
  cases p
  · apply Bool.eq_iff_iff.mpr
    simp only [input,decode,Profile.positive,decide_eq_true_eq,mark,cap,ne_eq,Fin.ext_iff,Fin.val_zero]
    omega
  · apply Bool.eq_iff_iff.mpr
    simp only [input,decode,Scene.Exchange.unitGap,decide_eq_true_eq,mark,cap,Fin.ext_iff,Fin.val_one]
    omega
  · simp only [input,decode,mark,Profile.long,Joint.cap_two]
  · rfl
  rfl

end Atom

inductive Expr
  | atom (p : Atom)
  | lit (b : Bool)
  | inv (x : Expr)
  | both (x y : Expr)
  | either (x y : Expr)
  | back (x : Expr)
  | step (x : Expr)
  deriving DecidableEq

namespace Expr

def input : Expr → Test
  | atom p => p.input
  | lit b => fun _ _ => b
  | inv x => Scene.negated x.input
  | both x y => bothAt x.input y.input
  | either x y => fun a i => x.input a i || y.input a i
  | back x => Scene.previous x.input
  | step x => Slide.after x.input

def value (r : ℕ → Label) : Expr → ℕ → Bool
  | atom p, j => p.decode (r j)
  | lit b, _ => b
  | inv x, j => !(value r x j)
  | both x y, j => value r x j && value r y j
  | either x y, j => value r x j || value r y j
  | back x, j => value r x (j-1)
  | step x, j => value r x (j+1)

def fits : Expr → ℕ → Bool
  | atom _, j => decide (j ≤ 6)
  | lit _, _ => true
  | inv x, j => fits x j
  | both x y, j | either x y, j => fits x j && fits y j
  | back x, j => decide (0 < j) && fits x (j-1)
  | step x, j => fits x (j+1)

theorem read_at {a : Gaps} {i : ℕ} (r : ℕ → Label)
    (h : ∀ j ≤ 6, r j = mark a (i+j)) (x : Expr) (j : ℕ) (f : x.fits j) :
    value r x j = x.input a (i+j) := by
  induction x generalizing j with
  | atom p => rw [value,h j (of_decide_eq_true f),Atom.correct]; rfl
  | lit b => rfl
  | inv x ih => rw [value,ih j f]; rfl
  | both x y p q =>
    obtain ⟨u,v⟩ := Bool.and_eq_true .. |>.mp f
    rw [value,p j u,q j v]; rfl
  | either x y p q =>
    obtain ⟨u,v⟩ := Bool.and_eq_true .. |>.mp f
    rw [value,p j u,q j v]; rfl
  | back x ih =>
    rw [fits,Bool.and_eq_true,decide_eq_true_eq] at f
    rw [value,ih _ f.2,show i+(j-1) = i+j-1 by omega]; rfl
  | step x ih =>
    rw [value,ih (j+1) f,← add_assoc]; rfl

def evaluate (x : Expr) (b : Bool) (j : ℕ) (e : History.Edge) :=
  value (sample e b) x j

theorem frequency (L : Limit) (b : Bool) (x : Expr) {j : ℕ} (v : j ≤ 6) (f : x.fits j) :
    L.rate (oriented b x.input) = History.freq L (x.evaluate b j) := by
  apply Local.average L b j v
  intro a i h
  exact read_at _ (from_input h b) x j f

end Expr

end Local
end
end HP3D.Profile
