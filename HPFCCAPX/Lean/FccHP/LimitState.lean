module

public import FccHP.IssueCompile

/-! Bound every iterate on arbitrary input strings by storing a unary cap and truncating the next state. -/
@[expose] public section
namespace FccHP.Limit
open Port (endpoint Fast)
open Program
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

structure Task where
  rounds : ℕ
  cap : ℕ
  raw : Data

variable (f : Data → Data)

def run (x : Task) : ℕ → Data
  | 0 => x.raw
  | j+1 => (f (run x j)).take x.cap

def data (x : Task) (j : ℕ) := unaries x.cap ++ run f x j

theorem length (x : Task) (j : ℕ) :
    (data f x j).length = x.cap+1+(run f x j).length := by
  rw [data,List.length_append,show (unaries x.cap).length = x.cap+1 from Format.length_nat _]

noncomputable def process : Orbit.Process Task where
  rounds := Task.rounds
  data := data f
  space := Polynomial.X + Polynomial.X
  size x j _ := by
    rw [Polynomial.eval_add,Polynomial.eval_X,Orbit.clock_length,length,length]
    cases j with
    | zero => omega
    | succ j => simp only [run,List.length_take]; omega

theorem update (p : Fast f) :
    ∃ g, Fast g ∧ (process f).updates g := by
  let src := fun x : ℕ × Data => unaries x.1 ++ x.2
  have w := input src
  have u : Value src Prod.fst := (w.field 0).congr fun _ => Port.head _ _
  have a : Output src Prod.snd := w.strip.congr fun _ => Keep.strip_ok _ _
  obtain ⟨g,h,e⟩ := u.word.append ((a.apply p).take u)
  exact ⟨g,h,fun x j _ => e (x.cap,run f x j)⟩

end FccHP.Limit
