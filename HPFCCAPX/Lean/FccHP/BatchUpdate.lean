module

public import FccHP.BatchRecord

/-! A polynomial-time transducer for one row gives a total append step, with exact agreement on every framed record. -/
@[expose] public section
namespace FccHP.Batch
open Port (endpoint Fast)
open Program
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

variable {f : Data → Data}

def request (j : ℕ) (a : Data) := unaries j ++ a

def acc (f : Data → Data) (a : Data) : ℕ → Data
  | 0 => []
  | j+1 => acc f a j ++ f (request j a)

def state (f : Data → Data) (a : Data) (j : ℕ) := pack j a (acc f a j)

theorem update (p : Fast f) :
    ∃ g, Fast g ∧ ∀ a j, g (state f a j) = state f a (j+1) := by
  let S := Data × ℕ
  let src := fun x : S => state f x.1 x.2
  obtain ⟨i,u,b⟩ := read (src := src) (i := Prod.snd) (a := Prod.fst)
    (b := fun x => acc f x.1 x.2) (input src)
  have w := (i.word.append u).apply p
  obtain ⟨g,h,r⟩ := packCost (i.add (constant src 1)) u (b.append w)
  exact ⟨g,h,fun a j => r (a,j)⟩

theorem start (f : Data → Data) {n : Data → ℕ} (h : Value id n) :
    Fast (fun a => Orbit.clock (n a) (state f a 0)) := by
  have w := packCost (constant id 0) (input (id : Data → Data)) (empty id)
  have r := ((constant id 2).mul h).add (constant id 1)
  exact fast ((r.word.append ((constant id 0).word.append w)).congr
    (fun s => (Port.clock _ _).symm))

theorem extract (f : Data → Data) (n : Data → ℕ) :
    Output (fun a => state f a (n a)) (fun a => acc f a (n a)) :=
  (read (i := n) (a := id) (b := fun a => acc f a (n a))
    (input (fun a => state f a (n a)))).2.2

end FccHP.Batch
