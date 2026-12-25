module

public import FccHP.UnarySearch

/-! Iterate a bounded unary computation while keeping the source available. Store the iteration index as well as the current value. -/
@[expose] public section
namespace FccHP.Unary
open Port (endpoint Fast)
open Program NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N t : ℕ}

def record (k v : ℕ) (u : Data) := unaries k ++ (unaries v ++ u)

theorem recordCost (p : Value src i) (q : Value src j) (h : Output src a) :
    Output src (fun s => record (i s) (j s) (a s)) := p.word.append (q.word.append h)

theorem read (p : Output src (fun s => record (i s) (j s) (a s))) :
    Value src i ∧ Value src j ∧ Output src a := by
  have w : Output src (fun s => unaries (j s) ++ a s) :=
    p.strip.congr (fun _ => Keep.strip_ok _ _)
  exact ⟨(p.field 0).congr (fun _ => Port.head _ _),
    (w.field 0).congr (fun _ => Port.head _ _),w.strip.congr (fun _ => Keep.strip_ok _ _)⟩

theorem iterate (p : Value src n) (q : Value src m) (f : S → ℕ → ℕ)
    (h : Value src (fun s => f s 0)) (z : ∀ s k, k ≤ n s → f s k ≤ m s)
    (step : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ l : X → ℕ, Value r l → Value r (fun x => f (g x) (l x)) →
      Value r (fun x => f (g x) (l x+1))) :
    Value src (fun s => f s (n s)) := by
  let a := fun s k => record k (f s k) (src s)
  let u := fun y : S × ℕ => a y.1 y.2
  obtain ⟨w,v,b⟩ := read (src := u) (i := Prod.snd) (j := fun y => f y.1 y.2)
    (a := fun y => src y.1) (input u)
  obtain ⟨g,t,e⟩ := recordCost (w.add (constant u 1)) (step Prod.fst b Prod.snd w v) b
  have o := input src
  have c := ((p.add q).add o.length).add (constant src 2)
  have r := Limit.exact t p c a (recordCost (constant src 0) h o)
    (fun s k _ => e (s,k)) (by
      intro s k b
      have d (i : ℕ) : (unaries i).length = i+1 := Format.length_nat _
      have := z s k b
      simp only [a,record,List.length_append,d]
      omega)
  exact (read (i := n) (j := fun s => f s (n s)) (a := src) r).2.1

end FccHP.Unary
