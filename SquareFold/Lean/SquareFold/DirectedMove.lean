module

public import SquareFold.DirectedStrand

/-! A move witness specifies two positive prefix lengths, a
positive split position, a choice of center arm, and one entry
from the route table. -/
@[expose] public section
namespace SquareFold.Directed
open Replay (Record Gaps span flip)
open Drawing (valid Produces flip_rules flip_twice)

def options (x y : Gaps) (f t : ℕ) : Replay.Options :=
  if t = 0 ∨ y.length < t then []
  else routes f (span x) (span (y.take t)) (span (y.drop t))

def pick (x y : Gaps) (f t : ℕ) (side : Bool) :=
  if side then options y x (flip f) t else options x y f t

def move (z : Record) (w : ℕ) : Option Record := do
  let i := w%4+1
  let j := w/4%4+1
  let t := w/16%8
  let side := w/128%2 == 1
  if i > z.a.length ∨ j > z.b.length then none else
  let choices := pick (z.a.take i) (z.b.take j) z.face t side
  let (f,gain) ← choices[w/256]?
  return ⟨z.a.drop i,z.b.drop j,if side then flip f else f,z.value+gain⟩

variable {x y : Gaps} {d e v R : ℤ} {M : ℤ → Prop} {f g t : ℕ}

theorem option_ok (a : Strand x d M) (b : Strand y e (fun i => M (R-i)))
    (l : 0 < x.length) (hf : valid f) (room : d+e < R)
    (opt : (g,v) ∈ options x y f t) : Produces f g d e R M v := by
  rw [options] at opt
  split at opt
  · contradiction
  obtain ⟨p,q,eq,b₁,b₂⟩ := b.split t
  have h := b₁.nonempty (by rw [List.length_take]; omega)
  rw [eq]
  exact routes_ok a.size b₁.size b₂.size (a.nonempty l) h (by omega)
    a.first (by simpa using b.first) a.last b₁.last b₂.last hf opt

theorem oriented {side : Bool} (a : Strand x d M) (b : Strand y e (fun i => M (R-i)))
    (l : 0 < x.length) (u : 0 < y.length) (hf : valid f) (room : d+e < R)
    (opt : (g,v) ∈ pick x y f t side) :
    Produces f (if side then flip g else g) d e R M v := by
  cases side with
  | false => exact option_ok a b l hf room opt
  | true =>
    have eq : (fun i => M (R-(R-i))) = M := by
      funext i
      rw [show R-(R-i)=i by omega]
    have q : Strand x d (fun i => M (R-(R-i))) := by rwa [eq]
    have rev := option_ok b q u (flip_rules hf).1 (by omega)
      (show (g,v) ∈ options y x (flip f) t from opt)
    have hit := rev.flip
    rwa [flip_twice,eq] at hit

theorem decoded {r z : Record} {w : ℕ} (use : move r w = some z) :
    ∃ i j t side g v, 0 < i ∧ i ≤ r.a.length ∧ 0 < j ∧ j ≤ r.b.length ∧
      (g,v) ∈ pick (r.a.take i) (r.b.take j) r.face t side ∧
      z = ⟨r.a.drop i,r.b.drop j,if side then flip g else g,r.value+v⟩ := by
  simp only [move] at use
  split at use
  · simp at use
  generalize find : (pick (r.a.take (w%4+1)) (r.b.take (w/4%4+1)) r.face
    (w/16%8) (w/128%2 == 1))[w/256]? = o at use
  cases o with
  | none => simp at use
  | some p =>
    obtain ⟨g,v⟩ := p
    refine ⟨w%4+1,w/4%4+1,w/16%8,w/128%2 == 1,g,v,by omega,by omega,by omega,by omega,
      List.mem_of_getElem? find,?_⟩
    simpa using use.symm

end SquareFold.Directed
