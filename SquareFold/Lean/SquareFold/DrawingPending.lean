module

public import SquareFold.DrawingOptions

/-! A record represents two unconsumed physical suffixes of lengths
A and B. Split both by the decoder digits, draw the consumed parts
and rebase the two suffixes on the smaller interval. -/
@[expose] public section
namespace SquareFold.Drawing
open Replay (Record Gaps)

structure Pending (z : Record) (R A B : ℤ) (M : ℤ → Prop) : Prop where
  face : valid z.face
  left : Chain z.a A M
  right : Chain z.b B (fun i => M (R-i))
  room : A+B < R

variable {r z : Record} {R A B : ℤ} {M : ℤ → Prop}

theorem Pending.positive (p : Pending z R A B M) : 0 < R := by
  have := p.left.len
  have := p.right.len
  have := p.room
  omega

def pick (x y : Gaps) (f t : ℕ) (side : Bool) :=
  if side then Replay.options y x (Replay.flip f) t else Replay.options x y f t

theorem orient {x y : Gaps} {d e v : ℤ} {f g t : ℕ} {side : Bool}
    (a : Chain x d M) (b : Chain y e (fun i => M (R-i)))
    (l : 0 < x.length) (u : 0 < y.length) (hf : valid f) (room : d+e < R)
    (opt : (g,v) ∈ pick x y f t side) :
    Produces f (if side then Replay.flip g else g) d e R M v := by
  cases side with
  | false => exact options a b l u hf room opt
  | true =>
    have eq : (fun i => M (R-(R-i))) = M := by
      funext i
      rw [show R-(R-i)=i by omega]
    have q : Chain x d (fun i => M (R-(R-i))) := by rwa [eq]
    have rev := options b q u l (flip_rules hf).1 (by omega)
      (show (g,v) ∈ Replay.options y x (Replay.flip f) t from opt)
    have hit := rev.flip
    rwa [flip_twice,eq] at hit

theorem decoded {w : ℕ} (use : Replay.move r w = some z) :
    ∃ i j t side g v, 0 < i ∧ i ≤ r.a.length ∧ 0 < j ∧ j ≤ r.b.length ∧
      (g,v) ∈ pick (r.a.take i) (r.b.take j) r.face t side ∧
      z = ⟨r.a.drop i,r.b.drop j,if side then Replay.flip g else g,r.value+v⟩ := by
  simp only [Replay.move] at use
  split at use
  · simp at use
  generalize find : (if w/128%2 == 1 then
      Replay.options (r.b.take (w/4%4+1)) (r.a.take (w%4+1)) (Replay.flip r.face) (w/16%8)
    else Replay.options (r.a.take (w%4+1)) (r.b.take (w/4%4+1)) r.face (w/16%8))[w/256]? = o at use
  cases o with
  | none => simp at use
  | some p =>
    obtain ⟨g,v⟩ := p
    refine ⟨w%4+1,w/4%4+1,w/16%8,w/128%2 == 1,g,v,by omega,by omega,by omega,by omega,
      List.mem_of_getElem? find,?_⟩
    simpa using use.symm

theorem Pending.move {w : ℕ} (p : Pending r R A B M) (use : Replay.move r w = some z) :
    ∃ d e, 2 ≤ d ∧ 2 ≤ e ∧ d+e < R ∧
      Produces r.face z.face d e R M (z.value-r.value) ∧
      Pending z (R-d-e) (A-d) (B-e) (fun i => M (d+i)) := by
  obtain ⟨i,j,t,side,g,v,li,ui,lj,uj,opt,rfl⟩ := decoded use
  obtain ⟨d,a,da,x,xs⟩ := p.left.split i
  obtain ⟨e,b,eb,y,ys⟩ := p.right.split j
  have l : 0 < (r.a.take i).length := by rw [List.length_take]; omega
  have u : 0 < (r.b.take j).length := by rw [List.length_take]; omega
  have := x.sizes.lower
  have := y.sizes.lower
  have := x.minimum
  have := y.minimum
  have := xs.len
  have := ys.len
  have := p.room
  have q := orient x y l u p.face (by omega) opt
  refine ⟨d,e,by omega,by omega,by omega,?_,?_,?_,?_,by omega⟩
  · simpa only [add_sub_cancel_left] using q
  · obtain ⟨_,_,h⟩ := q
    exact h.ends.2
  · rw [show A-d=a by omega]
    exact xs
  rw [show B-e=b by omega,show (fun i => M (d+(R-d-e-i))) =
    (fun i => M (R-(e+i))) by funext i; rw [show d+(R-d-e-i)=R-(e+i) by omega]]
  exact ys

end SquareFold.Drawing
