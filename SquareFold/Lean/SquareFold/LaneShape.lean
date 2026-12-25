module

public import SquareFold.LaneMarks

/-! Arithmetic checks on the inputs and outputs of one implication. -/
@[expose] public section
namespace SquareFold.Lane
namespace Edge

variable {s : Edge} {n m u : ℕ}

def right (s : Edge) (n : ℕ) := same n (s.z+s.a) (s.r+s.l)

def isRight (s : Edge) (u : ℕ) :=
  decide (read s.z u + read s.a u = read s.r u + read s.l u)

theorem Good.right_ok (p : s.Good n m) : Flag n (s.right n) s.isRight := by
  have a := p.z.plus p.a
  have b := p.r.plus p.l
  have r : Narrow n ((s.z+s.a) ^^^ (s.r+s.l))
      (fun v => (read s.z v+read s.a v) ^^^ (read s.r v+read s.l v)) :=
    ⟨a.view.bxor b.view, fun j h =>
      Nat.xor_lt_two_pow (a.narrow.lim j h) (b.narrow.lim j h)⟩
  apply r.active.neg.view.map
  intro l hl
  have e := a.same_iff b hl
  rw [same,r.active.neg.iff_on hl] at e
  exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr (e.trans (iff_of_eq decide_eq_true_eq.symm)))

def shape (s : Edge) (n m : ℕ) :=
  let one := ones n
  let j := nonzero n s.j
  let r := nonzero n s.r
  let d := nonzero n s.d
  let l := nonzero n s.l
  let i := nonzero n s.i
  let start := (j ||| same n s.r s.a) &&& (r ||| same n s.j s.b)
  let last := (((l ^^^ one) &&& same n s.i s.b) ||| ((i ^^^ one) &&& same n s.l s.a))
  let step := l &&& i &&& same n (s.l+s.e) (s.a+one) &&& same n (s.i+s.d) (s.b+one)
  same n (s.a+s.b+one) s.w.k &&&
    same n (s.b+one+weights n s.w.x 56) (broadcast n m) &&&
    start &&& (((d ^^^ one) &&& last) ||| (d &&& step)) &&&
    nonzero n s.z &&& (s.right n ||| same n (s.z+s.b) (s.i+s.j))

structure Conditions (s : Edge) (m u : ℕ) : Prop where
  sum : read s.a u+read s.b u+1=read s.w.k u
  count : read s.b u+1+weight (2*m-read s.w.k u) (read s.w.x u)=m
  first : read s.j u=0 → read s.r u=read s.a u
  alt : read s.r u=0 → read s.j u=read s.b u
  next : (read s.d u=0 ∧ (read s.l u=0 ∧ read s.i u=read s.b u ∨
            read s.i u=0 ∧ read s.l u=read s.a u)) ∨
        (read s.d u≠0 ∧ 1≤read s.l u ∧ 1≤read s.i u ∧
           read s.l u+read s.e u=read s.a u+1 ∧ read s.i u+read s.d u=read s.b u+1)
  pos : 0 < read s.z u
  overlap : read s.z u+read s.a u=read s.r u+read s.l u ∨
            read s.z u+read s.b u=read s.i u+read s.j u

theorem Good.shape_ok (p : s.Good n m) (hu : u<n) (h : on (s.shape n m) u) :
    Conditions s m u := by
  have one := Bounded.one n
  have top := Bounded.const n (show m ≤ 28 by have := p.w.small; omega)
  simp only [shape,right,on_and,on_or,invert hu,p.j.nz hu,p.r.nz hu,p.d.nz hu,p.l.nz hu,
    p.i.nz hu,p.z.nz hu,not_not,p.r.same_iff p.a hu,p.j.same_iff p.b hu,p.i.same_iff p.b hu,
    p.l.same_iff p.a hu,(p.l.plus p.e).same_iff (p.a.plus one) hu,
    (p.i.plus p.d).same_iff (p.b.plus one) hu,((p.a.plus p.b).plus one).same_iff p.w.width hu,
    ((p.b.plus one).plus p.w.count).same_iff top hu,(p.z.plus p.a).same_iff (p.r.plus p.l) hu,
    (p.z.plus p.b).same_iff (p.i.plus p.j) hu] at h
  obtain ⟨⟨⟨⟨⟨sum,count⟩,⟨j,r⟩⟩,next⟩,pos⟩,overlap⟩ := h
  refine ⟨sum,count,fun e => j.resolve_left (not_not.mpr e),fun e => r.resolve_left (not_not.mpr e),
    ?_,Nat.pos_of_ne_zero pos,overlap⟩
  rcases next with endStep | ⟨d,⟨⟨l,i⟩,a⟩,b⟩
  · exact .inl endStep
  exact .inr ⟨d,Nat.pos_of_ne_zero l,Nat.pos_of_ne_zero i,a,b⟩

end Edge
end SquareFold.Lane
