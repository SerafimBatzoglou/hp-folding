module

public import SquareFold.LaneRotate

/-! Two packed suborders. The supplied p and q are the initial
run lengths of the second alternative, including the reserved rank.
They are validated through two sum equations. -/
@[expose] public section
namespace SquareFold.Lane

variable {n x y u v m : ℕ} {f g : ℕ → ℕ}

namespace Bounded

theorem five (h : fits n 5 x) : Bounded n x (read x) 31 :=
  let a := fit_fields (by decide) h
  ⟨a.1,fun i b => Nat.le_of_lt_succ (a.2 i b)⟩

theorem move (p : Bounded n x f u) (q : Bounded n y g v)
    (a : u < 2^64 := by decide) (b : v < 64 := by decide) :
    View n (roll n x y) (fun i => f i <<< g i) :=
  roll_ok p.view q.view (fun j h => (p.bound j h).trans_lt a)
    (fun j h => (q.bound j h).trans_lt b)

theorem run (p : Bounded n x f 31) :
    Bounded n (power n x - ones n) (fun i => 2^(f i)-1) (2^31) := by
  have a := (one n).move p
  simp only [Nat.shiftLeft_eq,Nat.one_mul] at a
  exact ⟨a.minus (one_view n) (fun j _ => Nat.two_pow_pos _),
    fun j h => (Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (p.bound j h))⟩

end Bounded

structure Pair where
  i : ℕ
  j : ℕ
  p : ℕ
  q : ℕ
  first : Choices
  second : Choices

namespace Pair
variable {r : Pair} {w : Window} {l d t : ℕ}

def left (r : Pair) (w : Window) (n : ℕ) :=
  let y := roll n (power n r.j - ones n) (r.i+ones n)
  (ones n ||| y) ||| roll n w.x (r.i+r.j+ones n)

def right (r : Pair) (w : Window) (n : ℕ) :=
  (power n r.p - ones n) ||| roll n w.x (r.p+r.q)

def check (r : Pair) (n : ℕ) :=
  fits n 5 r.i && fits n 5 r.j && fits n 5 r.p && fits n 5 r.q

structure Good (r : Pair) (n : ℕ) : Prop where
  i : Bounded n r.i (read r.i) 31
  j : Bounded n r.j (read r.j) 31
  p : Bounded n r.p (read r.p) 31
  q : Bounded n r.q (read r.q) 31

theorem good (h : r.check n) : r.Good n := by
  simp only [check,Bool.and_eq_true] at h
  exact ⟨.five h.1.1.1,.five h.1.1.2,.five h.1.2,.five h.2⟩

theorem Good.left_ok (a : r.Good n) (b : w.Good n m) :
    View n (r.left w n) (fun l => leftKey (read r.i l) (read r.j l) (read w.x l)) :=
  let z := Bounded.one n
  (z.view.bor (a.j.run.move (a.i.plus z))).bor
    (b.suffix.move ((a.i.plus a.j).plus z))

theorem Good.right_ok (a : r.Good n) (b : w.Good n m) :
    View n (r.right w n) (fun l => rightKey (read r.p l) (read r.q l) (read w.x l)) :=
  a.p.run.view.bor (b.suffix.move (a.p.plus a.q))

def shape (r : Pair) (w : Window) (n m : ℕ) :=
  let z := ones n
  same n (r.p+r.j+weights n w.x 56) (broadcast n m+z) &&&
    same n (r.p+r.j+(r.q+r.i)) (w.k+z+z) &&&
    gt n r.p z &&& nonzero n r.q &&& nonzero n (r.i+r.j)

theorem Good.shape_ok (a : r.Good n) (b : w.Good n m) (hl : l < n)
    (h : on (r.shape w n m) l) :
    ∃ u v, u+v+1 = read w.k l ∧ v+1+weight (2*m-read w.k l) (read w.x l) = m ∧
      read r.i l ≤ u ∧ read r.j l ≤ v ∧ 2 ≤ read r.i l+read r.j l+1+(2*m-read w.k l) ∧
      read r.p l = v-read r.j l+1+1 ∧ read r.q l = u-read r.i l+1 := by
  have z := Bounded.one n
  have t := Bounded.const n (show m ≤ 28 by have := b.small; omega)
  have f := a.p.plus a.j
  simp only [shape,on_and,(f.plus b.count).same_iff (t.plus z) hl,
    (f.plus (a.q.plus a.i)).same_iff ((b.width.plus z).plus z) hl,
    a.p.gt_iff z hl,a.q.nz hl,(a.i.plus a.j).nz hl] at h
  exact ⟨read r.q l+read r.i l-1,read r.p l+read r.j l-2,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

def solves (r : Pair) (w : Window) (n m d t : ℕ) :=
  let tailSize := broadcast n (2*m)-w.k
  let x := r.i+r.j+ones n+tailSize
  let y := r.p+r.q+tailSize
  r.shape w n m &&& r.first.trial n d t x (r.left w n) &&&
    ((nonzero n r.i ^^^ ones n) ||| (nonzero n r.j ^^^ ones n) |||
      r.second.trial n d t y (r.right w n))

theorem Good.solve (a : r.Good n) (b : w.Good n m) (hm : 0 < m)
    (hd : d ≤ 128) (ht : 2 ≤ t) (hT : t ≤ T) (hl : l < n)
    (h : on (r.solves w n m d t) l) : Range m t (w.lo l) (w.hi l) := by
  simp only [solves,on_and,on_or,invert hl,a.i.nz hl,a.j.nz hl,not_not] at h
  obtain ⟨⟨sh,first⟩,other⟩ := h
  obtain ⟨u,v,c,e,ai,bj,sz,hp,hq⟩ := a.shape_ok b hl sh
  apply Range.project hm (b.positive l hl) (b.size l hl) c e ai bj sz
  · have ok := Choices.proves hd ht hT hl first
    rw [(((a.i.plus a.j).plus (Bounded.one n)).plus b.rest).view.get hl,
      (a.left_ok b).get hl] at ok
    exact ok
  intro pi pj
  have ok := Choices.proves hd ht hT hl (other.resolve_left (by omega))
  rw [((a.p.plus a.q).plus b.rest).view.get hl,(a.right_ok b).get hl,hp,hq] at ok
  exact ok

end Pair

structure Sheet where
  w : Window
  h : ℕ
  pair : Pair

namespace Sheet
variable {r : Sheet} {l d t a b : ℕ}

def test (r : Sheet) (n m d t a b : ℕ) :=
  r.w.check n m && chain n (r.w.start n) (r.w.stop n) a b &&
    r.pair.check n && everyBit n (r.w.skips n m r.h ||| r.pair.solves r.w n m d t)

theorem proves (hm : 0 < m) (sm : 2*m ≤ 56) (hd : d ≤ 128)
    (ht : 2 ≤ t) (hT : t ≤ T) (ok : r.test n m d t a b) : Range m t a b := by
  simp only [test,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨cw,c⟩,cr⟩,rows⟩ := ok
  have w := Window.good sm cw
  have p := Pair.good cr
  apply Range.chain_ok w.lowerView.view w.upperView c
  intro i hi
  rcases on_or.mp (everyBit.get rows hi) with h | h
  · exact w.skip hi h
  exact p.solve w hm hd ht hT hi h

end Sheet
end SquareFold.Lane
