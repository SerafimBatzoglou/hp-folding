module

public import SquareFold.LaneAlign

/-! Each internal boundary identifies both its key interval and
the exact numbers of ones and zeros that have been forced. -/
@[expose] public section
namespace SquareFold.Lane

structure Edge where
  w : Window
  h : ℕ
  a : ℕ
  b : ℕ
  j : ℕ
  r : ℕ
  l : ℕ
  i : ℕ
  d : ℕ
  e : ℕ
  z : ℕ
  paths : Choices

namespace Edge
variable {s : Edge} {n m t : ℕ}

def check (s : Edge) (n m : ℕ) :=
  s.w.check n m && fits n 5 s.a && fits n 5 s.b && fits n 5 s.j && fits n 5 s.r &&
  fits n 5 s.l && fits n 5 s.i && fits n 5 s.d && fits n 5 s.e && fits n 5 s.z

structure Good (s : Edge) (n m : ℕ) : Prop where
  w : s.w.Good n m
  a : Bounded n s.a (read s.a) 31
  b : Bounded n s.b (read s.b) 31
  j : Bounded n s.j (read s.j) 31
  r : Bounded n s.r (read s.r) 31
  l : Bounded n s.l (read s.l) 31
  i : Bounded n s.i (read s.i) 31
  d : Bounded n s.d (read s.d) 31
  e : Bounded n s.e (read s.e) 31
  z : Bounded n s.z (read s.z) 31

theorem good (sm : 2*m ≤ 56) (ok : s.check n m) : s.Good n m := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨w,a⟩,b⟩,j⟩,r⟩,l⟩,i⟩,d⟩,e⟩,z⟩ := ok
  exact ⟨Window.good sm w,.five a,.five b,.five j,.five r,.five l,.five i,.five d,.five e,.five z⟩

def source (s : Edge) (n : ℕ) : Mark :=
  let f := nonzero n s.j &&& nonzero n s.r
  ⟨s.w.start n,keep f s.w.k,keep f s.j,keep f s.r⟩

def finish (s : Edge) (n : ℕ) : Mark :=
  let f := nonzero n s.d
  ⟨mux n f (s.w.start n) (s.w.stop n),keep f s.w.k,keep f s.d,keep f s.e⟩

def src (s : Edge) (l : ℕ) :=
  entry (read s.w.k l) (read s.w.x l) (read s.j l) (read s.r l)
def dst (s : Edge) (l : ℕ) :=
  leave (read s.w.k l) (read s.w.x l) (read s.d l) (read s.e l)

theorem Good.src_ok (p : s.Good n m) : Columns n (s.source n) s.src := by
  have f := p.j.narrow.active.band p.r.narrow.active
  refine ⟨p.w.lowerView.view.map ?_,(keep_ok f p.w.width.view).map ?_,
    (keep_ok f p.j.view).map ?_,(keep_ok f p.r.view).map ?_⟩
  all_goals
    intro l _
    by_cases hr : read s.r l = 0 <;> by_cases hj : read s.j l = 0 <;>
      simp [src,entry,enter,plain,Window.lo,hr,hj]

theorem Good.dst_ok (p : s.Good n m) : Columns n (s.finish n) s.dst := by
  have f := p.d.narrow.active
  refine ⟨(mux_ok f p.w.lowerView.view p.w.upperView).map ?_,
    (keep_ok f p.w.width.view).map ?_,(keep_ok f p.d.view).map ?_,(keep_ok f p.e.view).map ?_⟩
  all_goals
    intro l _
    by_cases h : read s.d l = 0 <;>
      simp [dst,leave,plain,Window.lo,Window.hi,h]

def skip (s : Edge) (n m : ℕ) :=
  s.w.skips n m s.h &&& ((nonzero n s.j ||| nonzero n s.d) ^^^ ones n)

theorem Good.skip_ok (p : s.Good n m) {l : ℕ} (hl : l < n) (h : on (s.skip n m) l) :
    Reach m t (s.src l) (s.dst l) := by
  rw [skip,on_and,invert hl,on_or,p.j.nz hl,p.d.nz hl] at h
  have j : read s.j l = 0 := by tauto
  have d : read s.d l = 0 := by tauto
  simp only [src,entry,enter,dst,leave,j,d,↓reduceIte,ite_self]
  exact (p.w.skip hl h.1).reach

end Edge
end SquareFold.Lane
