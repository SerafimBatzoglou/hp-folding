module

public import SquareFold.LaneShape

/-! Construct the masks for three-block projections with one shift
per field. No unchecked count can change a neighboring mask. -/
@[expose] public section
namespace SquareFold.Lane
variable {n m x d t u : ℕ}

structure Runs where
  head : ℕ
  offset : ℕ
  len : ℕ
  whole : ℕ

namespace Runs

variable {q : Runs} {w : Window} {c : Choices}

def trial (q : Runs) (n m d t : ℕ) (w : Window) (c : Choices) :=
  if fits n 6 q.head && fits n 6 q.offset && fits n 6 q.len && fits n 6 q.whole then
    let z := power n q.head - ones n
    let a := roll n (power n q.len - ones n) q.offset
    c.trial n d t (q.whole+(broadcast n (2*m)-w.k)) (z ||| a ||| roll n w.x q.whole)
  else 0

theorem low (h : fits n 6 x) :
    Bounded n (power n x - ones n) (fun i => 2^(read x i)-1) (2^63) := by
  have p := Bounded.six h
  exact ⟨(lengths h).minus (one_view n) (fun j _ => Nat.two_pow_pos _),
    fun j l => (Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (p.bound j l))⟩

theorem proves (b : w.Good n m) (hd : d ≤ 128) (ht : 2 ≤ t) (hT : t ≤ T)
    (hu : u<n) (h : on (q.trial n m d t w c) u) :
    Covered t (read q.whole u + (2*m-read w.k u))
      (triple (read q.head u) (read q.offset u) (read q.len u) (read q.whole u) (read w.x u)) := by
  simp only [trial] at h
  split at h
  · rename_i good
    simp only [Bool.and_eq_true] at good
    obtain ⟨⟨⟨i,j⟩,l⟩,k⟩ := good
    have a := Bounded.six k
    have z := ((low i).view.bor ((low l).move (Bounded.six j))).bor (b.suffix.move a)
    have e := Choices.proves hd ht hT hu h
    rw [(a.plus b.rest).view.get hu,z.get hu] at e
    exact e
  exact (off_zero h).elim

end Runs

namespace Edge
variable {s : Edge}

def runs (s : Edge) (n : ℕ) : Runs :=
  let o := ones n
  let f := s.right n
  let p := s.j+o+s.z
  let q := s.l+o+s.z
  ⟨mux n f (s.j+o) o,mux n f p (s.l+o),mux n f s.i s.z,mux n f (p+s.i) (q+s.r)⟩

theorem Good.solve (p : s.Good n m) (hm : 0 < m) (hd : d ≤ 128)
    (ht : 2 ≤ t) (hT : t ≤ T) (hu : u<n) (sh : Conditions s m u)
    (ok : on ((s.runs n).trial n m d t s.w s.paths) u) : Reach m t (s.src u) (s.dst u) := by
  have hit := Runs.proves p.w hd ht hT hu ok
  have o := Bounded.one n
  have x := p.j.plus o
  have y := p.l.plus o
  have f := p.right_ok
  simp only [runs] at hit
  rw [(mux_ok f ((x.plus p.z).plus p.i).view ((y.plus p.z).plus p.r).view).get hu,
    (mux_ok f x.view o.view).get hu,(mux_ok f (x.plus p.z).view y.view).get hu,
    (mux_ok f p.i.view p.z.view).get hu] at hit
  have lo := p.w.positive u hu
  have hi := p.w.size u hu
  apply (Reach.seed hm lo hi sh.count sh.alt).next
  apply reach_triple hm lo hi sh.sum sh.count sh.first sh.next sh.pos
  simp only [isRight,decide_eq_true_eq] at hit
  split at hit
  · exact .inl ⟨by assumption,hit⟩
  exact .inr ⟨sh.overlap.resolve_left (by assumption),hit⟩

def test (s : Edge) (n m d t a b : ℕ) :=
  s.check n m && align n (s.source n) (s.finish n) a b &&
    everyBit n (s.skip n m ||| (s.shape n m &&& (s.runs n).trial n m d t s.w s.paths))

theorem proves {a b : ℕ} (hm : 0<m) (sm : 2*m ≤ 56) (hd : d ≤ 128)
    (ht : 2 ≤ t) (hT : t ≤ T) (ok : s.test n m d t a b) : Range m t a b := by
  simp only [test,Bool.and_eq_true] at ok
  obtain ⟨⟨cg,link⟩,all⟩ := ok
  have q := good sm cg
  apply align_ok q.src_ok q.dst_ok link
  intro l hl
  rcases on_or.mp (everyBit.get all hl) with h|h
  · exact q.skip_ok hl h
  obtain ⟨sh,path⟩ := on_and.mp h
  exact q.solve hm hd ht hT hl (q.shape_ok hl sh) path

end Edge
end SquareFold.Lane
