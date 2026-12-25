module

public import CubicHP.TrackRibbonScore

/-! Turn a checked skeleton into a local drawing and a timed evaluator. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Ribbon
open Weave Elastic

variable {l : Trace} {k : ℕ} {hot : List ℕ} {E : List Edge} {s : Board}

def Pin (s : Board) (k : ℕ) (l : Trace) (i j : ℕ) :=
  s.time i = tick l j ∧ site k (shape l) j = Board.diag i

theorem verified (ok : check k (shape l) hot E) (r : Ready l) (h : s.OK) (free : Bool)
    (w : s.width = k) (d : s.duration = Elastic.width l)
    (pin : ∀ i, 0 < i → i < k → ∃ j, Pin s k l i j)
    (a : Hot s.H l hot) (v : s.charge ≤ E.length) : s.Draw free (paint k l) := by
  have pay := wins ok a v
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have b := good ok.1.1.1 r
  constructor
  · rw [d]; exact b.run
  · rw [w,d]
    intro i u
    obtain ⟨x,y,z,m⟩ := b.inside i u
    exact ⟨x,y,z,.inl (m.resolve_right fun q => Bool.false_ne_true q.1)⟩
  · intro i u
    by_cases x : i = 0
    · rw [x,h.first,first]; exact ok.1.1.2
    rcases u.eq_or_lt with g|g
    · rw [g]; change paint k l s.duration = _
      rw [d,last,w]
    obtain ⟨j,y,z⟩ := pin i (by omega) (by omega)
    rw [y,tick_site,z]
  rw [d]; exact pay

theorem two {p : ℕ} (ok : check 2 (shape l) hot E) (r : Ready l) (h : s.OK) (free : Bool)
    (w : s.width = 2) (d : s.duration = Elastic.width l) (pin : Pin s 2 l 1 p)
    (a : Hot s.H l hot) (v : s.charge ≤ E.length) : s.Draw free (paint 2 l) := by
  refine verified ok r h free w d ?_ a v
  intro i x y; rw [show i = 1 by omega]; exact ⟨p,pin⟩

theorem three {p q : ℕ} (ok : check 3 (shape l) hot E) (r : Ready l) (h : s.OK) (free : Bool)
    (w : s.width = 3) (d : s.duration = Elastic.width l)
    (one : Pin s 3 l 1 p) (two : Pin s 3 l 2 q)
    (a : Hot s.H l hot) (v : s.charge ≤ E.length) : s.Draw free (paint 3 l) := by
  refine verified ok r h free w d ?_ a v
  intro i x y
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
  · exact ⟨p,one⟩
  exact ⟨q,two⟩

theorem ready_cons {e : Arc} {h : ℕ} (a : e.kind = .fixed → h = 0) (b : Ready l) :
    Ready ((e,h)::l) := by
  intro f n z
  rcases List.mem_cons.mp z with eq|m
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact a
  exact b _ _ m

theorem ready_nil : Ready [] := by simp [Ready]

def heights : Trace → Bool
  | [] => true
  | (e,h)::t => (e.kind != .fixed || h == 0) && heights t

theorem heights_ready (p : heights l) : Ready l := by
  induction l with
  | nil => exact ready_nil
  | cons z t ih =>
    obtain ⟨e,h⟩ := z
    simp only [heights,Bool.and_eq_true] at p
    refine ready_cons ?_ (ih p.2)
    intro a
    simpa [a] using p.1

open Cost CubicHP.Machine.Stack
variable {U : Type} {x : U → Bits} {c : U → Trace} {h : U → ℕ}

def TimedTrace (k : ℕ) (x : U → Bits) (c : U → Trace) :=
  ∀ j : U → ℕ, Num x j → Location x (fun w => paint k (c w) (j w))

theorem timed_nil (k : ℕ) (x : U → Bits) : TimedTrace k x (fun _ => []) :=
  fun _ _ => .const x (Board.diag k)

theorem timed_cons (e : Arc) (a : Num x h) (b : TimedTrace k x c) :
    TimedTrace k x (fun w => (e,h w)::c w) := by
  intro j m
  have r := ((Num.lit _ 2).mul a).succ
  simp only [paint]
  exact (m.lt r).loc (a.arc m e) (b _ (m.sub r))

end CubicHP.Ratio.Slide.Ribbon
