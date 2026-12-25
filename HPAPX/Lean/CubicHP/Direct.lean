module

public import CubicHP.Width

/-! If the number of dimers equals the physical width, every dimer
    crosses and the chain stays in a single lane. -/
@[expose] public section
namespace CubicHP

theorem Gate.Trace.retreat {k q : ℕ} {x z : ℤ} {l : List ℤ} (p : Gate.Trace k x q l z) :
    x ≤ z+q := by
  induction p with
  | stop => simp
  | step _ d _ ih => unfold Gate.Step at d; omega

/-- Beginning at a departing triple face, move through k double layers
    along n to the entrance of the next triple. -/
def acrossGate (x n : Site) : ℕ → Site
  | 0 => hop x n
  | k+1 => acrossGate (hop x n+n) n k

namespace Fold
variable {w : Word} {f : Fold w} {x n z u : Site} {a d : ℕ}

/-- A returned trajectory must use at least one more dimer than the
    number of intervening double layers on the departing side. -/
theorem Motion.min_return (p : f.Motion x n d z u) (s : Syntax w)
    (cl : f.Clean (10*d+6) x) (left : f.Ray (d+1) x n a)
    {b : ℕ} (right : f.Ray (d+1) (hop x n) (-n) b) (reverse : u ≠ n) :
    a+1 ≤ d := by
  obtain ⟨_,last,walk,h⟩ := p.indices s cl left right
  rcases h with ⟨e,_⟩|⟨_,e⟩
  · have := walk.retreat
    omega
  · exact (reverse e).elim

theorem Motion.direct (p : f.Motion x n d z n) (s : Syntax w)
    (cl : f.Clean (10*d+6) x) (left : f.Ray (d+1) x n a)
    (right : f.Ray (d+1) (hop x n) (-n) d) :
    z = acrossGate x n d := by
  induction d generalizing x a with
  | zero => cases p; rfl
  | succ d ih =>
    cases p with
    | pass layer bond rest =>
      have hn : n ∈ dirs := by simpa using dir_neg layer.1.unit
      have e := box_add (hop_step (x := x) hn) (adj_box (adj_add hn (hop x n)))
      obtain ⟨k,eq,rem⟩ := right.double_width layer
      obtain rfl := Nat.succ.inj eq
      rw [deeper,neg_neg] at rem
      exact ih rest (fun y hy => cl y (box_mono (box_add e hy) (by omega)))
        (left.push layer) rem
    | turn layer side bond rest =>
      rename_i t
      have hn : n ∈ dirs := by simpa using dir_neg layer.1.unit
      have e := hop_step (x := x) hn
      have h := box_add e (adj_box (adj_add side.unit (hop x n)))
      have c : f.Clean (10*d+6) (hop x n+t) :=
        fun y hy => cl y (box_mono (box_add h hy) (by omega))
      have fwd := right.shorten.shift s side.neg
        (fun y hy => cl y (box_mono (box_add e hy) (by omega)))
      have back : f.Ray (d+1) (hop (hop x n+t) (-n)) (- -n) a := by
        rw [hop_slide,hop_back,neg_neg]
        exact left.shorten.shift s side cl.weaken
      have := rest.min_return s c fwd back (dir_ne_neg hn)
      omega

theorem Width.direct (p : f.Width x n d) (m : f.Motion x n d z n) (s : Syntax w)
    (cl : f.Clean (10*d+6) x) : z = acrossGate x n d :=
  m.direct s cl (.triple p.start) p.ray

theorem two_straight {i j : Idx w} (s : Syntax w) (h : Reading i 2 j)
    (start : f.Three (f.pos i) n) (c : f.Ready 30 (f.pos i)) :
    f.Width (f.pos i) n 2 ∧ f.pos j = acrossGate (f.pos i) n 2 ∧
    f.Three (f.pos j) (-n) := by
  obtain ⟨p,m⟩ := width_two s h start c
  exact ⟨p,p.direct m s c.clean.weaken,m.end_face⟩

theorem Motion.reflect_one (p : f.Motion x n 1 z (-n)) (hn : n ∈ dirs) :
    ∃ t, Across n t ∧ z = x+t := by
  cases p with
  | pass _ _ rest =>
    have same : ∀ y v, f.Motion y n 0 z v → n = v := by
      intro y v a
      cases a
      rfl
    exact (dir_ne_neg hn (same _ _ rest)).elim
  | turn layer side bond rest =>
    rename_i t
    have dest : ∀ y u v, f.Motion y u 0 v u → v = hop y u := by
      intro y u v a
      cases a
      rfl
    exact ⟨t,side,by rw [dest _ _ _ rest,hop_slide,hop_back]⟩

end Fold
end CubicHP
