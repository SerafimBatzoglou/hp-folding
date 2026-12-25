module

public import CubicHP.Interior

/-! Width comparison on finite stretches of physical triple levels.
    All observations in the track are made on the given fold. -/
@[expose] public section
namespace CubicHP

def back (x n : Site) := x + -n + -n

theorem back_back (x n : Site) : back (back x n) (-n) = x := by unfold back; abel

theorem back_slide (x n t : Site) : back (x+t) n = back x n+t := by unfold back; abel

theorem across_slide (x n t : Site) (q : ℕ) :
    acrossGate (x+t) n q = acrossGate x n q + t := by
  induction q generalizing x with
  | zero => exact hop_slide ..
  | succ q ih => rw [acrossGate,acrossGate,hop_slide,add_right_comm _ t n,ih]

theorem across_one_back (x n : Site) : acrossGate (acrossGate x n 1) (-n) 1 = x := by
  simp only [acrossGate,hop]
  abel

theorem Across.flip {n t : Site} (h : Across n t) : Across n (-t) :=
  ⟨dir_neg h.unit,fun e => h.opp (by rw [← e,neg_neg]),fun e => h.ne (neg_injective e)⟩

namespace Fold
variable {w : Word} {f : Fold w} {n t x y z u v : Site} {k j : ℕ} {l r : List ℕ}

/-- A width with sufficient margin to propagate one step sideways. -/
structure Wall (f : Fold w) (x n : Site) (k : ℕ) : Prop where
  width : f.Width x n k
  clean : f.Clean (5*k+9) x

theorem Wall.shift (p : f.Wall x n k) (s : Syntax w) (a : Across n t) :
    f.Width (x+t) n k := p.width.shift s p.clean a

/-- From outward terminal to outward terminal, skipping the arrival triple. -/
def onward (x n : Site) (k : ℕ) := back (acrossGate x n k) (-n)

theorem onward_slide (x n t : Site) (q : ℕ) :
    onward (x+t) n q = onward x n q + t := by rw [onward,onward,across_slide,back_slide]

/-- The last argument is the outward terminal of the final triple. -/
inductive Track (f : Fold w) : Site → Site → List ℕ → Site → Prop
  | nil (x n : Site) : Track f x n [] x
  | cons {x n y : Site} {q : ℕ} {l : List ℕ} (obs : f.Wall x n q)
      (tail : Track f (onward x n q) n l y) : Track f x n (q::l) y

theorem Track.append (h : f.Track x n l y) (p : f.Track y n r z) :
    f.Track x n (l++r) z := by
  induction h with
  | nil => exact p
  | cons a _ ih => exact .cons a (ih p)

theorem Track.parallel (h : f.Track x n l y) (p : f.Track (x+t) n l z) :
    z = y+t := by
  induction h generalizing z with
  | nil => cases p; rfl
  | cons a _ ih =>
    cases p with
    | cons _ tail =>
      rw [onward_slide] at tail
      exact ih tail

/-- A plain stretch followed by a distinguished width. -/
def View (f : Fold w) (x n : Site) (l : List ℕ) (k : ℕ) :=
  ∃ y, f.Track x n l y ∧ f.Wall y n k

/-- A width-one endpoint in the first lane must occur strictly later
    than a width-two endpoint in a parallel lane with plain interior. -/
theorem View.later (s : Syntax w) (a : Across n t) (p : f.View x n l 1)
    (q : f.View (x+t) n r 2) (h : Plain r) : r.length < l.length := by
  obtain ⟨y,p,endp⟩ := p
  obtain ⟨z,q,endq⟩ := q
  induction p generalizing z r with
  | nil =>
    have w1 := endp.shift s a
    cases q with
    | nil => have := w1.unique endq.width; omega
    | cons hq _ =>
      have := w1.unique hq.width
      have := h _ (by simp only [List.mem_cons]; exact .inl rfl)
      omega
  | cons obs _ ih =>
    cases q with
    | nil => simp
    | @cons _ _ _ d ds hd tail =>
      have eq := (obs.shift s a).unique hd.width
      subst d
      rw [onward_slide] at tail
      exact Nat.succ_lt_succ (ih a (fun x hx => h x (List.mem_cons_of_mem _ hx)) endp z tail endq)

/-- A false turn seen from the black side has an outer two behind
    it and a second one ahead. The view from white is reversed. -/
structure Warning (f : Fold w) (x n : Site) (a b : ℕ) : Prop where
  here : f.Width x n 1
  views : ∃ l, Plain l ∧ f.View (back x n) (-n) l a ∧ f.View (onward x n 1) n l b

theorem Warning.incompatible (s : Syntax w) (a : Across n t) (p : f.Warning x n 2 1)
    (q : f.Warning (x+t) n 1 2) : False := by
  obtain ⟨l,hl,outp,inp⟩ := p.views
  obtain ⟨r,hr,outq,inq⟩ := q.views
  rw [onward_slide] at inq
  have d := inp.later s a inq hr
  rw [back_slide] at outq
  have e := outq.later s a.neg.flip (by rw [add_neg_cancel_right]; exact outp) hl
  omega

end Fold
end CubicHP
