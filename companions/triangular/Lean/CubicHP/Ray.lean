module

public import CubicHP.Motion

/-! Finite, partially observed stacks of double layers. A ray begins at
    the first site of a face with normal n, then looks inward along -n.
    Depth zero carries no information. In particular its width is allowed
    to be a placeholder for unseen layers, never a promised triple. -/
@[expose] public section
namespace CubicHP

def deeper (x n : Site) := hop (x + -n) (-n)

theorem hop_back (x n : Site) : hop (hop x n) (-n) = x := by
  unfold hop
  abel

theorem hop_slide (x n t : Site) : hop (x+t) n = hop x n + t := by
  unfold hop
  abel

theorem deeper_slide (x n t : Site) : deeper (x+t) n = deeper x n + t := by
  unfold deeper hop
  abel

theorem deeper_near (x : Site) {n : Site} (u : n ∈ dirs) :
    deeper x n ∈ box 5 x :=
  box_add (r := 1) (s := 4) (adj_box (adj_add (dir_neg u) x))
    (hop_step (x := x + -n) (dir_neg u))

namespace Fold
variable {w : Word} {f : Fold w} {x n t : Site} {r k j : ℕ}

inductive Ray (f : Fold w) : ℕ → Site → Site → ℕ → Prop
  | blind (x n : Site) (k : ℕ) : Ray f 0 x n k
  | triple {x n : Site} {j : ℕ} (h : f.Three x n) : Ray f (j+1) x n 0
  | double {x n : Site} {j k : ℕ} (h : f.Two x n) (rest : Ray f j (deeper x n) n k) :
      Ray f (j+1) x n (k+1)

theorem Ray.shorten (h : f.Ray (r+1) x n k) : f.Ray r x n k := by
  induction r generalizing x k with
  | zero => exact .blind ..
  | succ r ih =>
    cases h with
    | triple a => exact .triple a
    | double a b => exact .double a (ih b)

theorem Ray.shift (h : f.Ray r x n k) (s : Syntax w) (tr : Across n t)
    (cl : f.Clean (5*r) x) : f.Ray r (x+t) n k := by
  induction h with
  | blind => exact .blind ..
  | triple a => exact .triple (a.shift s cl.weaken tr)
  | @double x n j k a _ ih =>
    apply Ray.double (a.shift s cl.weaken tr)
    rw [deeper_slide]
    apply ih tr
    intro y hy
    exact cl y (box_mono (box_add (deeper_near x a.1.unit) hy) (by omega))

theorem Ray.triple_width (h : f.Ray (j+1) x n k) (a : f.Three x n) : k = 0 := by
  cases h with
  | triple => rfl
  | double d => exact (d.not_three a).elim

theorem Ray.double_width (h : f.Ray (j+1) x n k) (a : f.Two x n) :
    ∃ b, k = b+1 ∧ f.Ray j (deeper x n) n b := by
  cases h with
  | triple t => exact (a.not_three t).elim
  | double _ h => exact ⟨_,rfl,h⟩

theorem Face.next (a : f.Face x n) (s : Syntax w) (c : f.Ready 4 x) :
    f.Face (hop x n) (-n) := by
  obtain ⟨i,p,q,r,j,b,e,_⟩ := a.bridge s c
  subst x
  obtain ⟨v,g⟩ := gap_hop s b a c
  rw [← v]
  exact g

/-- Collect as many observations as requested, stopping if a triple
    intervenes. Every point inspected is within the stated margin. -/
theorem Face.ray (a : f.Face x n) (s : Syntax w) (c : f.Ready (5*r) x) :
    ∃ k, k ≤ r ∧ f.Ray r x n k := by
  induction r generalizing x with
  | zero => exact ⟨0,le_rfl,.blind ..⟩
  | succ r ih =>
    rcases a.slab s c.clean.weaken with d|q
    · have next : f.Face (deeper x n) n := by
        have b := d.2.next s (c.move (dir_neg a.unit))
        rw [neg_neg] at b
        exact b
      obtain ⟨k,le,h⟩ := ih next (c.near (deeper_near _ a.unit))
      exact ⟨k+1,by omega,.double d h⟩
    · exact ⟨0,by omega,.triple q⟩

theorem Ray.push (h : f.Ray (j+1) x n k) (d : f.Two (hop x n) (-n)) :
    f.Ray j (hop x n+n) n (k+1) := by
  cases j with
  | zero => exact .blind ..
  | succ j =>
    have a := d.reverse
    rw [neg_neg] at a
    apply Ray.double a
    rw [deeper, add_neg_cancel_right, hop_back]
    exact h.shorten.shorten

end Fold
end CubicHP
