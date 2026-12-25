module

public import HP3D.Path

/-! Stacking retains contacts and adds the two run budgets. -/
@[expose] public section
namespace HP3D
open FccHP

def hits (w : Word) (a : Path) : ℕ :=
  ∑ i ∈ hs w, ((hs w).filter fun j =>
    i.val+1 < j.val ∧ Adj (point a i.val) (point a j.val)).card

variable {u v : Word} {a b : Path}

theorem walk_hits (p : Route a) (h : a.length = u.length) :
    (p.walk h).score = hits u a := rfl

def first (u v : Word) : Segment u (u ++ v) := Segment.middle [] u v

def second (u v : Word) : Segment v (u ++ v) where
  ix i := ⟨u.length+i.val,by simp⟩
  start := u.length
  index _ := rfl
  letters i := by simp [List.getElem_append_right]

theorem separate (u v : Word) :
    Disjoint (first u v).region (second u v).region := by
  apply Finset.disjoint_left.mpr
  intro i h k
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨l,_,e⟩ := Finset.mem_image.mp k
  have t := congrArg Fin.val e
  rw [Segment.index, Segment.index] at t
  change u.length + l.val = 0 + j.val at t
  omega

theorem shifted_hits (f : Fold u) (d : Site) (e : ∀ i, f.pos i = d + point a i.val) :
    f.score = hits u a := by
  simp only [Fold.score,hits,e,Adj,add_sub_add_left_eq_sub]

theorem join_hits (ha : a.length = u.length) (hb : b.length = v.length)
    (p : Route (a ++ b)) :
    hits u a + hits v b ≤ hits (u ++ v) (a ++ b) := by
  let f : Fold (u ++ v) := p.walk (by simp [ha,hb])
  have l : ((first u v).cut f).score = hits u a := by
    apply shifted_hits _ 0
    intro i
    change point (a ++ b) (0 + i.val) = _
    rw [Nat.zero_add,zero_add,point_left _ _ _ (by omega)]
  have r : ((second u v).cut f).score = hits v b := by
    apply shifted_hits _ a.sum
    intro i
    change point (a ++ b) (u.length + i.val) = _
    rw [← ha, point_right]
  exact (l ▸ r ▸ ((first u v).score_add (second u v) f (separate u v)) :
    hits u a + hits v b ≤ f.score)

def up : Site := (0,1,1)

theorem vertical (n : ℕ) : Bridge (List.replicate n up) := by
  induction n with
  | zero => exact Bridge.empty
  | succ n ih =>
    have base : Bridge [up] := by
      constructor
      · constructor
        · simp only [List.mem_singleton, forall_eq]
          decide
        · intro i hi j hj _
          simp at hi hj
          omega
      · intro i hi
        simp at hi
        have : i = 0 := by omega
        subst i
        decide
    rw [List.replicate_succ]
    exact base.append ih

abbrev Run := ℕ × Site

def expand (s : List Run) : Path := s.flatMap fun r => List.replicate r.1 r.2

def Short (k : ℕ) (p : Path) := ∃ s : List Run, s.length ≤ k ∧ expand s = p

theorem Short.append {k l : ℕ} (p : Short k a) (q : Short l b) : Short (k+l) (a ++ b) := by
  obtain ⟨s,m,rfl⟩ := p
  obtain ⟨t,n,rfl⟩ := q
  exact ⟨s ++ t, by rw [List.length_append]; omega, by simp [expand]⟩

theorem Short.mono {k l : ℕ} (p : Short k a) (h : k ≤ l) : Short l a := by
  obtain ⟨s,m,rfl⟩ := p
  exact ⟨s,le_trans m h,rfl⟩

theorem short_vertical (n : ℕ) : Short 1 (List.replicate n up) :=
  ⟨[(n,up)],le_rfl,by simp [expand]⟩

structure Fits (w : Word) (k : ℕ) (a : Path) : Prop where
  span : a.length = w.length
  route : Bridge a
  short : Short k a

theorem Fits.append {k l : ℕ} (p : Fits u k a) (q : Fits v l b) :
    Fits (u ++ v) (k+l) (a ++ b) :=
  ⟨by simp [p.span,q.span],p.route.append q.route,p.short.append q.short⟩

theorem Fits.score_add {k l : ℕ} (p : Fits u k a) (q : Fits v l b) :
    hits u a + hits v b ≤ hits (u ++ v) (a ++ b) :=
  join_hits p.span q.span (p.append q).route.toRoute

end HP3D
