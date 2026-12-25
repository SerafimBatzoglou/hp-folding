module

public import CubicHP.Index

/-! Actual gate widths. A complete observation includes the next triple.
    A single reflection need not have seen it. -/
@[expose] public section
namespace CubicHP.Fold
variable {w : Word} {f : Fold w} {x n z u t : Site} {a b k r d : ℕ}

theorem Ray.limit (h : f.Ray r x n k) (le : a ≤ r) : f.Ray a x n k := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih h.shorten

/-- If the left observation was complete, any other observation with
    enough depth must agree even if its own width parameter was unknown. -/
theorem Ray.fixed (p : f.Ray (a+1) x n a) (q : f.Ray r x n b) (le : a < r) : a = b := by
  induction a generalizing x b r with
  | zero =>
    cases p with
    | triple h => exact ((q.limit (show 1 ≤ r by omega)).triple_width h).symm
  | succ a ih =>
    cases p with
    | double h rest =>
      cases r with
      | zero => omega
      | succ r =>
        obtain ⟨j,rfl,q'⟩ := q.double_width h
        exact congrArg Nat.succ (ih rest q' (by omega))

structure Width (f : Fold w) (x n : Site) (k : ℕ) : Prop where
  start : f.Three x n
  ray : f.Ray (k+1) (hop x n) (-n) k

theorem Width.unique (p : f.Width x n a) (q : f.Width x n b) : a = b := by
  rcases le_total a b with h|h
  · exact p.ray.fixed q.ray (by omega)
  · exact (q.ray.fixed p.ray (by omega)).symm

theorem Width.shift (p : f.Width x n k) (s : Syntax w)
    (c : f.Clean (5*k+9) x) (tr : Across n t) : f.Width (x+t) n k := by
  refine ⟨p.start.shift s c.weaken tr,?_⟩
  rw [hop_slide]
  apply p.ray.shift s tr.neg
  exact fun _ hy => c _ (box_mono (box_add (hop_step p.start.1.unit) hy) (by omega))

theorem Width.next_triple (p : f.Width x n 0) : f.Three (hop x n) (-n) := by
  cases p.ray with
  | triple g => exact g

theorem Width.first_double (p : f.Width x n (k+1)) : f.Two (hop x n) (-n) := by
  cases p.ray with
  | double h => exact h

/-- Every passage with a positive exit sees the far triple in a sufficiently
    deep observation. This removes the possibly unobserved tail of a ray. -/
theorem observed {l : List ℤ} {endpt : ℤ} (start : f.Three x n)
    (p : f.Ray (d+1) (hop x n) (-n) k)
    (walk : Gate.Read k d l endpt) (e : Exits k endpt n u) (pos : 0 < endpt) :
    f.Width x n k ∧ u = n := by
  rcases e with ⟨e,_⟩|⟨e,rfl⟩
  · omega
  have bd := walk.parity
  exact ⟨⟨start,p.limit (by omega)⟩,rfl⟩

variable {i j : Idx w}

theorem width_zero (s : Syntax w) (h : Reading i 0 j)
    (start : f.Three (f.pos i) n) (c : f.Ready 10 (f.pos i)) :
    f.Width (f.pos i) n 0 ∧ f.pos j = hop (f.pos i) n := by
  obtain ⟨k,u,l,last,_,ray,motion,walk,e⟩ := read_of_word s h start c
  obtain ⟨rfl,_,rfl⟩ := Gate.zero walk
  refine ⟨(observed start ray walk e (by decide)).1,?_⟩
  have a : ∀ y v, f.Motion (f.pos i) n 0 y v → y = hop (f.pos i) n := by
    intro y v p
    cases p
    rfl
  exact a _ _ motion

theorem width_two (s : Syntax w) (h : Reading i 2 j)
    (start : f.Three (f.pos i) n) (c : f.Ready 30 (f.pos i)) :
    f.Width (f.pos i) n 2 ∧ f.Motion (f.pos i) n 2 (f.pos j) n := by
  obtain ⟨k,u,l,last,_,ray,motion,walk,e⟩ := read_of_word s h start c
  obtain ⟨rfl,_,rfl⟩ := Gate.two walk
  obtain ⟨q,rfl⟩ := observed start ray walk e (by decide)
  exact ⟨q,motion⟩

theorem width_four (s : Syntax w) (h : Reading i 4 j)
    (start : f.Three (f.pos i) n) (c : f.Ready 50 (f.pos i)) :
    (f.Width (f.pos i) n 2 ∨ f.Width (f.pos i) n 4) ∧
    f.Motion (f.pos i) n 4 (f.pos j) n := by
  obtain ⟨k,u,l,last,_,ray,motion,walk,e⟩ := read_of_word s h start c
  rcases Gate.four walk with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩
  · obtain ⟨q,rfl⟩ := observed start ray walk e (by decide)
    exact ⟨.inl q,motion⟩
  · obtain ⟨q,rfl⟩ := observed start ray walk e (by decide)
    exact ⟨.inr q,motion⟩

theorem width_one (s : Syntax w) (h : Reading i 1 j)
    (start : f.Three (f.pos i) n) (c : f.Ready 20 (f.pos i)) :
    f.Motion (f.pos i) n 1 (f.pos j) (-n) ∨
    (f.Width (f.pos i) n 1 ∧ f.Motion (f.pos i) n 1 (f.pos j) n) := by
  obtain ⟨k,u,l,last,_,ray,motion,walk,e⟩ := read_of_word s h start c
  rcases (Gate.one walk).2.2 with e0|⟨rfl,rfl⟩
  · rcases e with ⟨_,rfl⟩|⟨e,_⟩
    · exact .inl motion
    · omega
  · obtain ⟨q,rfl⟩ := observed start ray walk e (by decide)
    exact .inr ⟨q,motion⟩

end CubicHP.Fold
