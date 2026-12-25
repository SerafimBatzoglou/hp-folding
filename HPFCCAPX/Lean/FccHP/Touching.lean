module

public import FccHP.Persistent

/-! Two different strands cannot take turns as a third strand's
immediate right neighbor. The same holds on the left. Only the
three strands being compared need to be tracked. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}
  {U V W : ℕ → Idx w → Prop}

def Touch (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (U V : ℕ → Idx w → Prop) (s : ℕ) :=
  ∃ i, f.Occupies v P U s i ∧ f.Occupies v P V s (i+1)

theorem Touch.before (touch : f.Touch v P U V s)
    (u : f.Solid v P U s b) (t : f.Solid v P V s m) (diff : ∀ x, U s x → V s x → False) :
    f.Before v P U V s := by
  obtain ⟨_,left,right⟩ := touch
  exact u.before t diff left right (by omega)

theorem Tracked.exists_pos (u : f.Tracked v P h n U) (lt : s < h) :
    ∃ i, f.Occupies v P U s i := by
  obtain ⟨c,_,_,shape⟩ := (u.rows s lt).shape
  exact ⟨c,(shape c).mpr (by unfold Small; omega)⟩

theorem Touch.no_between (touch : f.Touch v P U W s) (t : f.Tracked v P h n V)
    (lt : s < h) (left : f.Before v P U V s) (right : f.Before v P V W s) : False := by
  obtain ⟨i,low,high⟩ := touch
  obtain ⟨j,occ⟩ := t.exists_pos lt
  have := left _ _ low occ
  have := right _ _ occ high
  omega

theorem Tracked.compare (u : f.Tracked v P h n U) (t : f.Tracked v P h n V)
    (diff : Apart h U V) (lt : s < h) : f.Before v P U V s ∨ f.Before v P V U s := by
  obtain ⟨i,left⟩ := u.exists_pos lt
  obtain ⟨j,right⟩ := t.exists_pos lt
  rcases lt_trichotomy i j with e|e|e
  · exact .inl ((u.rows _ lt).before (t.rows _ lt) (diff _ lt) left right e)
  · subst j
    obtain ⟨x,mx,px⟩ := left
    obtain ⟨y,my,py⟩ := right
    rw [f.unique (py.trans px.symm)] at my
    exact (diff _ lt _ mx my).elim
  · exact .inr ((t.rows _ lt).before (u.rows _ lt) (diff.symm _ lt) right left e)

namespace Channel
variable (g : f.Channel L R T v n h P)
  (u : f.Tracked v P h n U) (t : f.Tracked v P h n V) (z : f.Tracked v P h n W)
  (uv : Apart h U V) (uw : Apart h U W) (vw : Apart h V W)
include g u t z uv uw vw

theorem one_right (lt : s < h) (top : a < h)
    (first : f.Touch v P U V s) (later : f.Touch v P U W a) : False := by
  have p := first.before (u.rows _ lt) (t.rows _ lt) (uv _ lt)
  have q' := later.before (u.rows _ top) (z.rows _ top) (uw _ top)
  rcases t.compare z vw lt with e|e
  · exact later.no_between t top (g.persists u t uv lt top p) (g.persists t z vw lt top e)
  · exact first.no_between z lt (g.persists u z uw top lt q') e

theorem one_left (lt : s < h) (top : a < h)
    (first : f.Touch v P V U s) (later : f.Touch v P W U a) : False := by
  have p := first.before (t.rows _ lt) (u.rows _ lt) (uv.symm _ lt)
  have q' := later.before (z.rows _ top) (u.rows _ top) (uw.symm _ top)
  rcases t.compare z vw lt with e|e
  · exact first.no_between z lt e (g.persists z u uw.symm top lt q')
  · exact later.no_between t top (g.persists z t vw.symm lt top e)
      (g.persists t u uv.symm lt top p)

end Channel
end FccHP.Fold
