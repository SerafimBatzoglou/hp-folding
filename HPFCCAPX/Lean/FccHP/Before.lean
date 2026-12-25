module

public import FccHP.Track

/-! Order of complete blocks follows from any two disjoint
representatives in order. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}
  {U V W : ℕ → Idx w → Prop}

def Apart {w : Word} (h : ℕ) (U V : ℕ → Idx w → Prop) :=
  ∀ s, s < h → ∀ x, U s x → V s x → False

theorem Apart.symm (e : Apart h U V) : Apart h V U :=
  fun s lt x v u => e s lt x u v

def Before (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (U V : ℕ → Idx w → Prop) (s : ℕ) :=
  ∀ i j, f.Occupies v P U s i → f.Occupies v P V s j → i < j

theorem Solid.interval (u : f.Solid v P U s b)
    (left : f.Occupies v P U s i) (right : f.Occupies v P U s j)
    (lo : i ≤ i') (hi : i' ≤ j) : f.Occupies v P U s i' := by
  obtain ⟨c,d,_,shape⟩ := u.shape
  have l := (shape _).mp left
  have r := (shape _).mp right
  apply (shape _).mpr
  unfold Small at *
  omega

theorem Solid.before (u : f.Solid v P U s b) (t : f.Solid v P V s m)
    (diff : ∀ x, U s x → V s x → False)
    (left : f.Occupies v P U s i) (right : f.Occupies v P V s j)
    (lt : i < j) : f.Before v P U V s := by
  have disjoint (k : ℤ) (a : f.Occupies v P U s k) (c : f.Occupies v P V s k) : False := by
    obtain ⟨x,mx,px⟩ := a
    obtain ⟨y,my,py⟩ := c
    rw [f.unique (py.trans px.symm)] at my
    exact diff _ mx my
  intro k l p q
  by_contra fail
  by_cases e : j ≤ k
  · exact disjoint j (u.interval left p lt.le e) right
  · exact disjoint k p (t.interval q right (by omega) (by omega))

structure Tracked (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (h n : ℕ) (U : ℕ → Idx w → Prop) : Prop where
  strand : L.Strand (fun z => (P z).tag) h U
  rows : ∀ s, s < h → f.Solid v P U s n

theorem Channel.tracked (g : f.Channel L R T v n h P) (entry : f.Entry L R T v n P)
    (strand : L.Strand (fun z => (P z).tag) h U)
    (lt : s < h) (room : b+9*h+4 ≤ n) (hit : f.Hits v P U s b) :
    f.Tracked v P h n U :=
  ⟨strand,fun a top => (g.track entry strand lt room hit a top).enlarge (by omega)⟩

theorem Tracked.crossing (u : f.Tracked v P h n U) (lt : s+1 < h) :
    ∃ x y i j, U s x ∧ U (s+1) y ∧ f.Seat v P s n x i ∧ f.Seat v P (s+1) n y j ∧
      L.Connects x (P s).tag y (P (s+1)).tag.flip := by
  obtain ⟨x,y,mx,my,step⟩ := u.strand.bridge s lt
  obtain ⟨_,a⟩ := (u.rows s (by omega)).covers x mx
  obtain ⟨_,b⟩ := (u.rows _ lt).covers y my
  exact ⟨x,y,_,_,mx,my,a,b,step⟩

end FccHP.Fold
