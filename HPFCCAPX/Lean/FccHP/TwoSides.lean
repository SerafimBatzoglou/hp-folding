module

public import FccHP.CompareBits

/-! The two-neighbor bound follows from the whole channel. The
outer strands are indexed by packet occurrence, not by bit value. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {x y X Y v d p z : Site} {a b : Tag q} {i j t : ℤ}
  {A B C D E I J : Idx w} {l r m : ℕ}
  {U V W : ℕ → Idx w} {P : ℕ → f.Post L R T} {s : ℕ}

open Seven
variable {O : Type} {S : ℕ → Idx w → Prop} {F : O → ℕ → Idx w → Prop}

def NextTo (f : Fold w) (v : Site) (P : ℕ → f.Post L R T) (h : ℕ)
    (S V : ℕ → Idx w → Prop) :=
  ∃ s, s < h ∧ (f.Touch v P S V s ∨ f.Touch v P V S s)

theorem Packet.next_visible (g : f.Packet L R T v n h P)
    (central : L.Strand (fun z => (P z).tag) h S) (start : S 0 (P 0).i)
    {V : ℕ → Idx w → Prop} (next : f.NextTo v P h S V) :
    f.Visible v P h V := by
  obtain ⟨_,lt,touch⟩ := next
  exact g.neighbor central start lt touch

theorem Packet.two (g : f.Packet L R T v n h P)
    (central : L.Strand (fun z => (P z).tag) h S) (start : S 0 (P 0).i)
    (outer : ∀ x, L.Strand (fun z => (P z).tag) h (F x))
    (separate : ∀ x, Apart h S (F x)) (diff : ∀ x y, x ≠ y → Apart h (F x) (F y)) :
    AtMostTwo (fun x => f.NextTo v P h S (F x)) := by
  intro x y z nx ny nz
  obtain ⟨s,lt,tx⟩ := nx
  obtain ⟨a,la,ty⟩ := ny
  obtain ⟨b,lb,tz⟩ := nz
  have u := g.tracks central (Visible.origin (by omega) start)
  have X := g.tracks (outer x) (g.neighbor central start lt tx)
  have Y := g.tracks (outer y) (g.neighbor central start la ty)
  have Z := g.tracks (outer z) (g.neighbor central start lb tz)
  by_contra fail
  have xy := diff x y (fun e => fail (.inl e))
  have xz := diff x z (fun e => fail (.inr (.inl e)))
  have yz := diff y z (fun e => fail (.inr (.inr e)))
  rcases tx with tx|tx <;> rcases ty with ty|ty
  · exact g.path.one_right u X Y (separate x) (separate y) xy lt la tx ty
  · rcases tz with tz|tz
    · exact g.path.one_right u X Z (separate x) (separate z) xz lt lb tx tz
    · exact g.path.one_left u Y Z (separate y) (separate z) yz la lb ty tz
  · rcases tz with tz|tz
    · exact g.path.one_right u Y Z (separate y) (separate z) yz la lb ty tz
    · exact g.path.one_left u X Z (separate x) (separate z) xz lt lb tx tz
  · exact g.path.one_left u X Y (separate x) (separate y) xy lt la tx ty

end FccHP.Fold
