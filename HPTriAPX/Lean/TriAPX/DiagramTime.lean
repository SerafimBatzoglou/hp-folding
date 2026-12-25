module
public import TriAPX.MaskTime

/-! Uniform tests of all matches within a diagram and of all diagrams
of a logarithmic length. No enumeration of arbitrary edge sets. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code
variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}
variable {a b : ∀ u, Mask (n u)}

theorem MatchTime.all (h : MatchTime k x a b) (p : U → (ℕ × ℕ) → Prop)
    (test : ∀ (W : Type) (f : W → U) (z : W → Tape) (i j : W → ℕ),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z i → Count (fun w => k (f w)) z j →
      Check (fun w => k (f w)) z (fun w => p (f w) (i w,j w))) :
    Check k x (fun u => ∀ e ∈ matchesOf (a u) (b u), p u e) := by
  have t := Check.interval h.len
    (fun u i => ∀ j ∈ range (n u), (i,j) ∈ matchesOf (a u) (b u) → p u (i,j)) (by
      intro W f z i src idx
      have e := h.pull src
      apply Check.interval e.len
        (fun w j => ((i w).val,j) ∈ matchesOf (a (f w)) (b (f w)) → p (f w) ((i w).val,j))
      intro V g y j t c
      have l := Pins.count_from idx t
      exact ((e.pull t).mem l c).imp (test V (f ∘ g) y _ _ (t.trans (src.pull g)) l c))
  apply t.iff
  intro u
  constructor
  · intro r d hd
    obtain ⟨l,s⟩ := members (match_mem _ _) hd
    exact r _ l _ s hd
  exact fun r _ _ _ _ s => r _ s

theorem MatchTime.fits (h : MatchTime k x a b) {v w : ∀ u, Tile (n u)}
    (c : Count k x (fun u => serial (v u))) (d : Count k x (fun u => serial (w u))) :
    Check k x (fun u => Fits (v u) (w u) (matchesOf (a u) (b u))) := by
  apply h.all (fun u e => Code.read (v u) e.1 = Code.read (w u) e.2)
  intro W f z i j src l r
  have t := Pins.count_from h.len src
  exact (Check.eq (readAt (t := fun s => v (f s)) t l (Pins.count_from c src))
    (readAt (t := fun s => w (f s)) t r (Pins.count_from d src))).iff fun _ => Fin.ext_iff.symm

theorem ShortLength.all (h : ShortLength k x n) (p : U → Pairs → Prop)
    (test : ∀ (W : Type) (f : W → U) (z : W → Tape) (l r : ∀ w, Mask (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      MatchTime (fun w => k (f w)) z l r →
      Check (fun w => k (f w)) z (fun w => p (f w) (matchesOf (l w) (r w)))) :
    Check k x (fun u => ∀ D ∈ diagrams (range (n u)), p u D) := by
  apply Check.iff _ (fun u => all_matches (n u) (p u))
  apply Check.all (fun u => lex 2 (n u)) (fun u l => ∀ r : Mask (n u), p u (matchesOf l r)) h.masks
  intro W f z l src idx
  have e := h.pull src
  apply Check.all (fun w => lex 2 (n (f w))) (fun w r => p (f w) (matchesOf (l w) r)) e.masks
  intro V g y r t j
  have d := Pins.count_from idx t
  exact test V (f ∘ g) y (fun s => l (g s)) r (t.trans (src.pull g)) ⟨(e.pull t).length,d,j⟩

theorem ShortLength.apart (h : ShortLength k x n) {v w : ∀ u, Tile (n u)}
    (c : Count k x (fun u => serial (v u))) (d : Count k x (fun u => serial (w u))) :
    Check k x (fun u => Apart (v u) (w u)) := by
  apply h.all (fun u D => Fits (v u) (w u) D → 64*D.card < n u)
  intro W f z l r src e
  exact (e.fits (v := fun s => v (f s)) (w := fun s => w (f s))
    (Pins.count_from c src) (Pins.count_from d src)).imp
      (Check.lt ((Count.const _ _ 64).mul e.size) e.len)

end TriAPX.Program
