module

public import SquareFold.SiteTransfer

/-! Unconditional simultaneous insertion witness for any word,
request and direction. The witness uses the score convention with
floor two, as required by the product estimates. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units

variable {w : Word} {b : Board w} {s t : Finset ℤ}

theorem Frame.routing (f : Frame s t b.n b.hit) : Routing b s t where
  moved p i j move pos := by
    let h := Cuts.destination (heads s) (reflect (-1) (heads t)) p
    have d := transfer f i j move
    obtain ⟨l,r⟩ := f.anchors h p
    have a := l.earlier f
    have c := r.earlier f.swap
    exact ⟨_,_,rectangle f pos a c (fun _ _ u v => d.src.moved f move u v (d.length f)),
      f.volume_eq _ _ _,fun _ m _ => d.ahead f m⟩
  kept k p i keep pos := by
    obtain ⟨l,r⟩ := f.anchors k p
    refine ⟨_,_,rectangle f pos l r (fun _ _ u v => i.retained f keep u v),
      f.volume_eq _ _ _,⟨fun _ u => leave f i.hx u,fun _ v => leave f.swap i.hy v⟩,?_⟩
    intro q a
    have j := a.curr
    exact ⟨fun _ u => arrive f i.hx j.hx u ((f.left_order k).go _ i.hx _ j.hx a.lt),
      fun _ v => arrive f.swap i.hy j.hy v
        ((f.right_order k).go _ i.hy _ j.hy (i.follows j f a.lt))⟩

theorem placements (w : Word) (c : ℕ) (rev : Bool) :
    Drawing.Placed c rev (arms w c).1 (arms w c).2 :=
  (Frame.routing (b := board rev (selected w c)) (selected_frame w c rev)).placed

theorem simultaneous (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, let r := arms w c
                  ∀ m, runPrice rev r.1 r.2 (score c f) m :=
  Drawing.common_fold c _ _ _ (placements w c rev)

end SquareFold.Sites

namespace SquareFold
open SquareHP SquareFold.Units

theorem hasPlacements (w : Word) (c : ℕ) : HasPlacements w c := Sites.placements w c _

theorem insertion_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, let r := arms w c
                  ∀ m, runPrice (preferred r.1 r.2) r.1 r.2 (score c f) m :=
  insertion_exists (hasPlacements w c)

end SquareFold
