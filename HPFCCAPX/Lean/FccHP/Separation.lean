module

public import FccHP.Pass

/-! Exact signed separation along any two concurrent passes. No
restriction on other passes or intervening turns is needed. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}

namespace Channel
variable (g : f.Channel L R T v n h P)
include g

theorem step_delta (lt : s < h)
    (u : f.Seat v P s n x i) (t : f.Seat v P s n y j)
    {x' y' : Idx w} (u' : f.Seat v P (s+1) n x' i') (t' : f.Seat v P (s+1) n y' j')
    (one : L.Connects x (P s).tag x' (P (s+1)).tag.flip)
    (two : L.Connects y (P s).tag y' (P (s+1)).tag.flip) :
    j'-i' = j-i := by
  obtain ⟨_,e,_,c⟩ := g.step s lt
  rw [e] at one two
  have := c.rigid u.bound t.bound u'.bound t'.bound
    ((at_indices u.site u'.site).mpr one) ((at_indices t.site t'.site).mpr two)
  omega

theorem separation (top : r ≤ h) (pa : L.Pass (fun z => (P z).tag) l r A)
    (pb : L.Pass (fun z => (P z).tag) l r B)
    (la : f.Located v P l r n A) (lb : f.Located v P l r n B)
    (lo : l ≤ s) (hi : s ≤ r)
    (p : f.Seat v P l n (A l) i) (q' : f.Seat v P l n (B l) j)
    (u : f.Seat v P s n (A s) i') (t : f.Seat v P s n (B s) j') :
    j'-i' = j-i := by
  induction s, lo using Nat.le_induction generalizing i' j' with
  | base => rw [g.same u p,g.same t q']
  | succ s low ih =>
    obtain ⟨_,u₀⟩ := la _ low (by omega)
    obtain ⟨_,t₀⟩ := lb _ low (by omega)
    exact (g.step_delta (by omega) u₀ t₀ u t (pa.step _ low hi) (pb.step _ low hi)).trans
      (ih (by omega) u₀ t₀)

end Channel
end FccHP.Fold
