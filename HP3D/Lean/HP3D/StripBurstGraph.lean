module

public import HP3D.StripBurstLink

/-! A finite decreasing rank verifies shared continuations even when a reused path is much longer than the search stack. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst
open Train

abbrev Records := ℕ → Bool → Bool → Bool → Bool → Menu → Prop

def Child (A : Offers) (G : Records) (k : ℕ) (y z a b : Bool) (R : Menu) :=
  (∃ t, A [y,z,a,b] t ∧ ∀ i r, t i r → real y R [] i r) ∨
  ∃ j, j < k ∧ G j y z a b R

def Closed (A : Offers) (G : Records) :=
  ∀ k x y z a F, G k x y z a F →
    ∀ b, ∃ R, Supplies x y z F R ∧ Child A G k y z a b R

theorem Closed.cover {A : Offers} {G : Records} (p : Closed A G)
    {k Z n : ℕ} {x y z a past : Bool} {F R : Menu}
    (h : G k x y z a F) (l : k ≤ n)
    (v : ∀ w i r, real x F w i r → R w i r) :
    Train.Covers 384 Z (Affine.invoice 3).localCost A (n+1) past [x,y,z,a] R := by
  induction n generalizing k x y z a F R past with
  | zero =>
    choose H e t using p _ _ _ _ _ _ h
    refine .fork (fun b => real y (H b)) (fun b => (e b).step (a:=a) (b:=b) v) (fun b => ?_)
    rcases t b with ⟨u,d,g⟩|⟨j,m,_⟩
    · exact .stop d g
    omega
  | succ n ih =>
    choose H e t using p _ _ _ _ _ _ h
    refine .fork (fun b => real y (H b)) (fun b => (e b).step (a:=a) (b:=b) v) (fun b => ?_)
    rcases t b with ⟨u,d,g⟩|⟨j,m,d⟩
    · exact .stop d g
    exact ih d (by omega) (fun _ _ _ g => g)

def Beginnings (A : Offers) (G : Records) (n : ℕ) :=
  ∀ x y z a t, A [x,y,z,a] t →
    ∃ k F, k ≤ n ∧ G k x y z a F ∧ ∀ w i r, real x F w i r → Train.start t w i r

theorem sufficient {A : Offers} {G : Records} {B n : ℕ} (p : Closed A G)
    (q : Beginnings A G n)
    (e : ∀ w : Flags, w.length ≤ 4 → ∃ a, A w a ∧ ∀ i r, a i r → r ≤ B)
    (f : ∀ w a, A w a → ∃ b r, a (Bare.index b) r ∧ -(B:ℤ) ≤ r) :
    Affine.Paid 3 := by
  apply verified_pays
  apply Schedule.verified (M:=384) (K:=n+1) (Z:=n+1) (B:=B)
    (A:=A) (c:=(Affine.invoice 3).localCost)
  refine ⟨le_rfl,by decide,Affine.Invoice.local_charge rfl,e,f,?_⟩
  rintro (_|⟨x,t⟩) a h g
  · simp at h
  obtain ⟨y,z,b,rfl⟩ := four_tail (by simpa using h : t.length=3)
  obtain ⟨_,_,l,s,v⟩ := q x y z b a g
  exact p.cover s l v

end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
