module

public import HP3D.StripMeter

/-! Turn an accepted pattern and a chosen final gap list into a move. The routine transition includes restored bonds and all certified crossing links. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Detour

namespace Panel

def ready (p : Panel) :=
  p.ok && decide (p.n ≤ 3) && (p.x != 3 || p.E.testBit p.start) &&
    (p.y != 3 || p.E.testBit p.finish)

def Connect (p q : Panel) (w : Gaps) (r : ℕ) :=
  ∀ z, Joint w p.y q.x (z+p.n) (p.more z) (q.more (z+p.n)) (2*r)

theorem back_at (p : Panel) (z : ℤ) (a : 0 < p.n) (g : p.y ≤ 16)
    (h : p.E.testBit p.finish) : site (pt p.y 0 (z+p.n-1)) ∈ p.more z := by
  apply mem_image.mpr
  refine ⟨_,at_mark.mpr h,?_⟩
  rw [atSite,← Frame.coord,finish,pin_point g,rise_pt,
    show z+((p.n-1:ℕ):ℤ)=z+p.n-1 by omega]

variable {p q : Panel} {w : Gaps} {r : ℕ}

theorem Connect.basic (a : p.ready) (b : q.ready) (c : Bend.allowed p.y q.x)
    (h : 0<w.length) (e : (p.y:ℤ)<q.x → 2 ≤ Lower.span w)
    (v : r ≤ p.across q + due w) : Connect p q w r := by
  intro z
  simp only [ready,ok,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at a b
  have j := Joint.basic (A:=p.more z) (B:=q.more (z+p.n)) (z:=z+p.n) c h e
    (by
      intro i
      have t : p.y=3 := by omega
      exact p.back_at z a.1.1.1.1.1.2 (by omega) (a.2.resolve_left (by simp [t])))
    (by
      intro i
      have t : q.x=3 := by omega
      exact q.front_at _ (by omega) (b.1.2.resolve_left (by simp [t])))
  have := p.across_le q z
  exact j.mono (Subset.refl _) (Subset.refl _) (by omega)

end Panel

variable {p q : Panel} {w a : Gaps} {n d u v : ℕ}

def issue (p : Panel) (n : ℕ) (a w : Gaps) (u v : ℕ) (e : 0<w.length)
    (h : ∀ z, Section a p.x p.y z p.n (p.more z) (125*n) (p.price+2*u)) : Move where
  a := a
  exit := w
  x := p.x
  y := p.y
  n := p.n
  more := p.more
  k := 125*n
  r := 2*(p.meter+u)
  toll := 2*v
  leaves := e
  path z := by
    obtain ⟨b,c,g,i,r,t⟩ := h z
    have := p.meter_le
    exact ⟨b,c,g,i,by omega,t⟩

def Grants.issueMove (h : Grants p n d) (g : Request n d a u)
    (e : 0<w.length) (v : ℕ) := issue p n a w u v e (h g)

theorem follows {k t b r : ℕ} {f s : Gaps} {i : Grants p n d} {j : Grants q k t}
    {g : Request n d a u} {h : Request k t f b} {e : 0<w.length} {c : 0<s.length}
    (l : p.Connect q w v) :
    (i.issueMove g e v).Next (j.issueMove h c r) := l

end Detour
end

end HP3D.Profile.Runs.Strip
