module

public import SquareFold.Schedule
public import SquareFold.Hook
public import SquareFold.Partners

/-! Constructors for priced steps. A transition may always forget
output rays. The search may not claim a ray it has not cleared. -/
@[expose] public section
namespace SquareFold.Rung

variable {d e h x n R : ℤ} {F G F' G' I J I' J' : Prop}
variable {M : ℤ → Prop} {r : Rays} {k : ℕ}

def Lane.weaken (p : Lane d h x F G) (fi : F → F') (go : G' → G) : Lane d h x F' G' where
  path := p.path
  up := p.up
  span := p.span
  start := p.start
  finish := p.finish
  unique := p.unique
  step := p.step
  band := p.band
  bottom i l u eq := ⟨fi (p.bottom i l u eq).1,(p.bottom i l u eq).2⟩
  top i l u eq := ⟨fun g => (p.top i l u eq).1 (go g),(p.top i l u eq).2⟩

def Layer.weaken (p : Layer d e h x F I G J)
    (fi : F → F') (ii : I → I') (go : G' → G) (jo : J' → J) :
    Layer d e h x F' I' G' J' where
  left := p.left.weaken fi go
  right := p.right.weaken ii jo
  apart := p.apart

namespace Segment

/-- Package a physical drawing and its proved price, retaining exactly
the incoming and outgoing mask selected by the algorithm. -/
def pack (p : Layer d e h x F I G J) (input output : Rays)
    (fi : F → input.left) (ii : I → input.right)
    (go : output.left → G) (jo : output.right → J)
    (room : d+e < R) (par : d%2=e%2) (earn : p.Pays n R M k) :
    Segment n R M input k :=
  ⟨d,e,h,x,output,p.weaken fi ii go jo,room,par,by
    obtain ⟨s,cs,ps⟩ := earn
    refine ⟨s,cs,?_⟩
    intro z hz
    have a := ps z hz
    exact ⟨a.fst,a.snd,a.new,a.h₁,a.h₂,a.inner,a.outer,a.adj⟩⟩

def evenLink (r : Rays) [Decidable r.left] [Decidable r.right]
    (hd : 2 ≤ d) (he : 2 ≤ e) (ed : d%2=0) (ee : e%2=0)
    (room : d+e < R) (outer : R < n) (l : M d) (u : M (R-e)) :
    Segment n R M r (Layer.point (R-d-e)) :=
  let p := pair (link d hd ed r.left) (link e he ee r.right)
  pack p r ⟨r.left ∨ d=2,r.right ∨ e=2⟩ id id id id room (ed.trans ee.symm)
    (p.basic room outer l u)

def longLink (r : Rays) (hh : 3 ≤ h) (hd : h ≤ d) (he : h ≤ e)
    (ed : d%2=h%2) (ee : e%2=h%2)
    (room : d+e < R) (outer : R < n) (l : M d) (u : M (R-e)) :
    Segment n R M r (Layer.point (R-d-e)) :=
  let p := pair (tall d h hh hd ed) (tall e h hh he ee)
  pack p r clear False.elim False.elim id id room (ed.trans ee.symm)
    (p.basic room outer l u)

def switched (r : Rays) (hd : 1 ≤ d) (he : 1 ≤ e) (ed : d%2=1) (ee : e%2=1)
    (fl : 1 < d → r.left) (fr : 1 < e → r.right)
    (room : d+e < R) (outer : R < n) (a : M 0) (b : M R) (l : M d) (u : M (R-e)) :
    Segment n R M r (Layer.point d + Layer.point e + Layer.point (R-d-e)) :=
  let p := pair (short d hd ed) (short e he ee)
  pack p r ⟨d=1,e=1⟩ fl fr id id room (ed.trans ee.symm)
    (p.pays_switch room outer a b l u)

def rightward (r : Rays) (hd : 2 ≤ d) (he : 2 ≤ e) (ed : d%2=0) (ee : e%2=0)
    (fl : 2 < d → r.left) (fr : r.right)
    (room : d+e < R) (outer : R < n) (b : M R) (l : M d) (u : M (R-e)) :
    Segment n R M r (1+Layer.point (R-d-e)) :=
  let p := slideRight d e hd he ed ee
  pack p r ⟨False,e=2⟩ fl (fun _ => fr) id id room (ed.trans ee.symm)
    (p.pays_right room outer hd he b l u)

def leftward (r : Rays) (hd : 2 ≤ d) (he : 2 ≤ e) (ed : d%2=0) (ee : e%2=0)
    (fl : r.left) (fr : 2 < e → r.right)
    (room : d+e < R) (outer : R < n) (a : M 0) (l : M d) (u : M (R-e)) :
    Segment n R M r (1+Layer.point (R-d-e)) :=
  let p := slideLeft d e hd he ed ee
  pack p r ⟨d=2,False⟩ (fun _ => fl) fr id id room (ed.trans ee.symm)
    (p.pays_left room outer hd he a l u)

variable {a b c f v : ℤ}

def hookLeft (r : Rays) (openL : r.left)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (oa : a%2=1) (ob : b%2=1)
    (he : 4 ≤ e) (ee : e%2=0) (room : a+b+e < R) (outer : R < n)
    (l : M 0) (mid : M a) (fin : M (a+b)) (opp : M (R-e)) :
    Segment n R M r (1+Layer.point (R-(a+b)-e)) :=
  let p := pair (hook a b ha hb oa ob) (tall e 4 (by omega) he (by omega))
  pack p r clear (fun _ => openL) False.elim id id room (by omega)
    (p.pays_hook_left room outer ha (by omega) (hook_point a b ha hb oa ob) l mid fin opp)

def hookRight (r : Rays) (openR : r.right)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (oa : a%2=1) (ob : b%2=1)
    (hd : 4 ≤ d) (ed : d%2=0) (room : d+(a+b) < R) (outer : R < n)
    (u : M R) (mid : M (R-a)) (fin : M (R-(a+b))) (opp : M d) :
    Segment n R M r (1+Layer.point (R-d-(a+b))) :=
  let p := pair (tall d 4 (by omega) hd (by omega)) (hook a b ha hb oa ob)
  pack p r clear False.elim (fun _ => openR) id id room (by omega)
    (p.pays_hook_right room outer ha (by omega) (hook_point a b ha hb oa ob) u mid opp fin)

def hooks (r : Rays) (openL : r.left) (openR : r.right)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (oa : a%2=1) (ob : b%2=1)
    (hc : 3 ≤ c) (hf : 3 ≤ f) (oc : c%2=1) (of' : f%2=1)
    (room : a+b+(c+f) < R) (outer : R < n)
    (l : M 0) (u : M R) (l' : M a) (u' : M (R-c)) (fin : M (a+b)) (opp : M (R-(c+f))) :
    Segment n R M r (3+Layer.point (R-(a+b)-(c+f))) :=
  let p := pair (hook a b ha hb oa ob) (hook c f hc hf oc of')
  pack p r clear (fun _ => openL) (fun _ => openR) id id room (by omega)
    (p.pays_hooks room outer ha (by omega) hc (by omega)
      (hook_point a b ha hb oa ob) (hook_point c f hc hf oc of') l u l' u' fin opp)

def extraRight (r : Rays) [Decidable r.right]
    (hd : 2 ≤ d) (he : 2 ≤ e) (par : d%2=e%2)
    (ok : e%2=1 ∨ e=2 ∨ r.right ∨ 4 ≤ d)
    (hv : 2 ≤ v) (ev : v%2=0) (room : d+2+(e+v) < R) (outer : R < n)
    (l : M (d+2)) (u : M (R-e)) (u' : M (R-(e+v))) :
    Segment n R M r (1+Layer.point (R-(d+2)-(e+v))) :=
  let p := (prepare d e r.right hd he par ok).2
  pack (p.partners hv ev) r ⟨False,v=2⟩ False.elim id id id room (by omega)
    (p.pays_partners hv ev room outer l u u')

def extraLeft (r : Rays) [Decidable r.left]
    (hd : 2 ≤ d) (he : 2 ≤ e) (par : d%2=e%2)
    (ok : e%2=1 ∨ e=2 ∨ r.left ∨ 4 ≤ d)
    (hv : 2 ≤ v) (ev : v%2=0) (room : e+v+(d+2) < R) (outer : R < n)
    (l : M e) (l' : M (e+v)) (u : M (R-(d+2))) :
    Segment n R M r (1+Layer.point (R-(e+v)-(d+2))) :=
  let p := (prepare d e r.left hd he par ok).2
  pack (p.partnersRev hv ev) r ⟨v=2,False⟩ id False.elim id id room (by omega)
    (p.pays_partnersRev hv ev room outer u l l')

end Segment
end SquareFold.Rung
