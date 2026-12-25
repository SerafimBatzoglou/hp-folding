module

public import CubicHP.Rim

/-! Separated outlets on a common cube. The signed face and first
tangent distinguish the regions reserved for different outlets. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

structure Outlet (B : ℤ) where
  f : Face
  u : ℤ
  v : ℤ
  lane : -B < u ∧ u < B
  tail : -B < v ∧ v+1 < B

namespace Outlet

variable {B R : ℤ} (a : Outlet B)

def tip := a.f.atLevel B a.u a.v
def head (R : ℤ) := a.f.atLevel R a.u a.v
def bend (R : ℤ) := a.f.atLevel R a.u (a.v+1)

def zone : Set Cell :=
  {x | a.f.Dominant x ∧ x a.f.b = a.u ∧ (Inside B x → x = a.tip)}

def Apart (a b : Outlet B) := a.f = b.f → a.u ≠ b.u

theorem Apart.symm {a b : Outlet B} (h : a.Apart b) : b.Apart a :=
  fun e => (h e.symm).symm

theorem Apart.separate {a b : Outlet B} (h : a.Apart b) {x : Cell}
    (p : x ∈ a.zone) (q : x ∈ b.zone) : False := by
  have e := p.1.unique q.1
  exact h e (p.2.1.symm.trans (by rw [e]; exact q.2.1))

include a in
theorem positive : 0 < B := by have := a.lane; omega

theorem zone_rim {x : Cell} (h : x ∈ a.zone) (R : ℤ) : x ∉ Rim R := h.1.not_rim _

theorem in_zone {t v : ℤ} (ht : B ≤ t) (hv : -t < v ∧ v < t) (e : t = B → v = a.v) :
    a.f.atLevel t a.u v ∈ a.zone := by
  have := a.lane
  refine ⟨a.f.dominant (by omega) hv,a.f.at_b ..,fun h => ?_⟩
  have q : t = B := le_antisymm (le_of_not_gt fun g => a.f.outside t a.u v g h) ht
  rw [e q,q]
  rfl

def rise (R : ℤ) : Set Cell := {x | ∃ t, B ≤ t ∧ t ≤ R ∧ x = a.f.atLevel t a.u a.v}

def cross (R : ℤ) : Set Cell :=
  {x | ∃ v, a.v+1 ≤ v ∧ v < R ∧ x = a.f.atLevel R a.u v}

def rails (R : ℤ) := a.f.strip R a.u a.v

theorem rise_zone (R : ℤ) : a.rise R ⊆ a.zone := by
  rintro _ ⟨t,h,_,rfl⟩
  have := a.tail
  exact a.in_zone h (by omega) (fun _ => rfl)

theorem cross_zone (h : B < R) : a.cross R ⊆ a.zone := by
  rintro _ ⟨v,p,q,rfl⟩
  have := a.tail
  exact a.in_zone h.le (by omega) (by omega)

theorem rails_zone (h : B < R) : a.rails R ⊆ a.zone := by
  have := a.tail
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) <;>
    exact a.in_zone (t := R+i) (by omega) (by omega) (by omega)

theorem rise_inside (R : ℤ) : a.rise R ⊆ cube R := by
  rintro _ ⟨t,p,q,rfl⟩
  have := a.tail
  have := a.lane
  exact mem_cube.mpr (a.f.level_inside (by omega) (by omega) (by omega))

theorem cross_inside (h : B < R) : a.cross R ⊆ cube R := by
  rintro _ ⟨v,p,q,rfl⟩
  have := a.tail
  have := a.lane
  exact mem_cube.mpr (a.f.level_inside (by omega) (by omega) (by omega))

theorem climb (h : B < R) : Reach (a.rise R) a.tip (a.head R) :=
  Reach.line (fun t => a.f.atLevel t a.u a.v) (fun _ => a.f.step_level ..)
    h.le (fun t p q => ⟨t,p,q,rfl⟩)

theorem turn (h : B < R) : Reach (a.rise R ∪ a.cross R) a.tip (a.bend R) := by
  have := a.tail
  exact ((a.climb h).mono Set.subset_union_left).trans
    (.one (a.f.step_cross ..) (.inl ⟨R,h.le,le_rfl,rfl⟩) (.inr ⟨a.v+1,le_rfl,by omega,rfl⟩))

theorem to_corner (h : B < R) : Reach (a.cross R ∪ Rim R) (a.bend R) (fun _ => R) := by
  have := a.tail
  have := a.lane
  refine (Reach.line (fun v => a.f.atLevel R a.u v) (fun _ => a.f.step_cross ..)
    (by omega : a.v+1 ≤ R) ?_).trans ((a.f.corner (by omega)).mono Set.subset_union_right)
  intro v p q
  rcases q.eq_or_lt with rfl|l
  · exact .inr (a.f.edge_b (by omega))
  exact .inl ⟨v,p,l,rfl⟩

end Outlet
end CubicHP.Ratio.Grid
