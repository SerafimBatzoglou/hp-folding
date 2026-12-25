module
public import TriAPX.Diamond

/-! Every local maximum of an axial coordinate is global. Propagate
flat maxima by diamond closure, then expose one end of each plateau
in the same generic support direction. -/
@[expose] public section
namespace TriAPX
open Finset

def axes : Finset Site := {(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)}

theorem tilt : ∀ u ∈ axes, ∃ v ∈ normals, ∀ d ∈ dirs, 0 < proj v d → 0 ≤ proj u d := by
  decide +kernel

theorem rise : ∀ u ∈ axes, ∀ e ∈ dirs, ∀ d ∈ dirs,
    proj u e = 0 → 0 < proj u d → e+d ∈ dirs ∨ -e+d ∈ dirs := by
  decide +kernel

def Peak (X : Finset Site) (u x : Site) : Prop :=
  ∀ d ∈ link X x, proj u d ≤ 0

variable {X : Finset Site} {u x y e : Site}

theorem Peak.move (top : Peak X u x) (hu : u ∈ axes) (diamond : Diamond X)
    (hx : x ∈ X) (h : e ∈ link X x) (eq : proj u e = 0) : Peak X u (x+e) := by
  intro d hd
  obtain ⟨a,he⟩ := mem_link.mp h
  obtain ⟨b,hb⟩ := mem_link.mp hd
  by_contra bad
  have pos := lt_of_not_ge bad
  rcases rise u hu e a d b eq pos with k|k
  · have t := top (e+d) (mem_link.mpr ⟨k,by rwa [add_assoc] at hb⟩)
    rw [proj_add] at t
    omega
  have na : -e ∈ dirs := (show ∀ v ∈ dirs, -v ∈ dirs by decide +kernel) e a
  have g := diamond _ he (-e) na d b k (by simpa only [add_neg_cancel_right] using hx) hb
  rw [← add_assoc,add_neg_cancel_right] at g
  exact bad (top d (mem_link.mpr ⟨b,g⟩))

/-- Expose a generic normal on a plateau through a specified point. -/
theorem Peak.endPoint (top : Peak X u x) (hu : u ∈ axes) (diamond : Diamond X)
    (hx : x ∈ X) {v : Site} (hv : v ∈ normals)
    (side : ∀ d ∈ dirs, 0 < proj v d → 0 ≤ proj u d) :
    ∃ y ∈ X, proj u y = proj u x ∧ v ∈ supports (link X y) := by
  classical
  let S := X.filter fun z => proj u z = proj u x ∧ Peak X u z
  have hm : x ∈ S := mem_filter.mpr ⟨hx,rfl,top⟩
  obtain ⟨y,hy,high⟩ := exists_max_image S (proj v) ⟨_,hm⟩
  obtain ⟨h,eq,py⟩ := mem_filter.mp hy
  refine ⟨y,h,eq,mem_filter.mpr ⟨hv,?_⟩⟩
  intro d hd
  by_contra hn
  have he := le_antisymm (py d hd) (side d (link_sub _ _ hd) (lt_of_not_ge hn))
  have hy' : y+d ∈ S :=
    mem_filter.mpr ⟨(mem_link.mp hd).2, by rw [proj_add,he,add_zero,eq],
      py.move hu diamond h hd he⟩
  have := high _ hy'
  rw [proj_add] at this
  omega

theorem Sharp.global_max (s : Sharp X) (di : Diamond X) (hu : u ∈ axes)
    (hx : x ∈ X) (top : Peak X u x) : ∀ y ∈ X, proj u y ≤ proj u x := by
  obtain ⟨v,hv,side⟩ := tilt u hu
  obtain ⟨a,ha,ea,sa⟩ := top.endPoint hu di hx hv side
  obtain ⟨z,hz,mz⟩ := exists_max_image X (proj u) s.joined.ne
  have pz : Peak X u z := by
    intro d hd
    have := mz _ (mem_link.mp hd).2
    rw [proj_add] at this
    omega
  obtain ⟨b,hb,eb,sb⟩ := pz.endPoint hu di hz hv side
  obtain rfl := s.unique ha hb sa sb
  intro y hy
  exact (mz y hy).trans (eb.symm.trans ea).le

theorem missing_axis : ∀ D ∈ dirs.powerset,
    (∀ a ∈ D, ∀ b ∈ D, a+b ∈ dirs → a+b ∈ D) →
    ∀ d ∈ dirs, d ∉ D → ∃ u ∈ axes, 0 < proj u d ∧ ∀ v ∈ D, proj u v ≤ 0 := by
  decide +kernel

/-- Every missing unit neighbor violates a global bound of X. -/
theorem Sharp.expose (s : Sharp X) (di : Diamond X) (hx : x ∈ X)
    (he : e ∈ dirs) (out : x+e ∉ X) :
    ∃ u ∈ axes, (∀ y ∈ X, proj u y ≤ proj u x) ∧ 0 < proj u e := by
  have close : ∀ a ∈ link X x, ∀ b ∈ link X x, a+b ∈ dirs → a+b ∈ link X x := by
    intro a ha b hb h
    exact mem_link.mpr ⟨h,di x hx a (link_sub _ _ ha) b (link_sub _ _ hb) h
      (mem_link.mp ha).2 (mem_link.mp hb).2⟩
  obtain ⟨v,hv,pos,peak⟩ := missing_axis _ (mem_powerset.mpr (link_sub X x))
    close e he (fun h => out (mem_link.mp h).2)
  exact ⟨v,hv,s.global_max di hv hx peak,pos⟩

end TriAPX
