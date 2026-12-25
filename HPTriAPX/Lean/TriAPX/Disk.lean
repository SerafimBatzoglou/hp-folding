module
public import TriAPX.Stability

/-! The filled lattice region of a cycle. A site is enclosed when
it belongs to a finite set from which stepping out requires passing
through the boundary. This definition only uses lattice adjacency. -/
@[expose] public section
namespace TriAPX
open Finset

def Sealed (X A : Finset Site) : Prop :=
  ∀ z ∈ A, z ∉ X → ∀ t, Adj z t → t ∈ A

def Enclosed (X : Finset Site) (z : Site) : Prop :=
  ∃ A : Finset Site, z ∈ A ∧ Sealed X A

variable {X A : Finset Site} {z t : Site}

theorem Enclosed.border (hz : z ∈ X) : Enclosed X z := by
  refine ⟨{z},mem_singleton_self _,?_⟩
  intro v hv no
  obtain rfl := mem_singleton.mp hv
  exact (no hz).elim

theorem Enclosed.step (h : Enclosed X z) (off : z ∉ X) (a : Adj z t) :
    Enclosed X t := by
  obtain ⟨A,hz,closed⟩ := h
  exact ⟨A,closed z hz off t a,closed⟩

theorem Sealed.peak (s : Sealed X A) (ne : A.Nonempty)
    (u d : Site) (hd : d ∈ dirs) (p : 0 < proj u d) :
    ∃ v ∈ A, v ∈ X ∧ ∀ x ∈ A, proj u x ≤ proj u v := by
  obtain ⟨v,hv,best⟩ := exists_max_image A (proj u) ne
  refine ⟨v,hv,?_,best⟩
  by_contra out
  have a : Adj v (v+d) := by rw [Adj,add_sub_cancel_left]; exact hd
  have h := best _ (s v hv out _ a)
  rw [proj_add] at h
  omega

theorem Enclosed.support (h : Enclosed X z)
    (u d : Site) (hd : d ∈ dirs) (p : 0 < proj u d) :
    ∃ v ∈ X, proj u z ≤ proj u v := by
  obtain ⟨A,hz,s⟩ := h
  obtain ⟨v,_,hv,best⟩ := s.peak ⟨z,hz⟩ u d hd p
  exact ⟨v,hv,best z hz⟩

theorem Enclosed.in_hex (h : Enclosed X z) {B : Hex} (b : X ⊆ B.sites) :
    z ∈ B.sites := by
  rw [B.mem]
  have limit (u d : Site) (hd : d ∈ dirs) (p : 0 < proj u d) :
      ∃ v, axialBox B.a B.b B.c B.d B.l B.h v ∧ proj u z ≤ proj u v := by
    obtain ⟨v,hv,t⟩ := h.support u d hd p
    exact ⟨v,(B.mem).mp (b hv),t⟩
  obtain ⟨w₁,x₁,t₁⟩ := limit (1,0) (1,0) (by decide) (by decide)
  obtain ⟨w₂,x₂,t₂⟩ := limit (-1,0) (-1,0) (by decide) (by decide)
  obtain ⟨w₃,x₃,t₃⟩ := limit (0,1) (0,1) (by decide) (by decide)
  obtain ⟨w₄,x₄,t₄⟩ := limit (0,-1) (0,-1) (by decide) (by decide)
  obtain ⟨w₅,x₅,t₅⟩ := limit (1,-1) (1,0) (by decide) (by decide)
  obtain ⟨w₆,x₆,t₆⟩ := limit (-1,1) (-1,0) (by decide) (by decide)
  simp [axialBox,proj] at x₁ x₂ x₃ x₄ x₅ x₆ t₁ t₂ t₃ t₄ t₅ t₆ ⊢
  omega

namespace Circuit
variable (C : Circuit)

noncomputable def box : Hex := (Hex.exists_tight C.nonempty).choose

theorem tight : C.box.Tight C.rim := (Hex.exists_tight C.nonempty).choose_spec

noncomputable def disk : Finset Site := by
  classical
  exact C.box.sites.filter (Enclosed C.rim)

theorem mem_disk : z ∈ C.disk ↔ Enclosed C.rim z := by
  classical
  rw [disk,mem_filter]
  exact ⟨And.right,fun h => ⟨h.in_hex C.tight.cover,h⟩⟩

theorem rim_subset : C.rim ⊆ C.disk := fun _ hx => C.mem_disk.mpr (Enclosed.border hx)

theorem sealed : Sealed C.rim C.disk :=
  fun _ hz off _ a => C.mem_disk.mpr ((C.mem_disk.mp hz).step off a)

theorem enclosed : C.disk ⊆ C.box.sites := fun _ hz =>
  (C.mem_disk.mp hz).in_hex C.tight.cover

theorem dense {E R : ℤ} (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) : C.box.Dense C.disk E R :=
  ⟨C.tight.valid,C.enclosed,mass,(C.perimeter C.tight).trans per⟩

end Circuit
end TriAPX
