module

public import HP3D.DepthSchedule

/-! Connect ordered rows of arbitrary words in distinct planes. The shared donor set is the union of all row bases. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads Sweep
noncomputable section

def planes {n : ℕ} (w : ℕ) (f : Bool) (I : Finset (Fin n)) : Set Cell :=
  {x | ∃ i ∈ I, x ∈ lane w (Sweep.level f i.val)}

structure Flight {n : ℕ} (w P : ℕ) (f : Bool) (u : Fin n → Gaps)
    (tip : Fin n → Bool → Tip) (A : Fin n → Finset Site) (m v : Fin n → ℕ) : Prop where
  edge : ∀ i r, (tip i r).edge=Pads.boundary (w+2) r
  atLevel : ∀ i r, (tip i r).z=Sweep.level f i.val
  ends : ∀ i r, 0 ≤ (tip i r).x ∧ (tip i r).x < ((w+2:ℕ):ℤ)
  short : ∀ i r, (tip i r).cost+n+4 ≤ P
  one : ∀ i, Chain (u i) (lane w (Sweep.level f i.val)) (tip i (dir n f i))
    (tip i (!(dir n f i))) (m i) (A i) (univ.biUnion A) (v i)

variable {n B P w : ℕ} {f : Bool} {b : Gaps} {u : Fin n → Gaps}
  {tip : Fin n → Bool → Tip} {A : Fin n → Finset Site} {m v : Fin n → ℕ}

namespace Flight
variable (h : Flight w P f u tip A m v)
include h

theorem near {i j : Fin n} (e : j.val=i.val+1) :
    (tip i (!(dir n f i))).Close (tip j (dir n f j)) := by
  left
  rw [h.edge,h.edge,h.atLevel,h.atLevel]
  unfold dir
  rw [e,step]
  exact ⟨rfl,step_level ..⟩

theorem route (g : Schedule u B P b)
    (d : ℕ) (i : Fin n) (e : i.val+1+d=n) :
    ∃ (x t y : Gaps) (j : Fin n) (k : ℕ), b=x++t++y ∧ i.val*B+P ≤ x.length ∧
      P ≤ y.length+1 ∧ j.val+1=n ∧ k+9 = ∑ a ∈ Ici i, (m a+9) ∧
      Chain t (planes w f (Ici i)) (tip i (dir n f i)) (tip j (!(dir n f j)))
        k ((Ici i).biUnion A) (univ.biUnion A) (∑ a ∈ Ici i, v a) := by
  induction d generalizing i with
  | zero =>
    obtain ⟨x,y,r,l,z⟩ := g.place i
    rw [add_zero] at e
    have q := g.size
    rw [r,List.length_append,List.length_append] at q
    rw [e] at z
    have t : Ici i = {i} := by ext j; rw [mem_Ici,mem_singleton]; omega
    refine ⟨x,_,y,i,m i,r,l,by omega,e,by simp [t],?_⟩
    simpa [t,planes] using h.one i
  | succ d ih =>
    let j : Fin n := ⟨i.val+1,by omega⟩
    have a : j.val=i.val+1 := rfl
    obtain ⟨x,t,y,k,l,r,c,q,e',cost,o⟩ := ih j (by omega)
    obtain ⟨p,z,r',b₀,b₁⟩ := g.place i
    rw [List.append_assoc] at r
    rw [a] at c
    have ins : Ici i=insert i (Ici j) := by ext b; rw [mem_Ici,mem_insert,mem_Ici]; omega
    have ne : i ∉ Ici j := by rw [mem_Ici]; omega
    rcases List.append_eq_append_iff.mp (r'.symm.trans r) with ⟨w',y',_⟩|⟨w',y',_⟩
    · rw [y',List.length_append,List.length_append] at c
      have k₀ := h.short i (!(dir n f i))
      have k₁ := h.short j (dir n f j)
      have k₂ := span_le w'
      refine ⟨p,u i++w'++t,y,k,m i+9+l,?_,b₀,q,e',?_,?_⟩
      · rw [r,y']; simp
      · rw [ins,sum_insert ne,← cost]; omega
      have sep : Disjoint (lane w (Sweep.level f i.val)) (planes w f (Ici j)) := by
        apply Set.disjoint_left.mpr
        rintro x ⟨_,_,_,l⟩ ⟨b,r,_,_,_,l'⟩
        have := Fin.ext (level_inj f (l.symm.trans l'))
        exact ne (this.symm ▸ r)
      have eq : planes w f (insert i (Ici j)) =
          lane w (Sweep.level f i.val) ∪ planes w f (Ici j) := by ext; simp [planes]
      rw [ins,eq,biUnion_insert,sum_insert ne]
      exact (h.one i).connect o sep w' (h.near a) (by omega)
    have j' := congrArg List.length y'
    rw [List.length_append,List.length_append] at j'
    have := h.short i false
    omega

end Flight
end

end HP3D.Profile.Runs.Depth
