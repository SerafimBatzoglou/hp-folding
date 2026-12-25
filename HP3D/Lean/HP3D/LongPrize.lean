module

public import HP3D.LongCrop

/-! A payment can use internal edges and links to any fixed donor set. Only the internal paid sites need position witnesses. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Long
open Grid Lower FccHP Tube

def Prize (τ : ℕ → Prop) (D : Finset Site) (s : Set Cell) (x y : Cell) (n k u : ℕ) :=
  ∃ (B : Finset Site) (v : Track), Trace s x y n v ∧ Simple v n ∧ Short k (steps v n) ∧
    2*u ≤ volume B + 2*links B D ∧ ∀ z ∈ B, ∃ i ≤ n, τ i ∧ site (v i) = z

def Within (τ : ℕ → Prop) (n i : ℕ) := 0 < i ∧ i < n ∧ τ i

variable {τ σ ρ : ℕ → Prop} {D : Finset Site} {s t : Set Cell} {x y z : Cell} {n m k l u w : ℕ}

theorem zero (D : Finset Site) (a : Wire s x y n k) :
    Prize (fun _ => False) D s x y n k 0 := by
  obtain ⟨v,h,g,e⟩ := a
  exact ⟨∅,v,h,g,e,Nat.zero_le _,by simp⟩

theorem Prize.mono (h : Prize τ D s x y n k u) (sub : s ⊆ t) (le : k ≤ l) (pay : w ≤ u)
    (mask : ∀ i ≤ n, τ i → σ i) : Prize σ D t x y n l w := by
  obtain ⟨B,v,a,b,c,d,e⟩ := h
  refine ⟨B,v,a.mono sub,b,c.mono le,(Nat.mul_le_mul_left _ pay).trans d,?_⟩
  intro z hz
  obtain ⟨i,g,f,j⟩ := e z hz
  exact ⟨i,g,mask i g f,j⟩

theorem Prize.flip (h : Prize τ D s x y n k u) (mask : ∀ i ≤ n, τ i → σ (n-i)) :
    Prize σ D s y x n k u := by
  obtain ⟨B,v,t,p,g,b,e⟩ := h
  refine ⟨B,_,t.reverse,?_,?_,b,?_⟩
  · intro i hi j hj h
    have := p _ (Nat.sub_le ..) _ (Nat.sub_le ..) h
    omega
  · rw [steps_back]
    exact g.retrace
  intro z hz
  obtain ⟨i,f,a,l⟩ := e z hz
  exact ⟨n-i,Nat.sub_le ..,mask i f a,by rwa [show n-(n-i)=i by omega]⟩

theorem Prize.add (a : Prize τ D s x y n k u) (b : Prize σ D t y z m l w)
    (join : ∀ d ∈ s, d ∈ t → d=y) (clean : ¬τ n ∨ ¬σ 0)
    (first : ∀ i ≤ n, τ i → ρ i) (last : ∀ j ≤ m, σ j → ρ (n+j)) :
    Prize ρ D (s∪t) x z (n+m) (k+l) (u+w) := by
  obtain ⟨B,v,p,q,r,f,c⟩ := a
  obtain ⟨C,o,j,g,d,h,e⟩ := b
  have eq := p.finish.trans j.start.symm
  refine ⟨B ∪ C,paste v n o,p.append j,q.append p j g join,?_,?_,?_⟩
  · rw [steps_paste eq]
    exact r.append d
  · have dis : Disjoint B C := by
      apply Finset.disjoint_left.mpr
      intro z hz a
      obtain ⟨i,b',t',rfl⟩ := c z hz
      obtain ⟨l',m',s',r'⟩ := e _ a
      have loc := join _ (p.inside i b') ((site_injective r') ▸ j.inside l' m')
      have i' := q i b' n le_rfl (loc.trans p.finish.symm)
      have e' := g l' m' 0 (by omega) ((site_injective r').trans (loc.trans j.start.symm))
      exact clean.elim (fun h => h (i' ▸ t')) (fun h => h (e' ▸ s'))
    rw [volume_union dis,links_union dis]
    omega
  intro z hz
  rcases Finset.mem_union.mp hz with h'|h'
  · obtain ⟨i,hi,r',u'⟩ := c z h'
    exact ⟨i,by omega,first _ hi r',by rwa [paste_left v _ o hi]⟩
  obtain ⟨i,hi,r',u'⟩ := e z h'
  exact ⟨n+i,by omega,last _ hi r',by rwa [paste_right eq]⟩

end Long

end HP3D.Profile.Runs.Returns
