module

public import HP3D.TubeClose

/-! A paid walk with arbitrary designated positions. Track the indices and the contact volume when pasting or reversing. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

def Painted (τ : ℕ → Prop) (s : Set Cell) (x y : Cell) (n k u : ℕ) :=
  ∃ (B : Finset Site) (v : Track), Trace s x y n v ∧ Simple v n ∧ Short k (steps v n) ∧
    2*u ≤ volume B ∧ ∀ z ∈ B, ∃ i ≤ n, τ i ∧ site (v i) = z

variable {τ σ : ℕ → Prop} {s t : Set Cell} {x y z : Cell} {n m k l u w : ℕ}

theorem blank (τ : ℕ → Prop) (a : Wire s x y n k) : Painted τ s x y n k 0 := by
  obtain ⟨v,h,g,e⟩ := a
  exact ⟨∅,v,h,g,e,Nat.zero_le _,by simp⟩

theorem Painted.mono (h : Painted τ s x y n k u) (sub : s ⊆ t) (le : k ≤ l) (pay : w ≤ u)
    (mask : ∀ i ≤ n, τ i → σ i) : Painted σ t x y n l w := by
  obtain ⟨B,v,a,b,c,d,e⟩ := h
  refine ⟨B,v,a.mono sub,b,c.mono le,(Nat.mul_le_mul_left _ pay).trans d,?_⟩
  intro z hz
  obtain ⟨i,g,f,j⟩ := e z hz
  exact ⟨i,g,mask i g f,j⟩

theorem Painted.flip (h : Painted τ s x y n k u) (mask : ∀ i ≤ n, τ i → σ (n-i)) :
    Painted σ s y x n k u := by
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

theorem Painted.append (a : Painted τ s x y n k u)
    (b : Painted (fun i => τ (n+i)) t y z m l w)
    (join : ∀ d ∈ s, d ∈ t → d=y) :
    Painted τ (s∪t) x z (n+m) (k+l) (u+w) := by
  obtain ⟨B,v,p,q,r,f,c⟩ := a
  obtain ⟨C,o,j,g,d,h,e⟩ := b
  have eq := p.finish.trans j.start.symm
  refine ⟨B ∪ C,paste v n o,p.append j,q.append p j g join,?_,?_,?_⟩
  · rw [steps_paste eq]
    exact r.append d
  · have inter : ∀ z ∈ B, z ∈ C → z=site y := by
      intro z hz a
      obtain ⟨i,b',_,rfl⟩ := c z hz
      obtain ⟨l',m',_,r'⟩ := e _ a
      rw [join _ (p.inside i b') ((site_injective r') ▸ j.inside l' m')]
    have := overlap inter
    omega
  intro z hz
  rcases Finset.mem_union.mp hz with h'|h'
  · obtain ⟨i,hi,r',u'⟩ := c z h'
    exact ⟨i,by omega,r',by rwa [paste_left v _ o hi]⟩
  obtain ⟨i,hi,r',u'⟩ := e z h'
  exact ⟨n+i,by omega,r',by rwa [paste_right eq]⟩

def Supports (τ : ℕ → Prop) (a : ℕ) (l : List Block) :=
  ∀ i ≤ Lower.span (gaps l), (core (gaps l))[i]? = some .H → τ (a+i)

theorem color {l : List Block} {a : ℕ} (e : Supports τ a l)
    (h : Earned (gaps l) s x y k u) :
    Painted (fun i => τ (a+i)) s x y (Lower.span (gaps l)) k u := by
  obtain ⟨B,⟨v,t,p,g,c⟩,d⟩ := h
  refine ⟨B,v,t,p,g,d,?_⟩
  intro z hz
  obtain ⟨i,b,f,j⟩ := c z hz
  exact ⟨i,b,e i b f,j⟩

end Tube

end HP3D.Profile.Runs.Returns
