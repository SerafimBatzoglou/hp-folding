module

public import HP3D.SkewLaunch

/-! Assemble a schedule from the last band backward. No assignment of shifts changes the order, the rails or the minimum connector length. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads Sweep

def rooms {n : ℕ} (w : ℕ) (f : Bool) (I : Finset (Fin n)) : Set Cell :=
  {x | ∃ i ∈ I, x ∈ room w (diagonal w f i)}

variable {n B s w : ℕ} {f : Bool} {b : Gaps} {u : Fin n → Gaps}
  {m : Fin n → ℕ} {F : Fin n → List Bool} {a : Fin n → Fin s}

variable (h : ∀ i, Run w f i (u i) (m i) (base F w f a i) (pool F w f a))
include h

theorem route (g : Depth.Schedule u B 10 b)
    (d : ℕ) (i : Fin n) (e : i.val+1+d=n) :
    ∃ (x t y : Gaps) (j : Fin n) (k : ℕ), b=x++t++y ∧ i.val*B+10 ≤ x.length ∧
      10 ≤ y.length+1 ∧ j.val+1=n ∧ k+9 = ∑ a ∈ Ici i, (m a+9) ∧
      ∃ p q, Pinned w f i (dir n f i) p ∧ Pinned w f j (!(dir n f j)) q ∧
        Chain t (rooms w f (Ici i)) p q k ((Ici i).biUnion (base F w f a)) (pool F w f a) 0 := by
  induction d generalizing i with
  | zero =>
    obtain ⟨x,y,r,l,z⟩ := g.place i
    rw [add_zero] at e
    have q := g.size
    rw [r,List.length_append,List.length_append] at q
    rw [e] at z
    have t : Ici i = {i} := by ext j; rw [mem_Ici,mem_singleton]; omega
    refine ⟨x,_,y,i,m i,r,l,by omega,e,by simp [t],?_⟩
    simpa [t,rooms,Run] using h i
  | succ d ih =>
    let j : Fin n := ⟨i.val+1,by omega⟩
    have adj : j.val=i.val+1 := rfl
    obtain ⟨x,t,y,k,l,r,c,q,e',cost,L,R,H,K,o⟩ := ih j (by omega)
    obtain ⟨p,z,r',b₀,b₁⟩ := g.place i
    rw [List.append_assoc] at r
    rw [adj] at c
    have ins : Ici i=insert i (Ici j) := by ext b; rw [mem_Ici,mem_insert,mem_Ici]; omega
    have ne : i ∉ Ici j := by rw [mem_Ici]; omega
    rcases List.append_eq_append_iff.mp (r'.symm.trans r) with ⟨w',y',_⟩|⟨w',y',_⟩
    · rw [y',List.length_append,List.length_append] at c
      obtain ⟨p₁,p₂,g₁,g₂,bg⟩ := h i
      have k₀ := g₂.2.2.2
      have k₁ := H.2.2.2
      have k₂ := span_le w'
      refine ⟨p,u i++w'++t,y,k,m i+9+l,?_,b₀,q,e',?_,?_⟩
      · rw [r,y']; simp
      · rw [ins,sum_insert ne,← cost]; omega
      have sep : Disjoint (room w (diagonal w f i)) (rooms w f (Ici j)) := by
        apply Set.disjoint_left.mpr
        rintro x ⟨h₁,_⟩ ⟨b,r,h₂,_⟩
        have e : i=b := by
          apply Depth.height_inj f
          unfold inside diagonal at h₁ h₂
          omega
        exact ne (e.symm ▸ r)
      have eq : rooms w f (insert i (Ici j)) =
          room w (diagonal w f i) ∪ rooms w f (Ici j) := by ext; simp [rooms]
      refine ⟨p₁,R,g₁,K,?_⟩
      rw [ins,eq,biUnion_insert]
      exact bg.connect o sep w' (g₂.near H adj) (by omega)
    have j' := congrArg List.length y'
    rw [List.length_append,List.length_append] at j'
    omega

end HP3D.Profile.Runs.Skew
