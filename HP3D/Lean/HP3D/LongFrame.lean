module

public import HP3D.LongWrap

/-! Enter and leave a translated tube by one step each. A separate endpoint payment is possible because the original witnesses are strictly internal. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Long
open Grid Lower FccHP Tube

def frame (x y : Cell) (s : Set Cell) := insert x (insert y s)

variable {τ : ℕ → Prop} {s : Set Cell} {x y a b : Cell} {n k u w : ℕ} {D : Finset Site}

theorem enter (h : Painted (fun i => τ (1+i)) s a b (n-2) k u) (len : 2 ≤ n)
    (l : Step x a) (r : Step b y) (ne : x ≠ y) (p : x ∉ s) (q : y ∉ s) :
    Painted (Within τ n) (frame x y s) x y n (k+2) u := by
  have ht : Painted (fun i => Within τ n (1+i)) s a b (n-2) k u :=
    h.mono (Set.Subset.refl _) le_rfl le_rfl (fun _ d e => ⟨by omega,by omega,e⟩)
  have g := (blank (Within τ n) (Wire.edge l (step_ne l))).append ht (by
    rintro d (rfl|e) t
    · contradiction
    exact e)
  have m := g.append (blank _ (Wire.edge r (step_ne r))) (by
    rintro d t (rfl|e)
    · rfl
    change d=y at e
    subst d
    rcases t with (z|z)|z
    · exact (ne z.symm).elim
    · obtain ⟨B,v,f,_⟩ := h
      exact (q (by rw [show y = a from z,← f.start]; exact f.inside _ (Nat.zero_le _))).elim
    contradiction)
  rw [show 1+(n-2)+1=n by omega] at m
  apply m.mono _ (by omega) (by omega) (fun _ _ => id)
  obtain ⟨B,v,f,_⟩ := h
  have ha : a ∈ s := by rw [← f.start]; exact f.inside _ (Nat.zero_le _)
  have hb : b ∈ s := by rw [← f.finish]; exact f.inside _ le_rfl
  unfold frame
  grind

theorem plain (h : Painted (Within τ n) s x y n k u) (D : Finset Site) :
    Prize (Within τ n) D s x y n k u := by
  obtain ⟨B,v,f,g,p,d,e⟩ := h
  exact ⟨B,v,f,g,p,d.trans (Nat.le_add_right ..),e⟩

theorem bonus (h : Painted (Within τ n) s x y n k u)
    (first : τ 0) (last : τ n)
    (pay : 2*w ≤ volume {site x,site y} + 2*links {site x,site y} D) :
    Prize τ D s x y n k (w+u) := by
  obtain ⟨B,v,f,g,p,d,e⟩ := h
  refine ⟨{site x,site y} ∪ B,v,f,g,p,?_,?_⟩
  · have dis : Disjoint ({site x,site y} : Finset Site) B := by
      apply Finset.disjoint_left.mpr
      intro z a b
      obtain ⟨i,j,⟨l,r,_⟩,rfl⟩ := e z b
      simp only [mem_insert,mem_singleton] at a
      rcases a with a|a
      · exact l.ne' (g i j 0 (by omega) ((site_injective a).trans f.start.symm))
      exact r.ne (g i j n le_rfl ((site_injective a).trans f.finish.symm))
    rw [volume_union dis,links_union dis]
    omega
  intro z hz
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with (rfl|rfl)|l
  · exact ⟨0,by omega,first,congrArg site f.start⟩
  · exact ⟨n,le_rfl,last,congrArg site f.finish⟩
  obtain ⟨i,a,b,t⟩ := e _ l
  exact ⟨i,a,b.2.2,t⟩

end Long

end HP3D.Profile.Runs.Returns
