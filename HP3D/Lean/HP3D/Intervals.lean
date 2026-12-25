module

public import HP3D.CoreBand

/-! A row or entire sheet can be assembled from routes that skip
one or more proposed H sites. Each interval claims its own sites,
allowing an H displaced by a repair to be credited elsewhere. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid Finset

def slice (a : Gaps) (i j : ℕ) := (a.drop i).take (j-i)

theorem slice_add (a : Gaps) {i j k : ℕ} (u : i ≤ j) (v : j ≤ k) :
    slice a i j ++ slice a j k = slice a i k := by
  unfold slice
  rw [show k-i = j-i+(k-j) by omega,List.take_add,List.drop_drop,Nat.add_sub_of_le u]

theorem slice_one (a : Gaps) (i : ℕ) (l : i < a.length) : slice a i (i+1) = [a[i]] := by
  rw [slice,List.drop_eq_getElem_cons l,show i+1-i = 1 by omega]; rfl

theorem slice_two (a : Gaps) (i : ℕ) (l : i+1 < a.length) :
    slice a i (i+2) = [a[i],a[i+1]] := by
  rw [← slice_add a (show i ≤ i+1 by omega) (show i+1 ≤ i+2 by omega),
    slice_one _ _ (by omega),slice_one _ _ l]
  rfl

def territory (v : Track) (s : Space) (i j : ℕ) : Set Cell :=
  {p | (∃ k, i ≤ k ∧ k ≤ j ∧ v k = p) ∨ ∃ k, i ≤ k ∧ k < j ∧ p ∈ s k}

structure Reserved (v : Track) (s : Space) (n : ℕ) : Prop where
  simple : Simple v n
  clear : ∀ i < n, ∀ j ≤ n, v j ∉ s i
  apart : ∀ i < n, ∀ j < n, i < j → ∀ p ∈ s i, p ∉ s j

variable {v : Track} {s : Space} {i j k n : ℕ}

theorem Reserved.meet (h : Reserved v s n) (e : k ≤ n) :
    ∀ p ∈ territory v s i j, p ∈ territory v s j k → p = v j := by
  rintro p (⟨u,_,b,rfl⟩|⟨u,_,b,c⟩) (⟨w,d,f,g⟩|⟨w,d,f,g⟩)
  · have := h.simple w (by omega) u (by omega) g
    rw [show u = j by omega]
  · exact (h.clear w (by omega) u (by omega) g).elim
  · subst p
    exact (h.clear u (by omega) w (by omega) c).elim
  exact (h.apart u (by omega) w (by omega) (by omega) _ c g).elim

theorem territories (v : Track) (s : Space) (u : i ≤ j) (w : j ≤ k) :
    territory v s i j ∪ territory v s j k ⊆ territory v s i k := by
  rintro p ((⟨x,l,h,e⟩|⟨x,l,h,e⟩)|(⟨x,l,h,e⟩|⟨x,l,h,e⟩))
  · exact .inl ⟨x,l,h.trans w,e⟩
  · exact .inr ⟨x,l,h.trans_le w,e⟩
  · exact .inl ⟨x,u.trans l,h,e⟩
  exact .inr ⟨x,u.trans l,h,e⟩

def Claim (pay : ℕ → Finset Site) (i j : ℕ) (B : Finset Site) :=
  ∀ t, i ≤ t → t ≤ j → pay t ⊆ B

structure Schedule (a : Gaps) (v : Track) (s : Space) (active : ℕ → Prop)
    (pay : ℕ → Finset Site) : Prop extends Reserved v s a.length where
  init : active 0
  last : pay a.length ⊆ {site (v a.length)}
  next : ∀ i < a.length, active i → ∃ j B, i < j ∧ j ≤ a.length ∧ active j ∧
    Placed (slice a i j) (territory v s i j) (v i) (v j) (5*(j-i)) B ∧ Claim pay i j B

variable {a : Gaps} {active : ℕ → Prop} {pay : ℕ → Finset Site}

theorem Schedule.chain (h : Schedule a v s active pay) (i : ℕ) (l : i ≤ a.length)
    (ok : active i) :
    ∃ B, Placed (slice a i a.length) (territory v s i a.length)
      (v i) (v a.length) (5*(a.length-i)) B ∧ Claim pay i a.length B := by
  rcases l.eq_or_lt with rfl|lt
  · have t : v a.length ∈ territory v s a.length a.length := .inl ⟨_,le_rfl,le_rfl,rfl⟩
    have u : Wire (territory v s a.length a.length) (v a.length) (v a.length) (span []) 0 := by
      refine ⟨_,Trace.zero t,?_,steps_any _ _⟩
      intro i hi j hj _
      have : span [] = 0 := rfl
      omega
    simp only [slice,Nat.sub_self,List.take_zero,Nat.mul_zero]
    refine ⟨_,endpoints [] u,?_⟩
    intro k p q
    rw [le_antisymm q p]
    exact h.last.trans (subset_insert _ _)
  obtain ⟨j,B,u,w,next,p,q⟩ := h.next i lt ok
  obtain ⟨C,r,t⟩ := h.chain j w next
  have e := p.append r (h.toReserved.meet le_rfl)
  rw [slice_add a u.le w] at e
  refine ⟨_,e.mono (territories v s u.le w) (by omega) (Subset.refl _),?_⟩
  intro k hk b
  rcases le_total k j with c|c
  · exact (q k hk c).trans subset_union_left
  exact (t k c b).trans subset_union_right
termination_by a.length-i
decreasing_by omega

theorem Schedule.assemble (h : Schedule a v s active pay) :
    ∃ B, Placed a (region v s a.length) (v 0) (v a.length) (5*a.length) B ∧
      ∀ i ≤ a.length, pay i ⊆ B := by
  obtain ⟨B,p,q⟩ := h.chain 0 (Nat.zero_le _) h.init
  simp only [slice,List.drop_zero,Nat.sub_zero,List.take_length] at p
  refine ⟨B,p.mono ?_ le_rfl (Subset.refl _),fun i l => q i (Nat.zero_le _) l⟩
  rintro u (⟨k,_,l,e⟩|⟨k,_,l,e⟩)
  · exact .inl ⟨k,l,e⟩
  exact .inr ⟨k,l,e⟩

end HP3D.Lower
