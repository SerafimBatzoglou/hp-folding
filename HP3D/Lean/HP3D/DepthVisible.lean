module

public import HP3D.DepthSight

/-! A visible site can be certified using one row shift, even when the complete set of occupied sites depends on many shifts. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Posts

variable {ι : Type} {s : ℕ} {i j : ι} {p q δ : ℝ} {x y : Site}
    {A B : (ι → Fin s) → Finset Site}

def Visible (δ p : ℝ) (i : ι) (A : (ι → Fin s) → Finset Site) (x : Site) :=
  ∃ f : Fin s → ℝ, p ≤ expect f+δ ∧ ∀ a : ι → Fin s,
    f (a i)=0 ∨ f (a i)=1 ∧ x ∈ A a

theorem Visible.move {F : Site → Site} (h : Visible δ p i A x)
    (g : ∀ a, (A a).image F ⊆ B a) (e : F x=y) : Visible δ p i B y := by
  obtain ⟨f,d,c⟩ := h
  refine ⟨f,d,fun a => ?_⟩
  rcases c a with l|⟨l,r⟩
  · exact .inl l
  exact .inr ⟨l,g _ (mem_image.mpr ⟨_,r,e⟩)⟩

theorem Visible.nonnegative {f : Fin s → ℝ}
    (c : ∀ a : ι → Fin s, f (a i)=0 ∨ f (a i)=1 ∧ x ∈ A a) (z : Fin s) :
    0 ≤ f z := by
  rcases c (fun _ => z) with h|⟨h,_⟩ <;> simp [h]

theorem Visible.cross [Fintype ι] [DecidableEq ι] [NeZero s]
    (h : Visible δ p i A x) (g : Visible δ q j B y)
    (d : 0 ≤ δ) (a : 0 ≤ p ∧ p ≤ 1) (b : 0 ≤ q ∧ q ≤ 1)
    (u : j ≠ i) (t : Adj x y) :
    p*q-2*δ ≤ expect (fun z => observed (A z) (B z) (x,y)) := by
  obtain ⟨f,r,m⟩ := h
  obtain ⟨l,w,n⟩ := g
  refine independent u a b d r w (nonnegative m) (nonnegative n) ?_
  intro z
  rcases m z with e|⟨e,v⟩ <;> rcases n z with k|⟨k,o⟩ <;>
    simp only [e,k,observed,bond_mem] <;> split_ifs <;> norm_num
  tauto

variable {k : ℕ} {r : Row k} {P : ℕ → ℝ} {l : ℕ} {z X : ℤ}

def shiftedSites (r : Row k) (z : ℤ) (i : ι) (a : ι → Fin s) :=
  r.sites (1+(a i).val) z

theorem visible [NeZero s] (h : Frequent k P δ s r.posts) (i : ι)
    (u : (s:ℤ) ≤ X) (v : X ≤ r.len) (m : l ≤ k) (z : ℤ) :
    Visible δ (P l) i (shiftedSites (s:=s) r z i) (pointAt X z l) := by
  rw [← r.size] at v
  refine ⟨sight r.posts l X,?_,?_⟩
  · have e := h (X-s).toNat (by omega) l m
    rw [sight_total _ _ u v,← sub_le_iff_le_add,
      le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s) : (0:ℝ) < s)]
    linarith only [e]
  intro a
  unfold sight mark
  split
  · rename_i g
    obtain ⟨b,y,c⟩ := g
    have w := of_decide_eq_true c
    refine .inr ⟨rfl,?_⟩
    rw [shiftedSites,← r.footprint,Posts.member]
    refine ⟨_,_,y,?_⟩
    rw [show 1+((a i).val:ℤ)+↑(X-1-(a i).val).toNat=X by omega]
    exact spot w.1 w.2
  exact .inl rfl

end

end HP3D.Profile.Runs.Depth
