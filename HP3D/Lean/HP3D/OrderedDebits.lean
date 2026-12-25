module

public import HP3D.Endpoints

/-! Vertical and diagonal credits after all four cancellations. One diagonal charge covers both partner cases. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def singleHead := restrict candidate S
def longHead := restrict candidate FL

def mainV := meet below F candidate
def extraV := meet below F₁ singleHead
def shortD := meet slant F₁ candidate
def longD := meet slant FL longHead

variable {z : Scene}

theorem vertical_charge : ∀ᶠ z in bulk, flag mainV z + flag extraV z ≤
    initial below z + flag fill z + flag (meet below F change) z +
      flag (meet below F (restrict change S)) z := by
  filter_upwards [vertical_survival,below.via survive,vertical_pay] with z a b c
  have g := initial_pos below z
  have l := flag_ge fill z
  have u := flag_ge (meet below F change) z
  have v := flag_ge (meet below F (restrict change S)) z
  have e (w : extraV z) : mainV z := ⟨(F₁_iff.mp w.1).1,w.2.1⟩
  by_cases h : mainV z
  · rw [flag_on h]
    rw [initial_on h.1 h.2.1] at g ⊢
    by_cases x : extraV z
    · rw [flag_on x]
      by_cases p : change (below.go z)
      · rw [flag_on (p:=meet below F change) ⟨h.1,p⟩,
          flag_on (p:=meet below F (restrict change S)) ⟨h.1,p,x.2.2⟩]
        linarith only [g,l]
      have n : ¬fill z := fun w => (FL_info w.2.1).2 x.2.2
      have r := c (a h.1 h.2 n) (b h.2 p)
      rw [ite_eq_left (show S z ∧ S (below.go z) from ⟨(F₁_iff.mp x.1).2,x.2.2⟩)] at r
      linarith only [r,l,u,v]
    rw [flag_off x]
    by_cases y : fill z
    · rw [flag_on y]; linarith only [g,u,v]
    by_cases p : change (below.go z)
    · rw [flag_on (p:=meet below F change) ⟨h.1,p⟩]; linarith only [g,l,v]
    have r := c (a h.1 h.2 y) (b h.2 p)
    split at r <;> linarith only [r,l,u,v]
  rw [flag_off h,flag_off (mt e h)]
  linarith only [g,l,u,v]

theorem diagonal_charge : ∀ᶠ z in bulk, flag shortD z + flag longD z ≤
    initial slant z + flag (meet slant F change) z := by
  filter_upwards [diagonal_survival,slant.via survive,slant_pay] with z a b c
  have g := initial_pos slant z
  have u := flag_ge (meet slant F change) z
  have pay (f : F z) (d : candidate (slant.go z)) (v : S z ∨ ¬S (slant.go z)) :
      1 ≤ initial slant z + flag (meet slant F change) z := by
    by_cases h : change (slant.go z)
    · rw [flag_on (p:=meet slant F change) ⟨f,h⟩]; exact le_add_of_nonneg_left g
    rw [initial_on f d.1]
    exact le_add_of_le_of_nonneg (c (a f d.1) (b d h) v) u
  by_cases p : shortD z
  · obtain ⟨m,n⟩ := F₁_iff.mp p.1
    have v : ¬longD z := fun w => (FL_info w.1).2 n
    rw [flag_on p,flag_off v,add_zero]
    exact pay m p.2 (.inl n)
  rw [flag_off p,zero_add]
  by_cases q : longD z
  · rw [flag_on q]
    exact pay (FL_info q.1).1 q.2.1 (.inr (FL_info q.2.2).2)
  rw [flag_off q]
  exact add_nonneg g u

variable (L : Limit)

theorem vertical_bound : prob L mainV + prob L extraV ≤
    mean L (initial below) + prob L fill + prob L (meet below.inverse change F) +
      prob L (meet below.inverse (restrict change S) F) := by
  have p := Fixed.flag mainV
  have q := Fixed.flag extraV
  have r := fixed_initial below
  have s := Fixed.flag fill
  have u := Fixed.flag (meet below F change)
  have w := Fixed.flag (meet below F (restrict change S))
  have d := compare L (p.add q) (((r.add s).add u).add w) vertical_charge
  rw [add L p q,add L ((r.add s).add u) w,add L (r.add s) u,add L r s] at d
  rw [← exchange L below F change,← exchange L below F (restrict change S)]
  exact d

theorem diagonal_bound : prob L shortD + prob L longD ≤
    mean L (initial slant) + prob L (meet slant.inverse change F) := by
  have p := Fixed.flag shortD
  have q := Fixed.flag longD
  have r := fixed_initial slant
  have s := Fixed.flag (meet slant F change)
  have d := compare L (p.add q) (r.add s) diagonal_charge
  rw [add L p q,add L r s] at d
  rw [← exchange L slant F change]
  exact d

end Scene
end
end HP3D.Profile
