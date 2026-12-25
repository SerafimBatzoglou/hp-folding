module
public import TriAPX.FiniteRank
public import TriAPX.WeightCopies

/-! Enumerate pairs of copy and position within each level. The
same construction works independently for variables and clauses. -/
@[expose] public section
namespace TriAPX
open Finset

structure CopyIndex (t : ℕ) where
  copies : Fin t → ℕ
  width : Fin t → ℕ

namespace CopyIndex
variable {t : ℕ} (B : CopyIndex t)

abbrev Id := Σ i : Fin t, Fin (B.copies i) × Fin (B.width i)
def size := Fintype.card B.Id

theorem count : B.size = ∑ i, B.copies i*B.width i := by
  simp [size,Id,Fintype.card_sigma]

def span (u : Fin t → ℕ) := ∑ i, u i

theorem fits (u : Fin t → ℕ) {i : Fin t} (a : Fin (u i)) : a.val < span u :=
  a.isLt.trans_le (single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ i))

private theorem digits {a b c d r : ℕ} (h : a*r+b = c*r+d) (u : b < r) (v : d < r) :
    a = c ∧ b = d := by
  rcases lt_trichotomy a c with g|g|g
  · have z := Nat.mul_le_mul_right r g
    rw [Nat.succ_mul] at z
    omega
  · subst a
    exact ⟨rfl,Nat.add_left_cancel h⟩
  have z := Nat.mul_le_mul_right r g
  rw [Nat.succ_mul] at z
  omega

def key (x : B.Id) :=
  (x.1.val*span B.copies+x.2.1.val)*span B.width+x.2.2.val

theorem unique : Function.Injective B.key := by
  rintro ⟨i,c,x⟩ ⟨j,d,y⟩ e
  simp only [key] at e
  obtain ⟨h,l⟩ := digits e (fits B.width x) (fits B.width y)
  obtain ⟨a,b⟩ := digits h (fits B.copies c) (fits B.copies d)
  obtain rfl := Fin.ext a
  rw [Fin.ext b,Fin.ext l]

def number : B.Id ≃ Fin B.size := FiniteRank.enumeration B.key B.unique

def loc (i : Fin t) (c : Fin (B.copies i)) (x : Fin (B.width i)) :=
  B.number ⟨i,c,x⟩

def level (r : Fin B.size) := (B.number.symm r).1

theorem same (i : Fin t) (c : Fin (B.copies i)) (x : Fin (B.width i)) :
    B.level (B.loc i c x) = i := by rw [level,loc,Equiv.symm_apply_apply]

theorem ordered (i : Fin t) (c : Fin (B.copies i)) : StrictMono (B.loc i c) := by
  intro x y lt
  apply FiniteRank.lt B.key
  exact Nat.add_lt_add_left (Fin.lt_def.mp lt) _

theorem cover (r : Fin B.size) : ∃ i c x, B.loc i c x = r := by
  obtain ⟨⟨i,c,x⟩,e⟩ := B.number.surjective r
  exact ⟨i,c,x,e⟩

theorem fiber (i : Fin t) :
    (univ.filter fun r => B.level r = i).card = B.copies i*B.width i := by
  let f := fun u : Fin (B.copies i) × Fin (B.width i) => B.loc i u.1 u.2
  have a : Function.Injective f := by
    intro x y e
    exact eq_of_heq (Sigma.mk.inj (B.number.injective e)).2
  have e : (univ.filter fun r => B.level r = i) = univ.image f := by
    ext r
    constructor
    · intro h
      obtain ⟨j,c,x,rfl⟩ := B.cover r
      have g := (B.same j c x).symm.trans (mem_filter.mp h).2
      subst j
      exact mem_image.mpr ⟨(c,x),mem_univ _,rfl⟩
    intro h
    obtain ⟨⟨c,x⟩,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,B.same i c x⟩
  rw [e,card_image_of_injective _ a,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

end CopyIndex
end TriAPX
