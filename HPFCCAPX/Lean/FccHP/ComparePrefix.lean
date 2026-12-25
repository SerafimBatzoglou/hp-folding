module

public import FccHP.NormalizeFraction

/-! A uniform full word gives a uniform prefix. Voting through a random endpoint retains the same lower bound. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

def cut (a : Fin t) (p : Path I (2*t)) : Path I a.val :=
  fun i => p ⟨i.val, by omega⟩

def crop (a : Fin t) : Path I a.val × Path I (2*t-a.val) ≃ Path I (2*t) :=
  (Fin.appendEquiv _ _).trans
    ((finCongr (Nat.add_sub_of_le (show a.val ≤ 2*t by omega))).arrowCongr (Equiv.refl I))

theorem crop_cut (a : Fin t) (v : Path I a.val × Path I (2*t-a.val)) :
    cut a (crop a v) = v.1 := by
  funext i
  exact Fin.append_left v.1 v.2 i

theorem uniform_cut [Fintype I] [Nonempty I] (a : Fin t) (g : Path I a.val → ℚ) :
    avg (fun p => g (cut a p)) = avg g := by
  rw [← avg_equiv (crop a)]
  simp only [crop_cut,avg_prod,avg_const]

variable [Fintype I] [Nonempty I] [DecidableEq A] [Fintype A]
  (P : Equiv.Perm (X × I)) (R : X → Report I A t) (M : Menu A)

abbrev Trial (I : Type) (t : ℕ) := Fin t × Path I (2*t) × Length t

def matchRate (x : X) (a : Fin t) (p : Path I (2*t)) :=
  agrees P R (decode P R M) x a (cut a p)

theorem vote_mass (pos : 0 < t) (x : X) :
    1 ≤ Fintype.card A * avg (fun z : Trial I t => matchRate P R M x z.1 z.2.1) := by
  let : NeZero (2*t-1) := ⟨by omega⟩
  simp only [avg_prod,avg_const]
  have e (a : Fin t) :
      avg (matchRate P R M x a) = avg (agrees P R (decode P R M) x a) := uniform_cut a _
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < Fintype.card (Fin t) by
    rw [Fintype.card_fin]; positivity)
  rw [mul_one,mul_left_comm,avg,Fintype.card_mul_expect]
  simp only [e,Fintype.card_fin]
  exact popular P R M x

end FccHP.Compare
