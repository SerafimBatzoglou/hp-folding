module

public import SquareFold.ArcCap

/-! Remove at most the final match. A dropped double pays for
itself. For the retained list only the two endpoint losses remain. -/
@[expose] public section
namespace SquareFold.Alignment
open Match Drawing.Opening

def trim (n : ℤ) : List Offer → List Offer
  | [] => []
  | [m] => if inner n m ≤ 0 then [] else [m]
  | x::y::R => x::trim n (y::R)

def bill (n : ℤ) (L : List Offer) := match L with
  | [] => 0
  | x::R => tally (x::R) Match.charge - loss (outer n x) -
      loss (inner n ((x::R).getLast (by simp)))

variable {n : ℤ} {L : List Offer}

theorem trim_spec (n : ℤ) (L : List Offer) :
    L = trim n L ∨ ∃ m, L = trim n L ++ [m] ∧ inner n m ≤ 0 := by
  induction L with
  | nil => exact .inl rfl
  | cons x L ih =>
    cases L with
    | nil =>
      rw [trim]
      split
      · exact .inr ⟨x,rfl,by assumption⟩
      exact .inl rfl
    | cons y L =>
      rw [trim]
      rcases ih with e|⟨m,e,p⟩
      · exact .inl (congrArg (x :: ·) e)
      exact .inr ⟨m,congrArg (x :: ·) e,p⟩

theorem trim_prefix (n : ℤ) (L : List Offer) : (trim n L).IsPrefix L := by
  rcases trim_spec n L with e|⟨m,e,_⟩
  · exact ⟨[],by rw [List.append_nil,e.symm]⟩
  exact ⟨[m],e.symm⟩

theorem trim_bound (h : ∀ m ∈ L, Shape n m) :
    tally L adjustedPrice ≤ tally (trim n L) adjustedPrice := by
  rcases trim_spec n L with e|⟨m,e,p⟩
  · exact le_of_eq (congrArg (fun z => tally z adjustedPrice) e)
  have a := ((h m (by rw [e]; simp)).overlap p).2.2.2
  conv => lhs; rw [e,tally_append]
  simp only [tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem loss_nonneg (i : ℤ) : 0 ≤ loss i := by unfold loss; split <;> omega

theorem bill_bound (h : ∀ m ∈ L, Shape n m) : tally L adjustedPrice ≤ bill n L := by
  cases L with
  | nil => exact le_rfl
  | cons x R =>
    have a := tally_at (L := x::R) (f := fun m => loss (outer n m))
      (fun _ _ => loss_nonneg _) List.mem_cons_self
    have b := tally_at (L := x::R) (f := fun m => loss (inner n m))
      (fun _ _ => loss_nonneg _) (List.getLast_mem (by simp))
    have c : tally (x::R) (fun m => loss (outer n m) + loss (inner n m)) ≤
        tally (x::R) (fun m => 2*edgesUsed m) := tally_mono fun m e => (h m e).losses
    rw [tally_add] at c
    change tally (x::R) (fun m => m.charge - 2*edgesUsed m) ≤ _
    rw [tally_sub,bill]
    omega

theorem trim_bill (h : ∀ m ∈ L, Shape n m) :
    tally L adjustedPrice ≤ bill n (trim n L) :=
  (trim_bound h).trans (bill_bound fun m e => h m ((trim_prefix n L).subset e))

end SquareFold.Alignment
