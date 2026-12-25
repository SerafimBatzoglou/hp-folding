module

public import FccHP.PowerJoin

/-! Change variables to the middle directed edge and two independent outward paths. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b c t : ℕ}

variable (P : Equiv.Perm (X × I))

def outward (w : Walk X I n) (a : ℕ) (h : a ≤ n) :=
  trip P a (w.1,piece w 0 a (by omega))

abbrev Pivot (X I : Type) (a b c : ℕ) := (X × I) × Path I a × Path I b × Path I c

def splice (rev : Function.Involutive P) (h : a+(b+c+1) = n) :
    Pivot X I a b c ≃ Walk X I n :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (((reverse P rev a).prodCongr (Equiv.refl _)).trans (join h))

theorem splice_out (rev : Function.Involutive P) (h : a+(b+c+1) = n) (z : Pivot X I a b c) :
    outward P (splice P rev h z) a (by omega) = (z.1.1,z.2.1) := by
  let d : Parts X I a b c := (trip P a (z.1.1,z.2.1),z.1.2,z.2.2)
  change trip P a ((join h d).1,piece (join h d) 0 a _) = _
  rw [join_start,join_pre]
  exact undo P rev a _

theorem splice_port (rev : Function.Involutive P) (h : a+(b+c+1) = n) (z : Pivot X I a b c) :
    port P (splice P rev h z) ⟨a,by omega⟩ = z.1 := by
  apply Prod.ext
  · exact (initial P (splice P rev h z) ⟨a,by omega⟩).symm.trans
      (congrArg Prod.fst (splice_out P rev h z))
  exact join_mid h ((trip P a (z.1.1,z.2.1)),z.1.2,z.2.2)

theorem splice_piece (rev : Function.Involutive P) (h : a+(b+c+1) = n) (z : Pivot X I a b c) :
    piece (splice P rev h z) (a+1) b (by omega) = z.2.2.1 :=
  join_post h ((trip P a (z.1.1,z.2.1)),z.1.2,z.2.2)

theorem cut_avg [Fintype X] [Fintype I] [Nonempty I] (rev : Function.Involutive P)
    (h : a+1+b ≤ n) (F : X × I → Path I a → Path I b → ℚ) :
    avg (fun w : Walk X I n => F (port P w ⟨a,by omega⟩) (outward P w a (by omega)).2
      (piece w (a+1) b h)) =
      avg (fun e => avg (fun l => avg (F e l))) := by
  have en : a+(b+(n-(a+1+b))+1) = n := by omega
  rw [← avg_equiv (splice P rev en)]
  simp only [splice_port,splice_out,splice_piece,avg_prod,avg_const]

end FccHP.Power
