module
public import TriAPX.LevelTests

/-! Assemble all three literals and both runs of 23 tests.
Phases are indexed from zero in units of 200000 M. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Listing.Times
open Formula
variable {v n : ℕ} {P : Dimensions} {F : Formula v n} {I : P.anchors.Insert}
    {C : P.D.Catalog} {B : P.Listing F C} {U : I.Disks C}
    {disk : Fin P.N → C.Id} {var : Fin v → Fin P.N}
    (h : B.Times U disk var) (Y : U.FloorData P.n P.M P.m P.T P.q) (G : P.Supply U disk)

def run (i : Fin n) (b : Fin 2) (p : ℤ) (eq : 200000*(b.val : ℤ)*P.M = p) :
    Run (h.station Y G i (.inl b.castSucc)) (h.station Y G i (.inl b.succ)) p where
  test j := h.station Y G i (.inr (b,j))
  check j := h.verify Y G i (b,j)
  first := h.ahead Y G (F.advance_after i b 0)
  next j k e := h.ahead Y G (F.advance_order i b (j := j) (l := k) (by omega))
  last := h.ahead Y G (F.advance_before B.sorted i b 22)
  due j := by rw [←eq]; exact h.advance Y G i b j

theorem phaseZero (M : ℤ) : 200000*(((0 : Fin 2).val : ℤ))*M = 0 := by
  change 200000*(0 : ℤ)*M = 0
  ring

theorem phaseOne (M : ℤ) : 200000*(((1 : Fin 2).val : ℤ))*M = 200000*M := by
  change 200000*(1 : ℤ)*M = 200000*M
  ring

def clause (i : Fin n) : ClausePlan Y.plan (varTable U disk var) (F i) where
  row := (h.row i).stripe Y
  A := h.station Y G i (.inl 0)
  B := h.station Y G i (.inl 1)
  Z := h.station Y G i (.inl 2)
  first := by
    have t := h.literal Y G i 0
    rw [show 200000*(((0 : Fin 3).val : ℤ))*P.M = 0 from phaseZero _] at t
    exact t
  second := by
    have t := h.literal Y G i 1
    rw [show 200000*(((1 : Fin 3).val : ℤ))*P.M = 200000*P.M from phaseOne _] at t
    exact t
  third := by
    have t := h.literal Y G i 2
    rw [show 200000*(((2 : Fin 3).val : ℤ))*P.M = 400000*P.M by
      change 200000*(2 : ℤ)*P.M = 400000*P.M; ring] at t
    exact t
  ab := h.run Y G i 0 _ (phaseZero P.M)
  bz := h.run Y G i 1 _ (phaseOne P.M)

end TriAPX.Patch.Dimensions.Listing.Times
