module

public import SquareFold.SoloTest
public import SquareFold.BlockBudget

/-! Use shorter X runs after paying for nonisolated pairs, weighted
block cuts, and the number of live Y bins. The basic unmarked bill
alone can reject a row even below seven directed marks. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def retained (W x y H q l : ℤ) :=
  min H (firstCapX W (x-(q-l+1)/2) y)

def balanced (W a L x k M : ℤ) :=
  if 3*x ≤ W ∧ (2*blockTarget W k ≤ a ∨ 2*(W+k+3) ≤ 2*a+x)
  then min M (2*(W-1)-L-x+1) else M

def wideFail (B h c E F l r C : ℤ) :=
  decide (h ≥ c ∧ c ≥ 1 ∧ E ≥ h+c ∧ F > c ∧
    B*8 < C + 8*(4*F-2*(l+r+2)) ∧ B*12 < C + 24*(2*F+2*(E-h-c)))

def massFail (B h M c E F l r C : ℤ) :=
  soloFail B h M c E F C || wideFail B h c E F l r C

def massReject (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  let h := retained W x y H q l
  let c := balanced W (E+q+r-x) (F+q+l) x k M
  let bad := massFail B h M c E F l r
  if 7 ≤ q then
    decide (2*x+l < q) || bad (splitCost q x y k l r) ||
      bad (soloFloor q x l r) ||
      (decide (2 ≤ r) && allBetween 0 (q/2) fun f => bad (curveCost q x y k l r f))
  else decide (B < 2*minimumPairs E F h c)

namespace Mass
open Scan
variable {m N L T b a : ℤ} {reject : ChargeTest}

def chargeRow (reject : ChargeTest) (m N L T b a J q : ℤ) : Bool :=
  unequalRow m N L T b a J q ||
    (let W := (T+1)/2
     let M := runCeiling m W (N-a) (L-b)
     let H := firstCapX W (N-a) (L-b)
     let top := q-priorityI m M J q
     decide (q+2 ≤ L-b ∧ H ≤ M) &&
       allBetween 0 top fun r =>
         pairedFlags N L T b a q (priorityR m M J q) r ||
         allBetween (max 0 ((v L T b a+3)/4-q)) top fun l =>
           reject q (N-a) (L-b) (2*b-L) (4*q+2*m-J) H M l r (N-q-r) (L-q-l))

def band (reject : ChargeTest) (lo hi : ℤ) : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let U := surplusCap J
  decide (529 < 12*J ∨ 4*U < v L T b a) ||
    (decide ((T+1)/2 ≤ m ∧ b < a ∧ U/2 ≤ 64) &&
      allBetween (max lo (max 0 ((v L T b a+7)/8))) (min hi (U/2))
        (chargeRow reject m N L T b a J))

def segment (reject : ChargeTest) (m N L T : ℤ) (lo hi : ℤ) :=
  ∀ q, lo ≤ q → q ≤ hi →
    ∃ l r, l ≤ q ∧ q ≤ r ∧ checked (band reject l r) m N L T = true

theorem one {l r : ℤ} (ok : checked (band reject l r) m N L T = true) :
    segment reject m N L T l r :=
  fun _ x y => ⟨l,r,x,y,ok⟩

theorem join {l r : ℤ} (k : ℤ) (x : segment reject m N L T l k)
    (y : segment reject m N L T (k+1) r) : segment reject m N L T l r := by
  intro q h g
  by_cases p : q ≤ k
  · exact x q h p
  exact y q (by omega) g

theorem of_segment (ok : segment reject m N L T 0 64) :
    checked (band reject 0 64) m N L T = true := by
  obtain ⟨l,r,_,_,init⟩ := ok 0 (by decide) (by decide)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(Bool.and_eq_true_iff.mp init).1,between_intro fun b hb h' =>
    between_intro fun a ha ha' => ?_⟩
  have z := specialize init hb h' ha ha'
  simp only [band,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z ⊢
  rcases z with bad|⟨⟨size,order,cap⟩,_⟩
  · exact Or.inl bad
  by_cases bad : 529 < 12*j m N L T b a ∨ 4*surplusCap (j m N L T b a) < v L T b a
  · exact Or.inl bad
  right
  refine ⟨⟨size,order,cap⟩,between_intro ?_⟩
  intro q lo hi
  obtain ⟨s,t,u,v',e⟩ := ok q (by omega) (by omega)
  have f := specialize e hb h' ha ha'
  simp only [band,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at f
  exact between (f.resolve_left bad).2 (max_le u (by omega)) (le_min v' (by omega))

/-- Split kernel reduction into bounded subproblems. Each subinterval
still enumerates the original unit counts and checks the surplus cap. -/
theorem bands
    (h10 : checked (band reject 0 10) m N L T = true)
    (h12 : checked (band reject 11 12) m N L T = true)
    (h14 : checked (band reject 13 14) m N L T = true)
    (h16 : checked (band reject 15 16) m N L T = true)
    (h18 : checked (band reject 17 18) m N L T = true)
    (h19 : checked (band reject 19 19) m N L T = true)
    (h20 : checked (band reject 20 20) m N L T = true)
    (h21 : checked (band reject 21 21) m N L T = true)
    (h22 : checked (band reject 22 22) m N L T = true)
    (h23 : checked (band reject 23 23) m N L T = true)
    (h24 : checked (band reject 24 24) m N L T = true)
    (h25 : checked (band reject 25 25) m N L T = true)
    (h26 : checked (band reject 26 26) m N L T = true)
    (h27 : checked (band reject 27 27) m N L T = true)
    (h28 : checked (band reject 28 28) m N L T = true)
    (h30 : checked (band reject 29 30) m N L T = true)
    (h64 : checked (band reject 31 64) m N L T = true) :
    checked (band reject 0 64) m N L T = true :=
  of_segment (join 10 (one h10)
    (join 12 (one h12)
    (join 14 (one h14)
    (join 16 (one h16)
    (join 18 (one h18)
    (join 19 (one h19)
    (join 20 (one h20)
    (join 21 (one h21)
    (join 22 (one h22)
    (join 23 (one h23)
    (join 24 (one h24)
    (join 25 (one h25)
    (join 26 (one h26)
    (join 27 (one h27)
    (join 28 (one h28)
    (join 30 (one h30)
    (one h64)))))))))))))))))

def test (i : Fin 292) :=
  Scan.both (band (massReject (entry i).2) 0 64) i

end Mass
end SquareFold.Middle
