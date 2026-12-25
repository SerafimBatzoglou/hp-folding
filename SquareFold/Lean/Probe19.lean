import SquareFold.CornerScan

/-! Exploratory arithmetic for request 116. The four fixed slot intervals,
retained-center count, reverse bin difference and long-double bound are
proposed hypotheses. No proof imports this diagnostic. -/
open SquareFold.Middle SquareFold.Large
namespace Probe19

def trialBill (q x y k l r g : ℤ) :=
  let t := min (q-max l r) x
  leastTo (fun n =>
    leastOver (max n (q-x-l+n)) (min x (min (q-r) ((q-l+n)/2))) fun f =>
      leastOver (max 0 (r+2*g-q)) (min g (min t r)) fun m =>
        if m > g ∨ m > min t r ∨ f > min x (min (q-r) ((q-l+n)/2)) then 1000000
        else cornerBill q l r n m f g +
          leastOver n (min x (x-q+f+l)) (cornerExtra q x y k l r m f g)) (min t l).toNat

def trialFail (W X Y b δ B h c E F l r C : ℤ) : Bool :=
  let z := minimumPairs E F h c
  let t := (B-δ)/2-z
  let p := (E+h-1)/h
  let u := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/u) fun P =>
    decide (W ≤ 2*Y ∧ P = 2 ∧ X + SquareFold.Swing.allowance W Y < E) ||
    allBetween (max u (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      let a := minimumPairs (E-P) (F-Q) (h-1) (c-1)
      decide (8*B < C + 8*(P*Q+2*a) ∨ B < 4*P*Q+2*a+δ)

def trial (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  corners W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c := balanced W a (F+q+l) x k M
    let δ := max 0 (a+b-(a-x)*k)
    decide (W = 41 ∧ 21 ≤ y) &&
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      let d := x-max g ((q-l+1)/2)
      let cap := if y ≥ 28 then max 15 (51-E+d) else
        if y ≥ 27 then max 13 (52-E+d) else 20
      let h := min (retained W x y H q l) (d+min 20 cap)
      trialFail W (x-g) y b δ B h c E F l r (8*trialBill q x y k l r g)

def rng (l h : ℤ) : List ℤ := (List.range (h+1-l).toNat).map fun i => l+i
def detail (m N L W : ℤ) :=
  let T := 2*W-1
  (rng ((L+1)/2) (W-1)).flatMap fun b =>
    (rng (Scan.start m N L T b) (min N (last L T b))).flatMap fun a =>
      let J := j m N L T b a
      let D := v L T b a
      let H := firstCapX W (N-a) (L-b)
      let M := runCeiling m W (N-a) (L-b)
      if 529 < 12*J ∨ 4*surplusCap J < D then [] else
      (rng (max 0 ((D+7)/8)) (surplusCap J/2)).flatMap fun q =>
        if unequalRow m N L T b a J q then [] else
        let z := q-priorityI m M J q
        let B := 4*q + 2*m - J
        if H ≤ M ∧ b < a then
          (rng 0 z).flatMap fun r =>
            if pairedFlags N L T b a q (priorityR m M J q) r then [] else
            (rng (max 0 ((D+3)/4-q)) z).filterMap fun l =>
              if trial W q (N-a) (L-b) (2*b-L) B H M l r (N-q-r) (L-q-l)
              then none else some [N,L,W,a,b,q,r,l,J,H,M,B,D]
        else [[N,L,W,a,b,q]]
def details (i : Fin 292) :=
  let m : ℤ := ((SquareFold.entry i).1-1)/2
  let n : ℤ := (SquareFold.entry i).1/2
  let W : ℤ := (SquareFold.entry i).2
  detail m m n W ++ (if n==m then [] else detail m n m W)


#eval let z := details 19
      (z.length,z.take 3)
#eval Scan.both (Sparse.band (trial 41) 0 64) 19

end Probe19
