import SquareFold.TwinScan
/-! Diagnostic only. Six entries identify a row outside the
detailed test hypotheses [N,L,W,a,b,q]. Thirteen record an unresolved
tuple [N,L,W,a,b,q,r,l,J,H,M,B,D]. No proof reads this output. -/
open SquareFold.Middle
namespace ProbeTwin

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
              if twins W q (N-a) (L-b) (2*b-L) B H M l r (N-q-r) (L-q-l)
              then none else some [N,L,W,a,b,q,r,l,J,H,M,B,D]
        else [[N,L,W,a,b,q]]
def details (i : Fin 292) :=
  let m : ℤ := ((SquareFold.entry i).1-1)/2
  let n : ℤ := (SquareFold.entry i).1/2
  let W : ℤ := (SquareFold.entry i).2
  detail m m n W ++ (if n==m then [] else detail m n m W)


#eval ([21,19,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,290,291]:List (Fin 292)).map fun i =>
  let y := details i
  (i.val,y.length,(y.filter (fun z => z.length == 6)).length,y.take 2)
end ProbeTwin
