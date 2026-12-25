import SquareFold.SoloTest

/-! Exploration only. This file is outside the library and supplies
no proof terms. Report rows passing the outer filters, either without
the dense test hypotheses [N,L,W,a,b,q], or after failing to exclude
the mark tuple [N,L,W,a,b,q,r,l,J,H,M,B,D]. Count equal populations
only once. -/
open SquareFold.Middle
namespace ProbeSolo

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
        if 7 ≤ q ∧ q+2 ≤ L-b ∧ H ≤ M ∧ b < a then
          (rng 0 z).flatMap fun r =>
            if pairedFlags N L T b a q (priorityR m M J q) r then [] else
            (rng (max 0 ((D+3)/4-q)) z).filterMap fun l =>
              if soloReject W q (N-a) (L-b) (2*b-L) B H M l r (N-q-r) (L-q-l)
              then none else some [N,L,W,a,b,q,r,l,J,H,M,B,D]
        else [[N,L,W,a,b,q]]
def details (i : Fin 292) :=
  let m : ℤ := ((SquareFold.entry i).1-1)/2
  let n : ℤ := (SquareFold.entry i).1/2
  let W : ℤ := (SquareFold.entry i).2
  detail m m n W ++ (if n==m then [] else detail m n m W)

#eval ([30,29,25,23]:List (Fin 292)).map fun i =>
  let x := details i
  (i.val,x.length,x.filter (fun z => z.length == 6),x.take 3)
end ProbeSolo
