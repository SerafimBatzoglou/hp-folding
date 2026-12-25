import Std

/-!
Kernel-checked arithmetic for Section 10. Run with Lean 4.36.0.
The geometric estimates, complexity results and combinatorial reductions
are hypotheses here. Inequalities with fractional coefficients are
cleared of denominators. The triangular and FCC inequalities below
are homogeneous in the input counts, scores and losses. If U is fractional,
multiply ALL those inputs by 2 (triangular) or 4 (FCC), including n = gP
and x = jP. Leave P, w, q, M, F, A, T and other coefficients unchanged.
There is no reference to the solution libraries.
-/
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace HPFour

-- Compare (8 - 5√2)/4 with 23/100 by squaring 708/100 > 5√2.
theorem sourceChecks :
    708^2 > 2 * 500^2 ∧ 23*9 > 2*100 ∧ 1024^2 = 2^20 ∧
    10*(1024^2 + 12*1025^2) < 131*1024^2 ∧
    500*3*2*10 > 25*9*131 ∧
    2*3+3+4+4 = 17 ∧ 6*6-9 = 27 := by decide +kernel

theorem clauseCounts {s v f q m g : Nat} (hs : 0 < s) (lo : 3*s ≤ v)
    (hi : 1024^2*v ≤ 3*1025^2*s) (loops : 1024*(s+4*v) ≤ 1024*f+4*v)
    (edges : f ≤ s+4*v) (part : q = 4*v+6*s) (triples : m = 8*v+17*s)
    (graph : g = 27*m+6*q) :
    12*s < f ∧ 10*f < 131*s ∧ 4*v ≤ f ∧ g < 1219*s ∧
    40*m = 15*q+260*v+590*s ∧ 1370*s ≤ 260*v+590*s ∧
    260*v+590*s < 1372*s := by omega

theorem clauses {s f u : Nat} (hs : 0 < s) (size : 10*f ≤ 131*s)
    (sound : 2*3*s ≤ 25*9*u) : f < 500*u := by omega

theorem matching {s a changes : Nat} (hs : 0 < s)
    (cut : 23*changes ≤ 200*a) (rounded : 3*s ≤ 25*(a+changes)) :
    s < 81*a := by omega

theorem packing {s a j g I B : Nat} (hard : s < 81*a)
    (rims : 6*a ≤ 3*I+B) (uncovered : I+B = 3*j)
    (size : g ≤ 1219*s) : 6*g < 10^6*j := by omega

-- Section 10.1. A face index ij is written 10*i+j. Each edge
-- weight is shifted by 6. At a V face the required sum after shifting
-- is 18 (three incident U) or 11 (two incident U at the rim).
-- Base 100 keeps the balances independent, since each is at most 27.
private def rim : List Nat :=
  [1,2,10,12,20,21,23,24,32,34,42,43,45,40,54,50,4,5]

private def us : List Nat :=
  [2,3,4,5,11,12,13,14,15,20,21,24,25,30,31,33,34,35,40,41,42,43,50,51,52,53,55]

private def contribution (ij pair : Nat) : Nat :=
  let i := ij / 10
  let j := ij % 10
  let u := (i+1)%6
  let v := (j+1)%6
  let a := pair/10
  let b := pair%10
  a*100^(10*u+j) + b*100^(10*i+v) + (18-a-b)*100^(10*u+v)

private def checkRow (missing x y z : Nat) : Bool :=
  let digits := (x*10^18+y)*10^18+z
  let pairs := (List.range 27).map (fun k => digits / 100^(26-k) % 100)
  let sums := (us.zipWith contribution pairs).sum
  let holes := [missing/10000, missing/100%100, missing%100]
  pairs.all (fun p => decide (9 ≤ p/10 + p%10)) &&
    (List.range 36).all (fun k =>
      let ij := 10*(k/6)+k%6
      let target := if rim.contains ij then 11 else
        if [11,33,55].contains ij then 0 else 18
      holes.contains ij || sums / 100^ij % 100 == target)

theorem torusBalances :
    checkRow 10210 576666546666564749 655657665664667666 658385856393957655 = true ∧
    checkRow 10220 576666666676665645 756557596664666767 667375764593957655 = true ∧
    checkRow 11012 947566645976665649 666757665666667666 657575756485657555 = true ∧
    checkRow 11220 857566665976665645 666757586666666767 667575664585667555 = true := by
  decide +kernel

theorem squareCounts :
    33*(3-1) ≥ 36+3 ∧ 39+33*4 = 171 ∧
    4*(2*12999^2+2*10999^2+11999^2) > 2800*1000^2 ∧
    4*30*8499^2 > 8400*1000^2 ∧
    101*4001 ≤ 145*2800 ∧ 101*689 ≤ 25*2800 := by decide +kernel

theorem squareSize {s t m G U : Nat} (hs : 0 < s)
    (lo : 1370*s ≤ t) (hi : t ≤ 1372*s)
    (mobile : m = 3*(39+33*t)) (pad : G ≤ 5*m+1)
    (cost : U = 2*(10*G+4*(171*s)+2*m)) :
    135630*s ≤ m ∧ m ≤ 135945*s ∧ U < 14200000*s := by omega

theorem brackets {s m H G Δ : Nat} (mobile : 135630*s ≤ m)
    (guard : 5*m ≤ G) (small : 672*Δ < s)
    (paths : G ≤ H + (2*171*s+m) + 2*Δ) :
    2*(2*171*s+m)+3*Δ < G ∧ 2*(G+171*s+2) < 3*H ∧
    2*(G+m+2*171*s+10*Δ) < G+2*H := by omega

theorem omissions {l r a b c d skipped Δ : Nat}
    (one : a ≤ 2*r) (two : c ≤ 2*l) (outer : b ≤ l+a) (other : d ≤ r+c)
    (deficit : l+r ≤ Δ) (shared : skipped ≤ l+r+b+d) :
    skipped ≤ 4*Δ := by omega

-- Two synchronized rows. A spacer index advances by the number of
-- intervals plus at most two skips, including both endpoint intervals.
theorem markOrder {i j a b s t : Nat} (order : i < j)
    (first : 3*i = a+s) (second : 3*j = b+t) (endSkips : t < 3) :
    a < b := by omega

theorem groupLoss {f₀ Δ x y l r lost : Nat} (omitted : f₀ ≤ 4*Δ)
    (wideLeft : 3*x ≤ f₀) (wideRight : 3*y ≤ f₀)
    (shortLeft : 3*l ≤ 6*f₀) (shortRight : 3*r ≤ 6*f₀)
    (pieces : lost ≤ x+y+l+r+10^6) : 3*lost ≤ 56*Δ+3*10^6 := by omega

-- a misses, dF,dT,dC deletions by kind, x,y free tokens and covers.
theorem freeArea {a dF dT dC x y : Nat}
    (area : 2800*x+8400*y ≤ 101*(4001+689*dF))
    (frames : a+2*dF ≤ dT+2*dC+x+2*y) :
    a ≤ 23*(dF+dT+dC)+145 := by omega

theorem square {s a U Δ : Nat} (size : 2^45 ≤ s) (hard : s < 81*a)
    (ceiling : U ≤ 14200000*s)
    (decode : 672*Δ < s → 3*a ≤ 23*(56*Δ+3*10^6)+3*145) :
    2*U < 10^12*Δ := by
  by_cases h : 672*Δ < s
  · have := decode h
    omega
  · omega

theorem syncAlphabet :
    16*27*8^3 < 3*(4*96*7^3-27*8^3) ∧
    2*(27^2*8^3)^3 < (4^2*7^3*96)^3 ∧
    2*240+1 < 500 ∧ 229+6+1 < 240 := by decide +kernel

theorem syncLoss {n matched L : Nat} (omissions : n = matched+L)
    (spans : 3*matched ≤ 2*n) : n ≤ 3*L := by omega

-- Units of 1/1000. Allow a unit for the error outside [0,1].
theorem delayChecks :
    220+880+220 = 1320 ∧ 250+220+500+1 ≤ 986 ∧ 250 ≥ 220+14+1 ∧
    1100+1001 ≤ 1150+986 ∧ 1150+14 ≤ 220+980 ∧
    1320 ≥ 250+1000+70 ∧ 1150 ≥ 1000+150 ∧ 1150+150 ≤ 1320 := by decide +kernel

-- Offsets and gamma in units of 10^-8. The error at a variable
-- may extend by one unit past either nominal endpoint.
theorem delayObstruction {lo hi u γ : Int}
    (cases :
       (lo = -22000000 ∧ hi = 22000000 ∧ u = -25000000 ∧ -1 ≤ γ ∧ γ ≤ 50000000) ∨
       (lo = -22000000 ∧ hi = 22000000 ∧ u = 25000000 ∧ 50000000 ≤ γ ∧ γ ≤ 100000001) ∨
       (lo = 22000000 ∧ hi = 110000000 ∧ u = 115000000 ∧ 98000000 ≤ γ ∧ γ ≤ 100000001)) :
    hi-lo ≤ 88000000 ∧ -98600000 ≤ u-hi-γ ∧ u-lo-γ ≤ -1400000 := by omega

def cost (i : Nat) := 4*i+6
def topDisk := 88+4*5*2+4*6
def topWall := topDisk+2*6*96

theorem diskCounts {v s f rows cols k b : Nat} (hf : 2^45 ≤ f)
    (mix : 12*s ≤ f) (vertices : 4*v ≤ f) (dummy : rows ≤ 2*f+s+1)
    (number : cols = 3*(v+f+s))
    (banks : k = 8*((f+7999)/8000)) (floorCount : b = (f+999)/1000) :
    cols ≤ 4*f ∧ 2*(cols+rows+2*b) ≤ 13*f ∧
    8*(cols+4*f+3*s) ≤ 66*f ∧ 1000*22*k ≤ 44*f ∧
    f ≤ 1000*k ∧ f ≤ 1000*b := by omega

theorem triangularCounts :
    topDisk = 152 ∧ topWall = 1304 ∧
    44*cost 88+1000*(13*cost topWall+66*cost topDisk) < 1000*120000 := by decide +kernel

-- All counts doubled if necessary. L,J are omitted wall and disk markers.
theorem markers {D E Δ L J : Nat} (loss : 2*Δ = 2*D+E)
    (count : L+J ≤ 14*D+5*E) : L+J ≤ 14*Δ := by omega

theorem triangularCharges {Δ L J aX aT unpinned extra rows u : Nat}
    (omitted : L+J ≤ 14*Δ) (sync : aX+aT ≤ 3*L)
    (first : unpinned ≤ 2*aX+aT) (partners : 2*extra ≤ 8*aX+2*aT)
    (turns : rows ≤ 4*aT) (unsat : u ≤ 4*(unpinned+extra+J)+rows) :
    aX+aT ≤ 42*Δ ∧ u ≤ 1008*Δ := by omega

theorem triangular {f u U Δ : Nat} (hf : 0 < f) (hard : f < 500*u)
    (ceiling : U ≤ 120000*f)
    (decode : 44000*Δ < f → u ≤ 1008*Δ) :
    U < 10^11*Δ := by
  by_cases h : 44000*Δ < f
  · have := decode h
    omega
  · omega

def w : Nat := 736
def K : Nat := 4+6*w
def q : Nat := 216*w
def M : Nat := 10144
def F : Nat := 10^8*q*M
def A : Nat := 10^6*M
def T : Nat := 10^4*M*A
def C : Nat := 6*10^6

theorem codeChecks :
    64^8 = 2^48 ∧ 2^(8192+96) > 10^2400 ∧
    20*64^9 ≤ 2^64 ∧ 65^9 ≤ 2*64^9 ∧ 54 ≤ 2^(5*64) ∧
    2000*K ≤ 2^84 ∧ 2*F ≤ 2^84 ∧
    54*(2^192)^3 ≤ 2^582 ∧ 4*2^84+2*2^84*2^96 ≤ 2^192 ∧
    4+2*2^84 ≤ 2^(2*64) ∧
    4*2^582*2^96*2^46*2^10 ≤ 2^w ∧ 10*2^(96-46) > 2^48+1 ∧
    (324*36*2^(4096-46)+648*36)*10^10 < 2*2^4096 := by decide +kernel

def tube : Nat := 3*(2*8192+1)*(2*96+1)^2
def penalty := 9*tube

theorem cubicCounts :
    12 < K ∧ K < 10^6 ∧
    3*(42*w+16)+2*(50*w+16)+(110*w+48) = 336*w+128 ∧
    336*w+128+28 ≤ 56*K ∧
    2*300*8+32*30+1000 < 8192 ∧ 8*4+4+32+20 < 96 ∧
    10^7*(10^2400+10^1500)*10^22 < 4*10^3900 := by decide +kernel

-- At the first crossing the other lane requires width one at -b,
-- where the first lane allows it only if b > a. In the other direction
-- the first lane needs a one at a while the neighbor permits none up to b.
theorem widthOneConflict {a b : Nat} (left : 0 < b → b ≤ a → False)
    (right : 0 < a → a ≤ b → False) (ha : 0 < a) (hb : 0 < b) : False := by
  rcases Nat.le_total b a with h | h
  · exact left hb h
  · exact right ha h

-- X total excess, Z uncovered, t short centers, u centers touching overlaps.
theorem returns {X Z t u b : Nat} (short : t+X ≤ Z) (over : u ≤ 2*X)
    (uncovered : Z ≤ tube*b) :
    3*(t+u+tube*b) ≤ penalty*b := by
  unfold penalty tube at *
  omega

-- n = gP, x = jP, where j counts the missing triangles. ζ ≤ 2/10^10.
theorem cubic {n g x h Δ : Nat} (hard : 6*n < 10^6*x) (large : 10^2400*g ≤ n)
    (size : h ≤ 56*K*n)
    (decode : 10^10*x ≤ 10^10*(4*g+penalty*(2*Δ+36*g))+2*n) :
    4*h < 10^22*Δ := by
  unfold penalty tube K w at *
  omega

def defects := (5*C*T)^3
def failures := 48*(200*M+1)^2*(10*M^2)
def lengths := (5*F)^3

theorem clockChecks :
    q = 158976 ∧ q % 36 = 0 ∧ 2*5036 ≤ M ∧ 2*10001 ≥ M ∧
    5500+2 < 2*5000 ∧ 2*5500+2 < 3*5000 ∧ 2 < 36 := by decide +kernel

-- Two consecutive odd crossings. Even after shifting each PP row by
-- one, one or three receiving intervals cannot cover the distance.
theorem spacingCount {src dst k a b : Nat} (first : 10000 ≤ src)
    (last : src ≤ 11000) (lo : 5000*k ≤ dst) (hi : dst ≤ 5500*k)
    (x : a ≤ 2) (y : b ≤ 2) (offset : src+a = dst+b) :
    k = 2 := by omega

-- The base is the sum of the two ordinary widths. Both slabs know its
-- value from the shared phase. A pair can contain at most one special width.
theorem clockOffset {base a b x y : Nat} (dx : x ≤ 2) (dy : y ≤ 2)
    (equal : base+36*a+x = base+36*b+y) :
    a = b ∧ x = y := by omega

theorem flatChecks :
    M ≥ 10000 ∧ 4*(M-2)^2 > 3*M^2 ∧ 10000*M^2 > 4*(8*M+1)^2 ∧
    4*A*(1000*M) ≤ T ∧ 400*M+2 ≤ 1000*M := by decide +kernel

theorem fccCounts :
    F < 4*10^19 ∧
    10*3*(2*M+1) ≤ 2*50*M ∧ 10*2*(2*M+1) ≤ 100*M ∧
    74+2*7*11*5 ≤ 1000 ∧
    13*15*3*2*1000 ≤ 10^8 ∧ 13*15*3*4*56 ≤ 10^8 ∧
    10^8*(10^2400+10^1500)*10^87 < 24*10^3900 ∧
    100*A ≤ T ∧ 2*10^5*M+2*10^4*M < A ∧ A/200 = 5000*M ∧
    4*F+10^5*M+A+10^5*(101*T)+2 < 2*C*T ∧
    4*F+1000*M < 2*C*T ∧ 12*M+5*M < 30*M ∧
    2*(4+M*(M+6)+2*(M+2)+2)+2 ≤ 4*M^2 ∧
    2*(2*C*T+10*q*M)+1 ≤ 5*C*T ∧
    2*(2*F+5*q*M)+1 ≤ 5*F := by decide +kernel

theorem seedBound {h g Δ d : Nat} (large : 10^2400*q*M*g ≤ h)
    (close : 10^87*Δ ≤ 12*h) (seeds : d ≤ 4*Δ+100*M*g) :
    10^87*d ≤ 50*h := by
  unfold M q w at *
  omega

theorem axial {E intervals d : Nat}
    (blocks : intervals ≤ 48*(200*M+1)^2*d)
    (strip : E ≤ 10*M^2*intervals) : E ≤ failures*d := by
  unfold failures M at *
  omega

-- E counts middles failing a length test in a surviving chart.
-- Four losses per rejection and at least qM/4 witnesses per rejected packet.
theorem fcc {n g x h Δ d E : Nat} (hard : 6*n < 10^6*x) (large : 10^2400*g ≤ n)
    (hi : h ≤ 50*q*M*n)
    (seeds : d ≤ 4*Δ+100*M*g)
    (length : E ≤ failures*d)
    (decode : 10^10*q*M*x ≤
      10^10*16*(defects*d+lengths*E)+8*q*M*n) :
    12*h < 10^87*Δ := by
  unfold defects lengths failures C T A F M q w at *
  omega

-- For a spatial denominator L, B=U-c*h/L. A deficit strictly
-- above 2*c*h/L gives a no score below (1-1/L)*B when U ≤ c*h.
-- This formula clears the denominators and uses no rounded division.
theorem threshold (L U S cost : Nat) (one : 1 ≤ L) (cap : U ≤ cost)
    (low : L*S + 2*cost < L*U) :
    L^2*S + (L-1)*cost < (L-1)*L*U := by
  have step := Nat.mul_lt_mul_of_pos_left low (show 0 < L by omega)
  have aux := Nat.mul_le_mul_left L cap
  have h1 : (L-1)*L + L = L*L := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel one]
  have h2 : (L-1)*cost + cost = L*cost := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel one]
  have h3 := congrArg (fun z => z*U) h1
  simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_two, Nat.add_mul] at step h3
  rw [Nat.pow_two]
  omega

#print axioms torusBalances
#print axioms square
#print axioms triangular
#print axioms cubic
#print axioms fcc
#print axioms seedBound
#print axioms threshold
end HPFour
