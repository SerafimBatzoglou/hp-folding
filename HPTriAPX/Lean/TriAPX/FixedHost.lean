module
public import TriAPX.GeneratedHost

/-! A fixed alphabet and separating threshold for each degree and
inverse source gap. The word map uses no assignment or drawing. -/
@[expose] public section
namespace TriAPX.Patch

theorem Single.inventory (A : Single) :
    0 < ceiling A.word ∧ ceiling A.word ≤ upperRate A.D.bound*A.n :=
  ⟨(A.P.inventory A.U A.count).nonzero,(A.P.inventory A.U A.count).linear⟩

private theorem low {d g b n U S : ℕ} (large : 1 < gapFactor d g b)
    (cap : S ≤ U) (lin : U ≤ upperRate b*n) (loss : n ≤ 164*d*g*(U-S)) :
    gapFactor d g b*S ≤ (gapFactor d g b-1)*U := by
  have t : U ≤ gapFactor d g b*(U-S) := by
    apply lin.trans
    apply (Nat.mul_le_mul_left (upperRate b) loss).trans
    unfold gapFactor
    exact le_of_eq (by ring)
  have := Nat.mul_le_mul_left (gapFactor d g b) cap
  have := Nat.mul_le_mul_right U (show 1 ≤ gapFactor d g b by omega)
  rw [Nat.mul_sub] at t
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem Single.decoded (A : Single) {d g : ℕ} (bound : A.F.Bounded d)
    (fraction : 1 ≤ g) (period : 1936*d*g ≤ A.period) (f : Fold A.word)
    (accept : highScore f (gapFactor d g A.D.bound)) :
    g*(failures A.F (A.decode f)).card < A.n := by
  by_contra! h
  have t := gap_arithmetic A.pos period h (A.sound bound f)
  exact absurd accept (not_lt.mpr (low (gapFactor_large bound.1 fraction)
    (f.score_le_ceiling A.isolated) A.inventory.2 t))

structure GapParameters where
  d : ℕ
  g : ℕ
  degree : 1 ≤ d
  fraction : 1 ≤ g

namespace GapParameters
variable (G : GapParameters) {v n : ℕ}

def period := 1936*G.d*G.g
theorem positive : 0 < G.period := Nat.mul_pos (Nat.mul_pos (by decide) G.degree) G.fraction
def labels : DiskLabels := ⟨Code.palette,1,G.period,G.positive,.plain⟩
def K := gapFactor G.d G.g G.labels.bound
theorem large : 1 < G.K := gapFactor_large G.degree G.fraction

variable (F : Formula v n) (live : 1 ≤ n) (sorted : F.Sorted)
include live sorted in
def host : Single := ⟨v,n,F,live,sorted,G.period,G.positive,.plain⟩

def word := (G.host F live sorted).word
def decode (f : Fold (G.word F live sorted)) : Assignment v := (G.host F live sorted).decode f

theorem shape : Isolated (G.word F live sorted) ∧ 0 < ceiling (G.word F live sorted) ∧
    ceiling (G.word F live sorted) ≤ upperRate G.labels.bound*n :=
  ⟨(G.host F live sorted).isolated,(G.host F live sorted).inventory⟩

theorem no (bound : F.Bounded G.d) (far : F.Far G.g) :
    Below (G.word F live sorted) G.K :=
  (G.host F live sorted).below bound G.fraction le_rfl far

theorem transfer (bound : F.Bounded G.d) (f : Fold (G.word F live sorted))
    (accept : highScore f G.K) :
    G.g*(failures F (G.decode F live sorted f)).card < n :=
  (G.host F live sorted).decoded bound G.fraction le_rfl f accept

end GapParameters
end TriAPX.Patch
