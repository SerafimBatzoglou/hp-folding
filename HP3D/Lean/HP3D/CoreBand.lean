module

public import HP3D.GroupCounts

/-! One-based indices in the 37 affine offers of CORE_BAND. Each
unverified price is a proposition, not an assumption of the project. -/
@[expose] public section
namespace HP3D.Profile
set_option maxRecDepth 4096
noncomputable section

structure Stats where
  G : ℝ
  R : ℝ
  x : ℝ
  v : ℝ
  T : ℝ
  W : ℝ
  Y : ℝ
  F : ℝ
  Z : ℝ
  K : ℝ
  d : ℝ

namespace Stats

variable (z : Stats)

def D := z.R - z.Y - z.d
def U := (29380 - 2926*z.G - 4338*z.R - 4464*(z.x+z.v)) / 5876
def target := 3*z.U/4 + 1/100000

def returnPrice (p α ρ μ β η : ℝ) :=
  (p-α*(z.G+z.R)+ρ*z.R-μ*(z.R-z.Y)+β*z.F-η*z.d)/100000

def a := 2*z.R+z.T-z.G
def b := z.G-z.R-2*z.T+z.W
def c := z.T-z.W

def offer : ℕ → ℝ
  | 1 => (744-138*z.G-145*z.R)/200
  | 2 => (720-75*z.G-112*z.R)/200
  | 3 => (742-1570*z.G+1340*z.R+1530*z.T)/200
  | 4 => (543*(1-z.G-z.R)+828*z.R-15*(z.R-z.Y)-208*z.F)/128
  | 5 => (720-75*z.G-300*(z.R-z.c))/200
  | 6 => (714-72*z.G-112*z.R+10*z.T+75*z.Z)/200
  | 7 => (720-45*z.G-280*z.a-320*z.b-405*z.c)/200
  | 8 => z.returnPrice 443850 413500 200000 0 0 0
  | 9 => z.returnPrice 454319 408300 (-32500) 0 0 0
  | 10 => z.returnPrice 453677 408500 (-18750) 0 0 0
  | 11 => z.returnPrice 445770 413500 162000 0 0 0
  | 12 => z.returnPrice 464303 410460 (-7150) 800000 11590 0
  | 13 => z.returnPrice 461291 409840 (-13230) 540000 29180 0
  | 14 => z.returnPrice 456404 410470 (-27970) 94190 72230 0
  | 15 => z.returnPrice 455045 409010 (-33520) 28480 84910 0
  | 16 => z.returnPrice 454289 407880 (-34470) 0 83750 0
  | 17 => z.returnPrice 454279 407820 (-34570) 0 83940 0
  | 18 => z.returnPrice 456718 410680 (-25580) 118960 69930 0
  | 19 => (720-45*z.G-238*z.R-167*z.K)/200
  | 20 => (720-75*z.G-515*z.a-72*z.b-16*z.c)/200
  | 21 => z.returnPrice 463553 404480 (-8280) 336590 13220 534320
  | 22 => z.returnPrice 460402 408210 (-16330) 226420 34410 274020
  | 23 => z.returnPrice 464283 398890 (-6040) 363120 6300 729270
  | 24 => z.returnPrice 466081 384940 (-4650) 375510 0 1406860
  | 25 => z.returnPrice 465820 375000 (-5210) 364440 0 1800000
  | 26 => z.returnPrice 453687 412310 (-34230) (-19900) 81770 (-141300)
  | 27 => z.returnPrice 453019 412260 (-29360) (-18220) 62910 (-188070)
  | 28 => z.returnPrice 464126 404190 (-6830) 354680 10350 578720
  | 29 => z.returnPrice 465356 399990 (-3750) 392390 0 779200
  | 30 => z.returnPrice 456380 403110 79360 225990 0 508020
  | 31 => z.returnPrice 443712 413130 158750 (-72620) 0 (-76830)
  | 32 => 3*(5-z.G/2-3*(z.R+z.x+z.v)/4)/4 + (14/5)*(51/1000-z.x)
  | 33 => (35+12*z.G-9*z.x)/12
  | 34 => (149+50*z.G-60*z.x)/50
  | 35 => (205+9*z.G-157*z.R)/60
  | 36 => (49+6*z.G-37*z.R+28*z.Y+19*z.D)/15
  | 37 => (311+41*z.G-216*z.R+161*z.Y+106*z.D)/96
  | _ => 0

def low := 2793707483675000*z.G - 460858228065371 - 418829443200000*z.v
def high := 664680689 - 1087796875*z.G - 502200000*z.v - 365246875*z.Y - 242468750*z.D

theorem below (f : z.F ≤ z.Y) (g : z.F ≤ z.R - z.Y)
    (u : z.offer 4 < z.target) (w : z.offer 8 < z.target)
    (m : z.offer 32 < z.target) : 0 < z.low := by
  simp only [offer] at u w m
  unfold returnPrice at w
  unfold low
  unfold target U at u w m
  linarith only [f,g,u,w,m]

theorem above (h : z.offer 33 < z.target) (i : z.offer 36 < z.target)
    (j : z.offer 37 < z.target) : 0 < z.high := by
  simp only [offer] at h i j
  unfold high
  unfold target U at h i j
  linarith only [h,i,j]

end Stats

namespace Limit
open History
variable (L : Limit)

def stats : Stats := ⟨L.rate positive,L.rate start,L.rate missed,L.rate matched,
  freq L triple,freq L quadruple,freq L singleton,freq L streak,freq L isolated,
  freq L fourth,freq L longer⟩

theorem D_eq : L.stats.D = freq L two := by
  simp only [Stats.D,stats]
  linarith only [groups_split L]

theorem shortfall : L.Q < L.stats.target := by
  simp only [Stats.target,Stats.U,stats,L.split_long]
  linarith only [L.signed]

def Achieves (i : ℕ) := L.stats.offer i ≤ L.Q

theorem achieved33 : L.Achieves 33 := by
  rw [Achieves,Stats.offer]
  simp only [stats]
  linarith only [L.offer33]

theorem achieved34 : L.Achieves 34 := by
  rw [Achieves,Stats.offer]
  simp only [stats]
  linarith only [L.offer34]

theorem gap {i : ℕ} (h : L.Achieves i) : L.stats.offer i < L.stats.target :=
  lt_of_le_of_lt h L.shortfall

theorem lower_band (a : L.Achieves 4) (b : L.Achieves 8) (c : L.Achieves 32) :
    0 < L.stats.low := by
  apply Stats.below L.stats _ _ (L.gap (i:=4) a) (L.gap (i:=8) b) (L.gap (i:=32) c)
  · simp only [stats]
    exact History.first L
  · simp only [stats]
    exact History.second L

theorem upper_band (a : L.Achieves 36) (b : L.Achieves 37) :
    0 < L.stats.high := L.stats.above (L.gap L.achieved33) (L.gap a) (L.gap b)

theorem restricted (a : L.Achieves 4) (b : L.Achieves 8) (c : L.Achieves 32)
    (d : L.Achieves 36) (e : L.Achieves 37) :
    1649629500/10000000000 < L.rate positive ∧
      L.rate positive < 6110338284/10000000000 := by
  have u := L.lower_band a b c
  have v := L.upper_band d e
  rw [Stats.low] at u
  rw [Stats.high,L.D_eq] at v
  simp only [stats] at u v
  constructor <;> linarith only [u,v,(L.rate_bounds matched).1,History.nonneg L singleton,
    History.nonneg L two]

end Limit
end
end HP3D.Profile
