module

public import HP3D.RunSupply

/-! Soundness of an availability certificate with five nonnegative charges, positive weights and generator inequalities. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {f g : Price} {L : Limit}

def Valid (L : Limit) (f : Price) := ∃ v, Pays L f v ∧ 0 ≤ v
def Earns (L : Limit) (f : Price) := ∃ v, Pays L f v ∧ v ≤ L.Q

theorem Valid.add (hf : Valid L f) (hg : Valid L g) : Valid L (f+g) := by
  obtain ⟨x,a,b⟩ := hf
  obtain ⟨y,c,d⟩ := hg
  exact ⟨_,a.add c,add_nonneg b d⟩

theorem Valid.times (k : ℕ) (h : Valid L f) : Valid L ((k:ℝ) • f) := by
  obtain ⟨v,a,b⟩ := h
  exact ⟨_,a.scale _,mul_nonneg (by positivity) b⟩

theorem gr (L : Limit) : L.stats.R ≤ L.stats.G := by
  simp only [Limit.stats,(History.common L).2.1,(History.common L).1,History.freq]
  apply sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ ((History.law L).nonneg e)
  unfold History.begins
  by_cases h : History.pos e 6 = true <;> simp [h]
  split <;> norm_num

def leftFee (lo : ℕ) := (1000-(lo:ℝ)) • full - (1000:ℝ) • blocked
def rightFee (hi : ℕ) := (1000:ℝ) • blocked - (1000-(hi:ℝ)) • full

structure Fees where
  a : ℕ
  b : ℕ
  g : ℕ
  r : ℕ
  t : ℕ

def charge (lo hi : ℕ) (c : Fees) :=
  (c.a:ℝ) • leftFee lo + (c.b:ℝ) • rightFee hi +
    ((1000*c.g:ℕ):ℝ) • (G-R) + ((1000*c.r:ℕ):ℝ) • (R-T-F) + ((1000*c.t:ℕ):ℝ) • (T-F)

theorem Covers.fees {lo hi : ℕ} (h : Covers L lo hi) (c : Fees) :
    Valid L (charge lo hi c) := by
  obtain ⟨χ,C,v,a,b⟩ := h
  have v₁ : Valid L (leftFee lo) :=
    ⟨_,(v.all.scale _).sub (v.cut.scale _),sub_nonneg.mpr a⟩
  have v₂ : Valid L (rightFee hi) :=
    ⟨_,(v.cut.scale _).sub (v.all.scale _),sub_nonneg.mpr b⟩
  have v₃ : Valid L (G-R) := ⟨_,(gaps L).sub (groups L),sub_nonneg.mpr (gr L)⟩
  have v₄ : Valid L (R-T-F) := by
    refine ⟨_,((groups L).sub (trips L)).sub (streaks L),?_⟩
    simp only [sub_sub_cancel,Limit.stats]
    exact sub_nonneg.mpr (History.first L)
  have v₅ : Valid L (T-F) := by
    refine ⟨_,(trips L).sub (streaks L),?_⟩
    simp only [Limit.stats]
    exact sub_nonneg.mpr (History.second L)
  exact ((((v₁.times _).add (v₂.times _)).add (v₃.times _)).add (v₄.times _)).add (v₅.times _)

def mix (f : Price) : List (Price × ℕ) → Price
  | [] => 0
  | (p,w)::l => (w:ℝ) • (p-f) + mix f l

def Ready (L : Limit) (l : List (Price × ℕ)) :=
  ∀ b ∈ l, Earns L b.1 ∧ 0 < b.2

theorem negative {v : ℝ} (h : Pays L f v) (u : L.Q < v)
    (l : List (Price × ℕ)) (e : Ready L l) :
    ∃ z, Pays L (mix f l) z ∧ z ≤ 0 ∧ (l ≠ [] → z < 0) := by
  induction l with
  | nil => exact ⟨_,Pays.zero L,le_rfl,by simp⟩
  | cons b l ih =>
    obtain ⟨p,w⟩ := b
    obtain ⟨⟨y,t,k⟩,a⟩ := e _ List.mem_cons_self
    obtain ⟨z,r,m,_⟩ := ih fun b hb => e b (List.mem_cons_of_mem _ hb)
    have d : (w:ℝ)*(y-v) < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < w from a))
        (sub_neg.mpr (k.trans_lt u))
    exact ⟨_,((t.sub h).scale w).add r,add_nonpos d.le m,fun _ => add_neg_of_neg_of_nonpos d m⟩

theorem certify {v : ℝ} {lo hi : ℕ} (h : Pays L f v) (band : Covers L lo hi)
    (l : List (Price × ℕ)) (c : Fees) (ne : l ≠ []) (e : Ready L l)
    (ok : ∀ i : Gen, i.Valid → charge lo hi c i ≤ 1000 * mix f l i) : v ≤ L.Q := by
  by_contra! u
  obtain ⟨z,r,_,d⟩ := negative h u l e
  obtain ⟨y,t,k⟩ := band.fees c
  have a : y ≤ 1000*z := t.compare (r.scale 1000) ok
  linarith only [a,k,d ne]

end
end HP3D.Profile.Runs
