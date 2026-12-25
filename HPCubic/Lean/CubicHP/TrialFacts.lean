module

public import CubicHP.Trial

/-! Rules for the difference-bound proof. Every rule checks its
side conditions at the literal arguments used in the proof. Offsetting
a difference by 1024 keeps all wire values natural. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan.Chain.Trial

variable {n s : ℕ} (t : Trial n s)

def fieldAt (f : ℕ) := match f with
  | 0 => t.b
  | 1 => t.v
  | 2 => t.e
  | _ => t.w

def R (f i j a : ℕ) : Prop := t.fieldAt f j + 1024 ≤ t.fieldAt f i + a

theorem joinR (r f i k j a b : ℕ) (x : t.R f i k a) (y : t.R f k j b)
    (h : (a+b == r+1024) = true) : t.R f i j r := by
  have := eq_of_beq h
  unfold R at *
  omega

theorem conflict (f i j a b : ℕ) (x : t.R f i j a) (y : t.R f j i b)
    (h : decide (a+b < 2048) = true) : False := by
  have := of_decide_eq_true h
  unfold R at *
  omega

theorem fork (f i j a b : ℕ) (x : t.R f i j a → False) (y : t.R f j i b → False)
    (h : (a+b == 2047) = true) : False := by
  have := eq_of_beq h
  by_cases z : t.R f i j a
  · exact x z
  apply y
  unfold R at *
  omega

def initOk (n s r f i j : ℕ) : Bool :=
  decide (i ≤ n ∧ j ≤ n ∧ (
    (i=j ∧ 1024 ≤ r) ∨
    (f=0 ∧ ((i < j ∧ 1162 ≤ r) ∨ (j < i ∧ 1024+j ≤ r+i+(if j=0 then 1 else 0)))) ∨
    (f=1 ∧ ((i=n ∧ j=0 ∧ 1024 ≤ s+r) ∨ (1024+s ≤ r) ∨ (j < i ∧ 1024 ≤ r))) ∨
    (f=2 ∧ ((i=n ∧ j=0 ∧ 1024 ≤ 10*s+r) ∨ (1714 ≤ r) ∨ (j < i ∧ 1024+j ≤ r+i)))))

theorem initR (r f i j : ℕ) (h : initOk n s r f i j = true) : t.R f i j r := by
  unfold initOk at h
  obtain ⟨a,b,p⟩ := of_decide_eq_true h
  clear h
  unfold R
  rcases p with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · omega
  · change t.b j+1024 ≤ t.b i+r
    rcases h with h|⟨z,_⟩
    · have := t.site_bound b
      omega
    · have := t.order z a
      omega
  · change t.v j+1024 ≤ t.v i+r
    have := t.zero
    have := t.last
    rcases h with ⟨u,z,_⟩|h|⟨z,_⟩
    · subst i j; omega
    · by_cases u : j = n
      · subst j; omega
      · have := t.order (show j < n by omega) le_rfl
        omega
    · have := t.order z a
      omega
  · change t.e j+1024 ≤ t.e i+r
    have := t.zero
    have := t.last
    rcases h with ⟨u,z,_⟩|h|⟨z,_⟩
    · subst i j; omega
    · have := t.capacity b
      have := t.site_bound b
      omega
    · have := t.order z a
      omega

theorem wideR (r j a : ℕ) (x : t.R 0 j (j-1) a)
    (h : decide (0 < j ∧ j ≤ n ∧ 1024 ≤ r+(if a ≤ 1022 then 1 else 0)) = true) :
    t.R 3 j (j-1) r := by
  obtain ⟨p,q,u⟩ := of_decide_eq_true h
  change t.b (j-1)+1024 ≤ t.b j+a at x
  change t.w (j-1)+1024 ≤ t.w j+r
  have g := t.gap p q
  split_ifs at * <;> omega

theorem siteR (r j a b : ℕ) (x : t.R 2 j 0 a) (y : t.R 3 j 0 b)
    (h : decide (j ≤ n ∧ 5*(1023-r)/3*3 + a + 2*b < 3072+6*j) = true) :
    t.R 0 j 0 r := by
  obtain ⟨p,q⟩ := of_decide_eq_true h
  have := t.capacity p
  have := t.zero
  simp only [R,fieldAt] at x y ⊢
  omega

theorem massR (r j a b : ℕ) (x : t.R 0 0 j a) (y : t.R 3 j 0 b)
    (h : decide (j ≤ n ∧ 3*(5*(a-1024)/3)+2*b ≤ r+1024+6*j) = true) :
    t.R 2 0 j r := by
  obtain ⟨p,q⟩ := of_decide_eq_true h
  have := t.capacity p
  have := t.zero
  simp only [R,fieldAt] at x y ⊢
  omega

theorem prefixR (r j a : ℕ) (x : t.R 1 0 j a)
    (h : decide (j<n ∧ 1025 ≤ r ∧ 10*(a-1024)+1023 ≤ r) = true) :
    t.R 2 0 j r := by
  obtain ⟨p,q,u⟩ := of_decide_eq_true h
  have := t.prior_limit p
  have := t.zero
  simp only [R,fieldAt] at x ⊢
  omega

theorem scoreR (r j a : ℕ) (x : t.R 2 j 0 a)
    (h : decide (j<n ∧ a<1023 ∧ 10*(1023-r)+a ≤ 1024) = true) :
    t.R 1 j 0 r := by
  obtain ⟨p,q,u⟩ := of_decide_eq_true h
  have := t.prior_limit p
  have := t.zero
  simp only [R,fieldAt] at x ⊢
  omega

theorem threeR (r a b c : ℕ) (x : t.R 0 1 2 a) (y : t.R 0 2 3 b) (z : t.R 1 0 3 c)
    (h : decide (3 ≤ n ∧ n<11 ∧ a≤1025 ∧ b≤1025 ∧ c≤1030 ∧ 1081≤r) = true) :
    t.R 2 0 3 r := by
  obtain ⟨p,q,u⟩ := of_decide_eq_true h
  have := t.zero
  have := t.order (by decide : 1<2) (by omega)
  have := t.order (by decide : 2<3) p
  simp only [R,fieldAt] at x y z ⊢
  have := t.triple p q (by omega) (by omega) (by omega)
  omega

end CubicHP.Ratio.LocalPlan.Chain.Trial
