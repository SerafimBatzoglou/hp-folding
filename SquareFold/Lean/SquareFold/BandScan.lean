module

public import SquareFold.CurveTest

/-! Decompose one large reduction into independent mark intervals. -/
@[expose] public section
namespace SquareFold.Middle

theorem between_intro {lo hi : ℤ} {p : ℤ → Bool}
    (h : ∀ i, lo ≤ i → i ≤ hi → p i = true) : allBetween lo hi p = true := by
  apply List.all_eq_true.mpr
  intro n m
  have := List.mem_range.mp m
  exact h _ (by omega) (by omega)

namespace Scan
variable {m N L T b a : ℤ} {reject : ChargeTest}

def band (reject : ChargeTest) (lo hi : ℤ) : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let U := surplusCap J
  decide (529 < 12*J ∨ 4*U < v L T b a) ||
    (decide ((T+1)/2 ≤ m ∧ b < a ∧ U/2 ≤ 64) &&
      allBetween (max lo (max 0 ((v L T b a+7)/8))) (min hi (U/2))
        (chargeRow reject m N L T b a J))

theorem specialize {test : Filters.Test} (ok : checked test m N L T = true)
    (hb : (L+1)/2 ≤ b) (h' : b ≤ (T-1)/2)
    (ha : start m N L T b ≤ a) (ha' : a ≤ min N (last L T b)) :
    test m N L T b a = true :=
  between (between (Bool.and_eq_true_iff.mp ok).2 hb h') ha ha'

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
    checked (chargeTest reject) m N L T = true := by
  obtain ⟨l,r,_,_,init⟩ := ok 0 (by decide) (by decide)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(Bool.and_eq_true_iff.mp init).1,between_intro fun b hb h' =>
    between_intro fun a ha ha' => ?_⟩
  have z := specialize init hb h' ha ha'
  simp only [band,chargeTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z ⊢
  rcases z with bad|⟨⟨size,order,cap⟩,_⟩
  · exact Or.inl bad
  by_cases bad : 529 < 12*j m N L T b a ∨ 4*surplusCap (j m N L T b a) < v L T b a
  · exact Or.inl bad
  right
  refine ⟨⟨size,order⟩,between_intro ?_⟩
  intro q lo hi
  obtain ⟨s,t,u,v',e⟩ := ok q (by omega) (by omega)
  have f := specialize e hb h' ha ha'
  simp only [band,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at f
  exact between (f.resolve_left bad).2 (max_le u lo) (le_min v' hi)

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
    checked (chargeTest reject) m N L T = true :=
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

end Scan
end SquareFold.Middle
