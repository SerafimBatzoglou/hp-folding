module

public import FccHP.IterateBounds

/-! Start from an exact presentation of the accepted inputs. No gap hypothesis is needed. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

variable {B : System N} {W : Word N → Prop} {a b : ℚ}

structure Exact (B : System N) (W : Word N → Prop) : Prop where
  pos : 0 < N
  enough : N ≤ B.tests
  complete : ∀ c, W c → ∃ u, B.read u = c ∧ B.accepts u
  sound : ∀ u, B.accepts u → W (B.read u)

structure Good (B : System N) (W : Word N → Prop) (a : ℚ) : Prop where
  pos : 0 < N
  enough : N ≤ B.tests
  nonneg : 0 ≤ a
  complete : ∀ c, W c → ∃ u, B.read u = c ∧ B.accepts u
  close : (∃ c, W c) → ∀ u, ∃ c, W c ∧ a * diff c (B.read u) ≤ B.error u

theorem Exact.start (p : Exact B W) : Good B W (1/B.tests) := by
  refine ⟨p.pos,p.enough,div_nonneg zero_le_one (Nat.cast_nonneg _),p.complete,?_⟩
  rintro ⟨c,hc⟩ u
  let : Nonempty (Fin N) := ⟨⟨0,p.pos⟩⟩
  by_cases ok : B.accepts u
  · refine ⟨B.read u,p.sound u ok,?_⟩
    simpa [diff,Table.err,avg_const,System.error] using rate_nn B.src.graph u
  refine ⟨c,hc,?_⟩
  obtain ⟨i,hi⟩ := not_forall.mp ok
  have g : 0 < (B.src.graph.bad u).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rw [System.error,rate,Fintype.card_fin]
  apply (mul_le_of_le_one_right (div_nonneg zero_le_one (Nat.cast_nonneg _)) (diff_one c (B.read u))).trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt g) (by positivity)

theorem Good.weaken (p : Good B W a) (h : b ≤ a) (nn : 0 ≤ b) : Good B W b := by
  refine ⟨p.pos,p.enough,nn,p.complete,?_⟩
  intro yes u
  obtain ⟨c,hc,hb⟩ := p.close yes u
  exact ⟨c,hc,(mul_le_mul_of_nonneg_right h (diff_nonneg _ _)).trans hb⟩

theorem Good.step (p : Good B W a) (big : target 16 ≤ t) :
    Good (B.step t) W (Compare.next t a) := by
  have pos := (target_positive _).trans_le big
  refine ⟨p.pos,(size_step B p.pos p.enough pos).1,le_min (mul_nonneg (by norm_num) p.nonneg) (div_nonneg zero_le_one (Nat.cast_nonneg _)),?_,?_⟩
  · intro c hc
    obtain ⟨u,e,ok⟩ := p.complete c hc
    exact ⟨B.raise t u,(B.raise_bits t u).trans e,B.raise_ok pos u ok⟩
  intro yes u
  obtain ⟨c,hc,hb⟩ := p.close yes (B.lower t u)
  exact ⟨c,hc,B.lower_bound p.pos p.enough big u p.nonneg c hb⟩
end FccHP.Iterate
