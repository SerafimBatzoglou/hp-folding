module

public import CubicHP.Replace

/-! Concatenate exact-length replacement wires in the original order.
The budget increases by one fixed amount per anchor interval. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

def Next (A : Finset ℕ) (a b : ℕ) :=
  a ∈ A ∧ b ∈ A ∧ a < b ∧ ∀ i ∈ A, i ≤ a ∨ b ≤ i

def Spaced (A : Finset ℕ) (m : ℕ) :=
  ∀ a b, Next A a b → b = a+1 ∨ a + cutoff m ≤ b

def below (A : Finset ℕ) (n : ℕ) := A.filter (· < n)

theorem prev {A : Finset ℕ} {b : ℕ} (z : 0 ∈ A) (h : b ∈ A) (p : 0 < b) :
    ∃ a, Next A a b := by
  have ne : (below A b).Nonempty := ⟨0,Finset.mem_filter.mpr ⟨z,p⟩⟩
  let a := (below A b).max' ne
  obtain ⟨ha,lt⟩ := Finset.mem_filter.mp (show a ∈ below A b from Finset.max'_mem _ _)
  refine ⟨a,ha,h,lt,fun i hi => ?_⟩
  by_cases e : i < b
  · exact .inl (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hi,e⟩))
  exact .inr (le_of_not_gt e)

theorem Next.rank {A : Finset ℕ} {a b : ℕ} (h : Next A a b) :
    (below A a).card + 1 ≤ (below A b).card := by
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨p,q⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨p,q.trans h.2.2.1⟩
  intro r
  have k := r (show a ∈ below A b from Finset.mem_filter.mpr ⟨h.1,h.2.2.1⟩)
  exact (lt_irrefl a) (Finset.mem_filter.mp k).2

namespace Layout
variable {m n : ℕ} {v : Track} {A : Finset ℕ} (L : Layout m v A)

theorem sequence (w : Original v n) (z : 0 ∈ A) (s : Spaced A m)
    (b : ℕ) (le : b ≤ n) (mem : b ∈ A) :
    ∃ u, Trace (L.region 0 b) (L.place 0) (L.place b) b u ∧ Simple u b ∧
      Short ((below A b).card * cutoff m) (steps u b) ∧
      ∀ i ∈ A, i ≤ b → u i = L.place i := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases pos : 0 < b
    · obtain ⟨a,h⟩ := prev z mem pos
      obtain ⟨p,q,ab,between⟩ := h
      obtain ⟨u,P,up,us,keep⟩ := ih a ab (ab.le.trans le) p
      have t : Next A a b := ⟨p,q,ab,between⟩
      obtain ⟨y,Q,yp,ys⟩ := L.gap_wire w le p q (s _ _ t)
      have e := P.finish.trans Q.start.symm
      have len := Nat.add_sub_of_le ab.le
      refine ⟨paste u a y,?_,?_,?_,?_⟩
      · have d := (P.append Q).mono (Set.union_subset (L.region_sub le_rfl ab.le)
          (L.region_sub (Nat.zero_le a) le_rfl))
        rw [len] at d
        exact d
      · have d := up.append P Q yp (fun _ => L.region_join w le)
        rw [len] at d
        exact d
      · have d := steps_paste e (b-a)
        rw [len] at d
        rw [d]
        apply (us.append ys).mono
        simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (cutoff m) t.rank
      intro i hi ib
      rcases between i hi with ia|bi
      · exact (paste_left _ _ _ ia).trans (keep i hi ia)
      have eq := paste_right e (b-a)
      rw [len] at eq
      rw [le_antisymm ib bi,eq,Q.finish]
    have : b = 0 := by omega
    subst b
    have h : L.place 0 ∈ L.region 0 0 := .inl ⟨0,le_rfl,le_rfl,L.active z,rfl⟩
    exact ⟨_,Trace.zero h,fun _ _ _ _ _ => by omega,⟨[],Nat.zero_le _,rfl⟩,
      fun i _ hi => by rw [show i = 0 by omega]⟩

end Layout
end CubicHP.Ratio.Grid
