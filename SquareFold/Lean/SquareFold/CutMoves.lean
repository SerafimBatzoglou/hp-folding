module

public import SquareFold.CutClose
public import SquareFold.Moves

/-! Each elementary lane has one possible crossing column per cut. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Rung

variable {d e h x a b : ℤ} {F I G J F' I' G' J' : Prop}

theorem rise_narrow (a k d : ℤ) (ha : 0 ≤ a) : Narrow (rise a k) d 1 := by
  intro y
  refine ⟨{if y=k+1 then -a else 0},by simp,?_⟩
  intro i _ _ c
  rw [Finset.mem_singleton]
  unfold Cross rise at c
  unfold rise
  split_ifs at c ⊢ <;> simp at c ⊢ <;> omega

theorem bend_narrow (a d : ℤ) : Narrow (bend a) d 1 := by
  intro y
  refine ⟨{-a},by simp,?_⟩
  intro i _ _ c
  rw [Finset.mem_singleton]
  unfold Cross bend at c
  unfold bend
  split_ifs at c ⊢ <;> simp at c ⊢ <;> omega

theorem link_narrow (hd : 2 ≤ d) (even : d%2=0) (F : Prop) [Decidable F] :
    Narrow (link d hd even F).path d 1 := by
  unfold link
  split <;> apply rise_narrow <;> omega

theorem hook_narrow (ha : 3 ≤ a) (hb : 3 ≤ b) (oa : a%2=1) (ob : b%2=1) :
    Narrow (hook a b ha hb oa ob).path (a+b) 1 := by
  unfold hook
  dsimp only
  apply narrow_stack <;> apply rise_narrow <;> omega

theorem Bounded.pair_of {l : Arm d h F G} {r : Arm e h I J}
    (u : Narrow l.path d 1) (v : Narrow r.path e 1) : Bounded (pair l r) 1 :=
  ⟨u,v⟩

theorem Bounded.changed {p : Layer d e h 0 F I G J} (b : Bounded p 1)
    {f : F → F'} {i : I → I'} {g : G' → G} {j : J' → J} :
    Bounded (p.change f i g j) 1 := b

theorem Bounded.rev {p : Layer d e h 0 F I G J} (b : Bounded p 1) :
    Bounded p.reverse 1 := ⟨b.2,b.1⟩

theorem prepare_bounded (I : Prop) [Decidable I]
    (hd : 2 ≤ d) (he : 2 ≤ e) (par : d%2 = e%2)
    (permit : e%2 = 1 ∨ e=2 ∨ I ∨ 4 ≤ d) :
    Bounded (prepare d e I hd he par permit).2 1 := by
  let Q := fun p : (Σ h : ℤ, Layer d e h 0 False I (2 < (2:ℤ)) True) => Bounded p.2 1
  change Q (prepare d e I hd he par permit)
  unfold prepare
  by_cases odd : e%2 = 1
  · rw [dite_eq_left odd]
    dsimp only [Q]
    apply Bounded.changed
    apply Bounded.pair_of <;> apply rise_narrow <;> omega
  by_cases both : 4 ≤ d ∧ 4 ≤ e
  · rw [dite_eq_right odd,dite_eq_left both]
    dsimp only [Q]
    apply Bounded.changed
    apply Bounded.pair_of <;> apply rise_narrow <;> omega
  rw [dite_eq_right odd,dite_eq_right both]
  dsimp only [Q]
  apply Bounded.changed
  apply Bounded.pair_of <;> apply link_narrow

theorem slideR_bounded (hd : 2 ≤ d) (he : 2 ≤ e) (ed : d%2 = 0) (ee : e%2 = 0) :
    Bounded (slideRight d e hd he ed ee) 1 :=
  ⟨bend_narrow _ _,bend_narrow _ _⟩

theorem slideL_bounded (hd : 2 ≤ d) (he : 2 ≤ e) (ed : d%2 = 0) (ee : e%2 = 0) :
    Bounded (slideLeft d e hd he ed ee) 1 :=
  ⟨bend_narrow _ _,bend_narrow _ _⟩

end SquareFold.Sweep
