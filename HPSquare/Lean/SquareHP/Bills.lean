module

public import SquareHP.Clearance
public import SquareHP.Lengths

/-! Boundary bills for a three-row comparison. The program interface
    only specifies distances at numbered and ordinary positions. -/
@[expose] public section
namespace SquareHP.Rails

def signedCode (j u : ℕ) : ℤ :=
  let x : ℤ := j+1
  if u = 0 then x else if u = 1 then -x else if u = 2 then x^2 else -(x^2)

namespace Size
variable (s : Size) {l j u : ℕ}

def V (j u : ℕ) := s.codeWidth (signedCode j u)

theorem V_bounds (hj : j ≤ s.countF l) (u : ℕ) :
    249*s.scaleW ≤ 1000*s.V j u ∧ 1000*s.V j u ≤ 251*s.scaleW ∧ 3 ≤ s.V j u := by
  apply s.code_bounds hj
  unfold signedCode
  dsimp only
  split_ifs <;> simp

def tollWidth (outer : Bool) (v : ℤ) := if outer then 3*v else v

/-- The only allowed large spacers are the movements, guard links, outer
    activations, and the four prescribed numbers of each block. -/
def BoundaryRule (l : ℕ) (outer : Bool) (d : ℕ → ℕ) : Prop :=
  ∀ x, x+1 < s.width l → 118 < d x →
    (∃ a, special outer a ∧ x = slot s.baseLink (s.pitch l) a) ∨
    (∃ j, j ≤ s.countF l ∧ ∃ u, u ≤ 3 ∧ x = codePos s.baseLink (s.pitch l) j u ∧
        (d x : ℤ) ≤ tollWidth outer (s.V j u))

def InnerRule (l : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ j, j ≤ s.countF l → ∀ u, u ≤ 3 →
    (s.V j u)^2 - s.V j u ≤ (d (codePos s.baseLink (s.pitch l) j u) : ℤ)

end Size

namespace RankList
variable {n k : ℕ} (R : RankList n k) (d : ℕ → ℕ) {i : ℕ}

theorem budget (ok : i+1 < k) (e : ℤ) (pos : 0 ≤ e)
    (cost : ∀ x, R.Holds i x → 118 < d x → (d x : ℤ) ≤ e)
    (unique : ∀ x y, R.Holds i x → R.Holds i y → 118 < d x → 118 < d y → x = y) :
    (R.mass d i : ℤ) ≤ (n:ℤ)*118+e := by
  have a : (R.atCol i) ∈ R.spacers i :=
    Finset.mem_Ico.mpr ⟨le_rfl,R.strict i _ (by omega) ok⟩
  obtain ⟨x,m,b⟩ := (R.spacers i).exists_max_image d ⟨_,a⟩
  have h := (R.mem_spacers ok).mp m
  have bound : d x ≤ 118 + e.toNat := by
    by_cases g : 118 < d x
    · have := cost x h g
      omega
    · omega
  have other (y) (hy : R.Holds i y) (ne : y ≠ x) : d y ≤ 118 := by
    by_contra! large
    have := b y ((R.mem_spacers ok).mpr hy)
    exact ne (unique y x hy h large (by omega))
  have := R.upper d ok bound other
  omega

end RankList

namespace Window
open Size
variable {s : Size} {l k : ℕ} {G : Grid (s.width l) k} (W : Window G s.baseLink (s.pitch l))
  {outer : Bool} {r : Fin 5} {d : ℕ → ℕ} {u : ℕ}

theorem bill (rule : s.BoundaryRule l outer d) (p : u ≤ 3) (clear : ¬W.bad outer r u)
    {M : ℤ} (pos : 0 ≤ M)
    (cap : ∀ j, j ≤ s.countF l → ∀ v, v ≤ 3 → W.atSlot r u (number j v) →
      s.V j v ≤ M) :
    ((G r).mass d (W.idx u) : ℤ) ≤ s.ordinaryMass + tollWidth outer M := by
  have expensive (x) (h : (G r).Holds (W.idx u) x) (large : 118 < d x) :
      ∃ j, j ≤ s.countF l ∧ ∃ v, v ≤ 3 ∧ x = codePos s.baseLink (s.pitch l) j v ∧
        W.atSlot r u (number j v) ∧ (d x : ℤ) ≤ tollWidth outer (s.V j v) := by
    have ht := (G r).bound _ h.1
    rcases rule x (lt_of_le_of_lt h.2.2 ht) large with ⟨a,e,rfl⟩|⟨j,b,v,c,rfl,w⟩
    · exact False.elim (clear ⟨a,h,e⟩)
    · exact ⟨j,b,v,c,rfl,h,w⟩
  have lim := (s.bounds l).2
  apply le_trans _ (show (s.width l:ℤ)*118 + tollWidth outer M ≤
      s.ordinaryMass + tollWidth outer M by unfold ordinaryMass; omega)
  apply (G r).budget d (W.ok u p) _ (by unfold tollWidth; split <;> omega)
  · intro x h large
    obtain ⟨j,b,v,c,_,y,e⟩ := expensive x h large
    have := cap j b v c y
    unfold tollWidth at *
    split_ifs at * <;> omega
  · intro x y hx hy a b
    obtain ⟨i,_,v,_,rfl,x',_⟩ := expensive x hx a
    obtain ⟨j,_,z,_,rfl,y',_⟩ := expensive y hy b
    exact congrArg (slot s.baseLink (s.pitch l)) (W.unique p x' y')

theorem exact_bill (rule : s.BoundaryRule l outer d) (p : u ≤ 3) (clear : ¬W.bad outer r u)
    {j : ℕ} (hj : j ≤ s.countF l) (x : W.atSlot r u (number j u)) :
    ((G r).mass d (W.idx u) : ℤ) ≤ s.ordinaryMass + tollWidth outer (s.V j u) := by
  apply W.bill rule p clear (le_trans (by decide : (0:ℤ) ≤ 3) (s.V_bounds hj u).2.2)
  intro i _ v hv y
  have e := W.same_block p p hv p y x
  have z := W.unique p y x
  unfold number at z
  rw [e,show v = u by omega]

end Window
end SquareHP.Rails
