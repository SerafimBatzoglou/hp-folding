module

public import CubicHP.LayoutCounts

/-! Prefix and suffix rows contributed by one length flag at its exact position. -/
@[expose] public section
namespace CubicHP.Wires.Layout

variable {X : Type} {N : ℕ} (t : Fin N → X) (v : Fin N → Gen X) (a : Gen X)
  (p m : ℕ) (ρ : X → ℕ)

def indexBlock (p m i : ℕ) := m+i*(p+1)

def leftRows (i : Fin N) :=
  let b := v i (indexBlock p m i.val) ρ
  b.rows ++ [⟨ρ (t i),b.out,operation (· && ·)⟩]

def rightRows (i : Fin N) : List Row :=
  let j := indexBlock p m i.val + p
  let w := indexBlock p m (i.val+1) + (p+(N-(i.val+1))*(p+3))
  [⟨ρ (t i),w-1,operation (fun x y => (!x) && y)⟩,⟨j,w,operation (· || ·)⟩]

def flags := fun i => expr (.var (t i))

theorem choose_end (l : List (Fin N))
    (cost : ∀ i j, (v i j ρ).rows.length = p)
    (init : ∀ j, (a j ρ).rows.length = p)
    (last : ∀ j, (a j ρ).out = j+p-1) :
    (choose (flags t) v a l m ρ).out = m + (p+l.length*(p+3))-1 := by
  by_cases e : l = []
  · subst l
    simp [choose,last]
  rw [choose_out _ _ _ _ _ _ e,choose_count _ _ _ _ _ _ p (fun _ _ => rfl) cost init]

theorem choose_step (i : Fin N) (l : List (Fin N)) (len : l.length = N-(i.val+1))
    (cost : ∀ i j, (v i j ρ).rows.length = p)
    (init : ∀ j, (a j ρ).rows.length = p)
    (last : ∀ j, (a j ρ).out = j+p-1) :
    (choose (flags t) v a (i::l) (indexBlock p m i.val) ρ).rows =
      leftRows t v p m ρ i ++
      (choose (flags t) v a l (indexBlock p m (i.val+1)) ρ).rows ++ rightRows t p m ρ i := by
  let d := indexBlock p m i.val
  let r := indexBlock p m (i.val+1)
  have e : d+(p+1) = r := by
    unfold d r indexBlock
    rw [Nat.succ_mul i.val,Nat.add_assoc]
  have h := choose_end t v a p r ρ l cost init last
  have g := choose_count r ρ (flags t) v a l p (fun _ _ => rfl) cost init
  rw [len] at h g
  rw [choose]
  simp only [join,combine,flags,expr,List.nil_append,List.length_append,List.length_singleton,
    List.length_nil,Nat.add_zero,cost,leftRows,rightRows,List.append_assoc]
  rw [e,h,g]
  rfl

end CubicHP.Wires.Layout
