module

public import SquareHP.FanEnds

/-! Five genuinely simultaneous open paths with explicit times, including
    both endpoints in the separation and injectivity statements. -/
@[expose] public section
namespace SquareHP.Draw

def offset (i : Fin 5) : ℤ := (i.val:ℤ)-2

theorem offset_bounds (i : Fin 5) : -2 ≤ offset i ∧ offset i ≤ 2 := by
  unfold offset
  omega

structure Five (q d : ℕ) (n : Fin 5 → ℕ) (f : Fin 5 → ℕ → Site) : Prop where
  start : ∀ i, f i 0 = (offset i,0)
  finish : ∀ i, f i (n i) = (offset i,4*(q:ℤ))
  step : ∀ i t, t < n i → Adj (f i t) (f i (t+1))
  unique : ∀ i j t u, t ≤ n i → u ≤ n j → f i t = f j u → i = j ∧ t = u
  bounds : ∀ i t, t ≤ n i →
    -17*(d:ℤ) ≤ (f i t).1 ∧ (f i t).1 ≤ 17*(d:ℤ) ∧
    0 ≤ (f i t).2 ∧ (f i t).2 ≤ 4*(q:ℤ)

def fixedCost (q d : ℕ) (i : Fin 5) := 4*q+2*overhead d (offset i)

theorem together {q d : ℕ} {n : Fin 5 → ℕ} (hd : 1 ≤ d)
    (each : ∀ i, Climb (offset i) 0 (offset i) (4*q) (n i) (channel q d (offset i))) :
    ∃ f, Five q d n f := by
  choose f l r e u b using each
  have top (i) : f i (n i) = (offset i,4*(q:ℤ)) := by simpa using r i
  have all (i t) (h : t ≤ n i) : channel q d (offset i) (f i t) ∧
      0 ≤ (f i t).2 ∧ (f i t).2 ≤ 4*(q:ℤ) := by
    rcases h.eq_or_lt with h|h
    · rw [h,top]
      simp only [channel,Climb.Between]
      rw [ite_eq_left (by omega)]
      omega
    obtain ⟨a,c,v⟩ := b i t h
    exact ⟨v,a,by omega⟩
  refine ⟨f,l,top,e,?_,?_⟩
  · intro i j t v h k same
    have a := (all i t h).1
    rw [same] at a
    obtain ⟨w,x⟩ := offset_bounds i
    obtain ⟨y,z⟩ := offset_bounds j
    have g := exclusive hd w x y z a (all j v k).1
    have ij : i = j := by unfold offset at g; omega
    subst j
    rcases lt_trichotomy t v with lt|eq|gt
    · exact (u i t v lt k same).elim
    · exact ⟨rfl,eq⟩
    exact (u i v t gt h same.symm).elim
  intro i t h
  obtain ⟨a,c⟩ := all i t h
  obtain ⟨w,x⟩ := offset_bounds i
  obtain ⟨v,z⟩ := channel_width hd w x a
  exact ⟨v,z,c⟩

theorem independent {q d : ℕ} (hq : 100 ≤ q) (hd : 1 ≤ d) (k : Fin 5 → ℕ)
    (cap : ∀ i, k i ≤ q*d) :
    ∃ f, Five q d (fun i => fixedCost q d i+2*k i) f :=
  together hd (fun i => fan_path d (offset i) hq (cap i))

end SquareHP.Draw
