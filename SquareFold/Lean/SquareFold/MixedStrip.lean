module

public import SquareFold.MixedCuts

/-! Joins need the first letter of the inner strip. Keep its endpoint
inequalities, including the permitted short gap after a singleton. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {S : Finset ℤ} {v : ℕ → ℤ}
  {f : ℕ → Bool} {d : Bool} {i j l r s k : ℕ}

def Admitted (b : Board w) (S : Finset ℤ) (m : Pair) :=
  m.Valid b ∧ (m.single = true → m.partner % b.n ∈ residues b.n S)

def Edge (v : ℕ → ℤ) (f : ℕ → Bool) (d : Bool) (i j : ℕ) (m : Pair) :=
  m.direct = d ∧ (m.x-v 0)%2 = 0 ∧ (m.y-v 0)%2 = 0 ∧
    if d then v i + margin (f i) ≤ m.x ∧ m.y+margin m.single ≤ v j+margin (f j)
    else v i ≤ m.x ∧ m.y+4 ≤ v j

def Strip (b : Board w) (S : Finset ℤ) (v : ℕ → ℤ) (f : ℕ → Bool) (d : Bool) (i j k : ℕ) :=
  ∃ L : List Pair, (∀ m ∈ L, Admitted b S m) ∧ L.Pairwise Pair.Before ∧ L.length = k ∧
    ∀ m, L.head? = some m → Edge v f d i j m

theorem Strip.zero : Strip b S v f d i j 0 := ⟨[],by simp⟩

theorem Strip.bill (h : Strip b S v f d i j k) {W : ℤ} (low : Low b W) (len : k ≤ 16) :
    4*(k:ℤ) < 2*W+S.card := by
  obtain ⟨L,a,c,rfl,_⟩ := h
  exact low.exclude S (fun _ m => (a _ m).1) c (fun _ m => (a _ m).2) len

theorem Strip.prepend (p : Strip b S v f (!d) l r s) (u : ℕ → Pair)
    (pos : 0 < k) (ok : ∀ t, t < k → Admitted b S (u t))
    (ordered : ∀ t h, t < h → h < k → (u t).Before (u h))
    (first : Edge v f d i j (u 0))
    (connect : ∀ t, t < k → ∀ m, Edge v f (!d) l r m → (u t).Before m) :
    Strip b S v f d i j (k+s) := by
  obtain ⟨L,g,c,len,e⟩ := p
  let R := (List.range k).map u
  have chain : R.Pairwise Pair.Before := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp_of_mem fun _ h z => ordered _ _ z (List.mem_range.mp h)
  refine ⟨R++L,?_,List.pairwise_append.mpr ⟨chain,c,?_⟩,?_,?_⟩
  · intro m i
    rcases List.mem_append.mp i with h|h
    · obtain ⟨t,a,rfl⟩ := List.mem_map.mp h
      exact ok t (List.mem_range.mp a)
    exact g _ h
  · intro m i
    obtain ⟨t,a,rfl⟩ := List.mem_map.mp i
    cases L with
    | nil => simp
    | cons h tail =>
      have z := connect _ (List.mem_range.mp a) h (e h rfl)
      intro q j
      rcases List.mem_cons.mp j with rfl|j
      · exact z
      exact trans z ((List.pairwise_cons.mp c).1 _ j)
  · simp only [R,List.length_append,List.length_map,List.length_range,len]
  intro m h
  have start : R.head? = some (u 0) := by
    unfold R
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [List.range_eq_range',List.range'_succ]
    rfl
  rw [List.head?_append,start] at h
  change some (u 0) = some m at h
  exact (Option.some.inj h) ▸ first

end SquareFold.Mixed
