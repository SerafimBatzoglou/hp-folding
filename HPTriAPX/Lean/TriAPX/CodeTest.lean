module
public import TriAPX.Diagrams

/-! Explicit finite tests for the Sync hypothesis and for a code
with a bounded pairwise common subsequence length. -/
@[expose] public section
namespace TriAPX.Code
open Finset

def q : ℕ := 2^256
abbrev Sym := Fin q
abbrev Tile (n : ℕ) := Fin n → Sym

def read {n : ℕ} (x : Tile n) (i : ℕ) : Sym :=
  if h : i < n then x ⟨i,h⟩ else ⟨0,by unfold q; exact Nat.pow_pos (by decide)⟩

def cut {n : ℕ} (x : Tile n) (a : ℕ) : Tile a := fun i => read x i.val

variable {n a : ℕ} {x y : Tile n} {M : Pairs}

theorem read_at (x : Tile n) (i : Fin n) : read x i.val = x i := by
  simp [read]

theorem read_cut {i : ℕ} (hi : i < a) : read (cut x a) i = read x i := by
  exact read_at (cut x a) ⟨i,hi⟩

theorem cut_cut {m : ℕ} (e : a ≤ m) : cut (cut x m) a = cut x a := by
  funext i
  exact read_cut (i.isLt.trans_le e)

def Fits (x y : Tile n) (M : Pairs) : Prop :=
  ∀ e ∈ M, read x e.1 = read y e.2

instance (x y : Tile n) (D : Pairs) : Decidable (Fits x y D) := by
  unfold Fits
  infer_instance

def Pass (x : Tile n) : Prop :=
  ∀ a ∈ range n, ∀ b ∈ range n, ∀ c ∈ range (n+1), a < b → b < c →
    ∀ D ∈ diagrams (Ico a c), (∀ e ∈ D, e.1 < b ∧ b ≤ e.2) →
      Fits x x D → 16 * D.card < c-a

instance (x : Tile n) : Decidable (Pass x) := by unfold Pass; infer_instance

def good (n : ℕ) : Finset (Tile n) := univ.filter Pass

theorem pass_iff (x : Tile n) : Pass x ↔ Sync (read x) n := by
  constructor
  · intro t a b c ab bc cn D d slots
    have u : Chain D := d.strict
    refine t a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega))
      c (mem_range.mpr (by omega)) ab bc D (u.mem ?_) ?_ d.equal
    · intro e he
      have := slots _ he
      simp only [mem_Ico]
      omega
    exact fun e he => ⟨(slots _ he).2.1,(slots _ he).2.2.1⟩
  intro t a _ b _ c hc ab bc D hd sides fit
  have cn : c ≤ n := Nat.le_of_lt_succ (mem_range.mp hc)
  refine t a b c ab bc cn D ⟨?_,fit,(mem_filter.mp hd).2⟩ ?_
  · intro e he
    have u := members hd he
    simp only [mem_Ico] at u
    omega
  intro e he
  have u := members hd he
  have := sides _ he
  simp only [mem_Ico] at u
  omega

theorem good_iff : x ∈ good n ↔ Sync (read x) n := by simp [good,pass_iff]

theorem prefix_good (h : x ∈ good n) (an : a ≤ n) : cut x a ∈ good a := by
  rw [good_iff] at h ⊢
  intro i j k ij jk ka D d slot
  refine h i j k ij jk (ka.trans an) D ⟨?_,?_,d.strict⟩ slot
  · intro e he
    have := d.size _ he
    omega
  intro e he
  have v := d.equal _ he
  rw [read_cut (d.size _ he).1,read_cut (d.size _ he).2] at v
  exact v

def Apart (x y : Tile n) : Prop :=
  ∀ D ∈ diagrams (range n), Fits x y D → 64 * D.card < n

instance (x y : Tile n) : Decidable (Apart x y) := by unfold Apart; infer_instance

theorem Apart.bound (h : Apart x y) (ord : Chain M)
    (pos : ∀ e ∈ M, e.1 < n ∧ e.2 < n) (fit : Fits x y M) : 64 * M.card < n :=
  h M (ord.mem (by simpa only [mem_range] using pos)) fit

theorem Apart.symm (h : Apart x y) : Apart y x := by
  intro D d t
  have u : Chain D := (mem_filter.mp d).2
  rw [← card_image_of_injective _ (@Prod.swap_injective ℕ ℕ)]
  apply h.bound
  · intro e he a ha ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact (u _ hi _ hj (fun eq => ne (congrArg Prod.swap eq))).imp And.symm And.symm
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have := members d hi
    exact ⟨mem_range.mp this.2,mem_range.mp this.1⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact (t _ hi).symm

end TriAPX.Code
