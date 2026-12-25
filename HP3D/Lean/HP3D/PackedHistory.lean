module

public import HP3D.ColumnPolynomial

/-! Bit-parallel verification of a covering family of seven-symbol histories. A surviving bit witnesses a common row for the whole path. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

def size := 10267
def allBits := 2^size - 1

theorem active (i : ℕ) : allBits.testBit i = true ↔ i < size := by
  rw [allBits,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

structure Plane where
  pos : ℕ
  lng : ℕ
  fl : ℕ
  fr : ℕ
  bl : ℕ
  br : ℕ

abbrev Block := ℕ → Plane

structure Models (i : ℕ) (v : Plane) (s : Label) : Prop where
  pos : v.pos.testBit i = decide (s.kind ≠ 0)
  lng : v.lng.testBit i = decide (s.kind = 2)
  fl : v.fl.testBit i = s.fl
  fr : v.fr.testBit i = s.fr
  bl : v.bl.testBit i = s.bl
  br : v.br.testBit i = s.br

def keep (m x : ℕ) (b : Bool) := if b then m &&& x else m ^^^ (m &&& x)

theorem survives (m x i : ℕ) (b : Bool) :
    (keep m x b).testBit i = true ↔ m.testBit i = true ∧ x.testBit i = b := by
  cases b <;> simp only [keep,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_xor,Nat.testBit_and]
    <;> cases m.testBit i <;> cases x.testBit i <;> decide

def choose (m : ℕ) (v : Plane) (s : Label) :=
  let p := keep m v.pos (decide (s.kind ≠ 0))
  let q := keep p v.lng (decide (s.kind = 2))
  keep (keep (keep (keep q v.fl s.fl) v.fr s.fr) v.bl s.bl) v.br s.br

theorem chosen (m i : ℕ) (v : Plane) (s : Label) :
    (choose m v s).testBit i = true ↔ m.testBit i = true ∧ Models i v s := by
  simp only [choose,survives]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩
    exact ⟨a,b,c,d,e,f,g⟩
  rintro ⟨a,b,c,d,e,f,g⟩
  exact ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩

def starts := List.finRange 15
def next (c : Symbol) := starts.filter (arc c)

def covers (v : Block) : ℕ → ℕ → ℕ → List Symbol → Bool
  | 0,_,m,_ => decide (m ≠ 0)
  | n+1,j,m,l => l.all fun c =>
    covers v n (j+1) (choose m (v j) (Scan.read c)) (next c)

theorem path {v : Block} {n j m : ℕ} {l : List Symbol} (h : covers v n j m l)
    (p : ℕ → Symbol) (fst : 0 < n → p 0 ∈ l) (reg : ∀ k, k+1 < n → arc (p k) (p (k+1))) :
    ∃ i, m.testBit i = true ∧ ∀ k < n, Models i (v (j+k)) (Scan.read (p k)) := by
  induction n generalizing j m l p with
  | zero =>
    simp only [covers,decide_eq_true_eq] at h
    by_contra! bad
    apply h
    apply Nat.eq_of_testBit_eq
    intro t
    cases d : m.testBit t
    · simp
    exact False.elim (by simpa using bad t d)
  | succ n ih =>
    rw [covers,List.all_eq_true] at h
    have step := h _ (fst (by omega))
    have r : 0 < n → p (0+1) ∈ next (p 0) := by
      intro u
      exact List.mem_filter.mpr ⟨List.mem_finRange _,reg 0 (by omega)⟩
    obtain ⟨i,a,b⟩ := ih step (fun k => p (k+1)) r (fun k hk => reg (k+1) (by omega))
    obtain ⟨g,t⟩ := (chosen ..).mp a
    refine ⟨i,g,?_⟩
    rintro (_|k) u
    · exact t
    rw [show j+(k+1) = j+1+k by omega]
    exact b _ (by omega)

def Encodes (v : Block) (e : History.Edge) (i : ℕ) :=
  i < size ∧ ∀ k : Fin 7, Models i (v k.val) (Scan.read (e.val.1 k))

theorem exists_row {v : Block} (h : covers v 7 0 allBits starts) (e : History.Edge) :
    ∃ i, Encodes v e i := by
  let p := fun k : ℕ => e.val.1 ⟨k%7,by omega⟩
  have t (k : ℕ) (u : k < 7) : p k = e.val.1 ⟨k,u⟩ := by simp [p,Nat.mod_eq_of_lt u]
  have a (k : ℕ) (u : k+1 < 7) : arc (p k) (p (k+1)) := by
    rw [t k (by omega),t (k+1) u]
    exact e.property ⟨k,by omega⟩
  obtain ⟨i,b,c⟩ := path h p (fun _ => List.mem_finRange _) a
  refine ⟨i,(active i).mp b,fun k => ?_⟩
  simpa only [zero_add,t k.val k.isLt] using c k.val k.isLt

end Batch
end Local
end
end HP3D.Profile
