module
public import Ratio.Slot

/-! Local proof rule for opening a family. The pending list at the
parent is checked against every actual link from every child slot. -/
@[expose] public section
namespace Ratio.Band
open Pack Lanes

structure Rules where
  layer : Links
  old : Tasks
  new : Tasks
  paths : Paths
  starts : Row
  replies : Row

namespace Rules
variable (R : Rules)

def child : Stage := ⟨R.layer.child,R.old,R.layer.fresh⟩
def parent : Stage := ⟨R.layer.parent,R.new,false⟩

def slot (k : Flag) (y : ℕ) := 3*y+Prefix.digit k
def answer (k : Flag) (y j : ℕ) := R.replies (R.starts (slot k y) + j)

noncomputable def query (k : Flag) (y j : ℕ) : Bool :=
  let x := R.layer.dest k y
  resolve R.paths R.child y (Prefix.push (R.new.seq x j) k)
    (R.new.cost x j + get (R.layer.fee k) y) (R.answer k y j)

noncomputable def length (k : Flag) (y : ℕ) := R.new.len (R.layer.dest k y)

def FlagOK (k : Flag) (y : ℕ) := Pack.Valid (R.query k y) id (R.length k y)
def Valid := ∀ y, y < R.layer.child.count → ∀ k : Flag, R.FlagOK k y

variable {R}

theorem Valid.advance (v : R.Valid) (cert : R.layer.Checked) (paths : R.paths.Ok)
    {w : Flags} {y : ℕ} (m : R.child.Good w y) (k : Flag) :
    R.parent.Good (k::w) (R.layer.owner k y) := by
  have b := m.1.1
  refine ⟨cert.advance k m.2.2 m.1,?_,by simp [parent]⟩
  intro j hj u hu
  change j < R.new.len (R.layer.owner k y) at hj
  change Prefix.code u = R.new.seq (R.layer.owner k y) j at hu
  have eq := Links.dest_eq cert.toRouted b k
  have f : R.query k y j := v y b k j (by rw [length,eq]; exact hj)
  simp only [query,eq,← hu,← Prefix.snoc] at f
  have proof := resolve_ok paths m f
  unfold Goal at proof ⊢
  rw [List.append_assoc,List.singleton_append] at proof
  rcases proof with a|⟨s,walk,ok⟩
  · exact Or.inl a
  · refine Or.inr ⟨s,walk,?_⟩
    change (R.new.cost (R.layer.owner k y) j : ℤ) + Level.Bill (k::w) ≤ _
    rw [Links.increment cert.toRouted k m.2.2 m.1]
    omega

variable (R)

def At (i : ℕ) := R.FlagOK (kind (i%3)) (i/3)
def Span (m n : ℕ) := ∀ i, m ≤ i → i < m+n → R.At i

noncomputable def test (i : ℕ) :=
  Pack.batch (R.query (kind (i%3)) (i/3)) id (R.length (kind (i%3)) (i/3))

variable {R} {a b n : ℕ}

theorem Span.pack (h : Range R.test a n) : R.Span a n := by
  intro i lo hi
  have p := h (i-a) (by omega)
  change R.test (a+(i-a)) = true at p
  rw [Nat.add_sub_of_le lo] at p
  exact Pack.valid p

theorem Span.one (h : Range (R.query (kind (a%3)) (a/3)) 0 n)
    (e : R.length (kind (a%3)) (a/3) = n) : R.Span a 1 := by
  intro i lo hi
  rw [show i = a by omega,At,FlagOK,e]
  exact h.complete

theorem Span.merge (h : R.Span a b) (g : R.Span (a+b) n) : R.Span a (b+n) := by
  intro i lo hi
  by_cases z : i < a+b
  · exact h i lo z
  · exact g i (by omega) (by omega)

theorem Span.valid (h : R.Span 0 (3*R.layer.child.count)) : R.Valid := by
  intro y hy k
  have d : Prefix.digit k < 3 := by cases k <;> decide
  have p := h (slot k y) (by omega) (by unfold slot;omega)
  unfold At slot at p
  rw [show (3*y+Prefix.digit k)/3=y by omega,show (3*y+Prefix.digit k)%3=Prefix.digit k by omega,
      show kind (Prefix.digit k) = k by cases k <;> rfl] at p
  exact p

end Rules
end Ratio.Band
