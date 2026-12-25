module
public import TriAPX.DirectAmplifier

/-! A seven-clause packet with three distinct, increasing addresses
on every row, even for tautologies and repeated input addresses. -/
@[expose] public section
namespace TriAPX.Source.Packet
abbrev Bit := CubicHP.Clause.Bit
abbrev Occ := CubicHP.Clause.Occ
abbrev Row := Fin 1 ⊕ (Fin 3 × Bit)
abbrev Address (n v : ℕ) := Fin v ⊕ (Occ n ⊕ Occ n)
abbrev width (n v : ℕ) := v+(n*3+n*3)

variable {n v : ℕ}

def col (n v : ℕ) : Address n v ≃ Fin (width n v) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv

def row (n : ℕ) : (Fin n × Row) ≃ Fin (n*7) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    finSumFinEquiv)).trans finProdFinEquiv

def bit (x : Bit) := decide (x = 1)
def digit (x : Bool) : Bit := if x then 1 else 0

theorem back (x : Bit) : digit (bit x) = x := by decide +revert

def proxy (v : ℕ) (i : Fin n) (j : Fin 3) := col n v (.inr (.inl (i,j)))
def pad (v : ℕ) (i : Fin n) (j : Fin 3) := col n v (.inr (.inr (i,j)))
def orig (n : ℕ) (x : Fin v) := col n v (.inl x)

theorem proxyLoc (i : Fin n) (j : Fin 3) :
    (proxy v i j).val = v+(j.val+3*i.val) := rfl

theorem padLoc (i : Fin n) (j : Fin 3) :
    (pad v i j).val = v+(n*3+(j.val+3*i.val)) := rfl

variable (F : CubicHP.Clause.Formula n v)

def main (v : ℕ) (i : Fin n) : Clause (width n v) :=
  ⟨⟨proxy v i 0,true⟩,⟨proxy v i 1,true⟩,⟨proxy v i 2,true⟩⟩

def check (i : Fin n) (j : Fin 3) (b : Bit) : Clause (width n v) :=
  ⟨⟨orig n (F.var (i,j)),bit (F.sign (i,j))⟩,⟨proxy v i j,false⟩,⟨pad v i j,bit b⟩⟩

def clause (i : Fin n) : Row → Clause (width n v)
  | .inl _ => main v i
  | .inr (j,b) => check F i j b

def formula : Formula (width n v) (n*7) :=
  fun k => clause F ((row n).symm k).1 ((row n).symm k).2

theorem atRow (i : Fin n) (u : Row) : formula F (row n (i,u)) = clause F i u := by
  rw [formula,Equiv.symm_apply_apply]

theorem sorted : (formula F).Sorted := by
  intro k
  obtain ⟨⟨i,u⟩,rfl⟩ := (row n).surjective k
  rw [atRow]
  rcases u with a|⟨j,b⟩
  · simp only [clause,main,Fin.lt_def,proxyLoc]
    omega
  have h : (orig n (F.var (i,j))).val = (F.var (i,j)).val := rfl
  simp only [clause,check,Fin.lt_def,h,proxyLoc,padLoc]
  omega

end TriAPX.Source.Packet
