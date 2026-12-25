module
public import TriAPX.Winding

/-! Local consequences of the potential jumps. In particular,
two cycles sharing a forward edge and arriving from one another's
exterior have different left values, zero and one. -/
@[expose] public section
namespace TriAPX

theorem ray_constant {a : Ray → ℤ} (h : ∀ q, a q - a (before q) = 0)
    (i j : Ray) : a i = a j := by
  have t (q : Ray) := sub_eq_zero.mp (h q)
  have c : a 0 = a 5 := t 0
  have d : a 1 = a 5 := (t 1).trans c
  have e : a 2 = a 5 := (t 2).trans d
  have f : a 3 = a 5 := (t 3).trans e
  have g : a 4 = a 5 := (t 4).trans f
  have all (r : Ray) : a r = a 5 := by
    fin_cases r
    · exact c
    · exact d
    · exact e
    · exact f
    · exact g
    rfl
  exact (all i).trans (all j).symm

def sectorValue (i k q : Ray) : ℤ :=
  (if k ≤ q then 1 else 0) - (if i ≤ q then 1 else 0)

theorem sector_jump : ∀ i k q : Ray,
    sectorValue i k q - sectorValue i k (before q) =
      (if q = k then 1 else 0) - (if q = i then 1 else 0) := by decide +kernel

namespace Flow
variable {F G : Flow} {z u v w : Site} {i k j : Ray}

def Clear (F : Flow) (z : Site) := ∀ t, F.val z t = 0
def Outside (F : Flow) (z : Site) := ∀ q, F.face z q = 0
def Turn (F : Flow) (z u w : Site) : Prop :=
  ∀ t, F.val z t = (if t = w then 1 else 0) - (if t = u then 1 else 0)

theorem Clear.flat (h : F.Clear z) (i j : Ray) : F.face z i = F.face z j :=
  ray_constant (fun q => (F.jump z q).trans (h _)) i j

theorem Outside.touch (h : F.Outside u) (m : move z i = u) : F.face z i = 0 := by
  rw [F.transport,m,h]

theorem Outside.step (h : F.Outside u) (cl : F.Clear z) (a : Adj z u) : F.Outside z := by
  obtain ⟨i,hi⟩ := a.ray
  exact fun q => (cl.flat q i).trans (h.touch hi)

theorem Turn.formula (t : F.Turn z u w) (a : move z i = u) (b : move z k = w)
    (q : Ray) : F.face z q = F.face z 5 + sectorValue i k q := by
  subst u w
  have jump (r : Ray) :
      (F.face z r - sectorValue i k r) -
      (F.face z (before r) - sectorValue i k (before r)) = 0 := by
    have p := F.jump z r
    rw [t] at p
    simp only [(move_inj z).eq_iff] at p
    have e := sector_jump i k r
    omega
  have e := ray_constant (a := fun r => F.face z r - sectorValue i k r) jump q 5
  have s : ∀ i k : Ray, sectorValue i k 5 = 0 := by decide +kernel
  rw [s] at e
  omega

theorem Turn.along (t : F.Turn z u w) (a : move z i = u) (b : move z k = w)
    (ne : u ≠ w) : F.face z k = F.face z (before i) := by
  have d : i ≠ k := fun h => ne (a.symm.trans ((congrArg _ h).trans b))
  have eq : ∀ p q : Ray, p ≠ q → sectorValue p q q = sectorValue p q (before p) :=
    by decide +kernel
  rw [t.formula a b k,t.formula a b (before i),eq i k d]

theorem Turn.separate (s : F.Turn z u w) (t : G.Turn z v w)
    (a : move z i = u) (b : move z j = v) (c : move z k = w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (x : F.Outside v) (y : G.Outside u) :
    (F.face z k = 0 ∧ G.face z k = 1) ∨ (F.face z k = 1 ∧ G.face z k = 0) := by
  have d : i ≠ j := fun h => uv (a.symm.trans ((congrArg _ h).trans b))
  have e : i ≠ k := fun h => uw (a.symm.trans ((congrArg _ h).trans c))
  have f : j ≠ k := fun h => vw (b.symm.trans ((congrArg _ h).trans c))
  have p := x.touch b
  have q := y.touch a
  rw [s.formula a c j] at p
  rw [t.formula b c i] at q
  rw [s.formula a c k,t.formula b c k]
  have cases : ∀ i j k : Ray, i ≠ j → i ≠ k → j ≠ k →
      (sectorValue i k k - sectorValue i k j = 0 ∧ sectorValue j k k - sectorValue j k i = 1) ∨
      (sectorValue i k k - sectorValue i k j = 1 ∧ sectorValue j k k - sectorValue j k i = 0) :=
    by decide +kernel
  have := cases i j k d e f
  omega

end Flow
end TriAPX
