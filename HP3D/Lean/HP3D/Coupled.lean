module

public import HP3D.Unmatched

/-! Paired scan labels in original (forward) coordinates. The
booleans indicate arrows to the left and right, in that order. -/
@[expose] public section
namespace HP3D.Scan

structure Label where
  kind : Fin 3
  fl : Bool
  fr : Bool
  bl : Bool
  br : Bool
  deriving DecidableEq, Repr

abbrev Symbol := Fin 15

def single : Label := ⟨1,false,false,false,false⟩

def alphabet : List Label :=
  [⟨0,true,false,true,false⟩, ⟨0,true,false,false,true⟩,
   ⟨0,false,false,true,false⟩, ⟨0,false,false,false,false⟩,
   ⟨0,false,true,true,false⟩, ⟨0,false,true,false,false⟩, ⟨0,false,true,false,true⟩,
   single,
   ⟨2,true,false,true,false⟩, ⟨2,true,false,false,true⟩,
   ⟨2,false,false,true,false⟩, ⟨2,false,false,false,false⟩,
   ⟨2,false,true,true,false⟩, ⟨2,false,true,false,false⟩, ⟨2,false,true,false,true⟩]

def read (i : Symbol) : Label := alphabet[i.val]'(by exact i.isLt)
def index (t : Label) : Symbol := ⟨alphabet.idxOf t % 15,by omega⟩

def Valid (t : Label) : Prop :=
  (t.fl = true → t.fr = false) ∧ (t.bl = true → t.br = false) ∧
  (t.fl = true → (t.bl || t.br) = true) ∧ (t.br = true → (t.fl || t.fr) = true) ∧
  (t.kind = 1 → t = single)

instance (t : Label) : Decidable (Valid t) := by unfold Valid; infer_instance

theorem catalog : ∀ (k : Fin 3) (a b c d : Bool),
    Valid ⟨k,a,b,c,d⟩ → read (index ⟨k,a,b,c,d⟩) = ⟨k,a,b,c,d⟩ := by decide +kernel

theorem identify (t : Label) (h : Valid t) : read (index t) = t := by
  cases t; exact catalog _ _ _ _ _ h

theorem distinct : ∀ i : Symbol, index (read i) = i ∧ Valid (read i) := by decide +kernel

def possible (u v : Label) :=
  (u.kind = 0 ∧ v.kind = 2) ∨ (u.kind = 2 ∧ v.kind = 0)

instance (u v : Label) : Decidable (possible u v) := by unfold possible; infer_instance

def Follows (u v : Label) :=
  u.fr = v.fl ∧ u.br = v.bl ∧
  ((u.fr || u.br) = true → possible u v) ∧
  (possible u v → (u.fl || u.fr) = true ∧ (v.bl || v.br) = true)

instance (u v : Label) : Decidable (Follows u v) := by unfold Follows; infer_instance

def arc (i j : Symbol) := decide (Follows (read i) (read j))

theorem count_arcs :
    ((List.finRange 15).flatMap fun i => (List.finRange 15).filter (arc i)).length = 43 := by
  decide +kernel

def cap (n : ℕ) : Fin 3 := ⟨min n 2,by omega⟩
def mark (a : Gaps) (i : ℕ) : Label :=
  ⟨cap (gap a i),left a i,left a (i+1),right a i,right a (i+1)⟩

theorem possible_iff (a : Gaps) (i : ℕ) :
    possible (mark a i) (mark a (i+1)) ↔ legal a i := by
  simp only [possible,mark,cap,Fin.ext_iff,Fin.val_zero,legal]
  omega

theorem cover (a : Gaps) (i : ℕ) (h : legal a i) :
    used (left a) i = true ∧ used (right a) (i+1) = true := by
  simp only [used,Bool.or_eq_true,left_eq a i,right_eq a i,h,true_and]
  cases left a i <;> cases right a (i+2) <;> simp

theorem follows (a : Gaps) (i : ℕ) : Follows (mark a i) (mark a (i+1)) := by
  refine ⟨rfl,rfl,?_,fun h => cover a i ((possible_iff a i).mp h)⟩
  rw [possible_iff,Bool.or_eq_true]
  exact fun h => h.elim ((left_ok a).allowed i) ((right_ok a).allowed i)

theorem no_arrows (a : Gaps) (i : ℕ) (s : cap (gap a i) = 1) : mark a i = single := by
  have r : gap a i = 1 := by rw [Fin.ext_iff] at s; unfold cap at s; simp at s; omega
  have n (e : Edges) (h : Matching a e) : e i = false ∧ e (i+1) = false := by
    constructor
    · cases i with
      | zero => exact h.zero
      | succ j =>
        cases w : e (j+1)
        · rfl
        have := h.allowed _ w
        unfold legal at this; omega
    cases w : e (i+1)
    · rfl
    have := h.allowed _ w
    unfold legal at this; omega
  obtain ⟨j,k⟩ := n _ (left_ok a)
  obtain ⟨l,m⟩ := n _ (right_ok a)
  rw [mark,s,j,k,l,m]; rfl

theorem valid (a : Gaps) (i : ℕ) : Valid (mark a i) := by
  refine ⟨(left_ok a).separate i,(right_ok a).separate i,?_,?_,no_arrows a i⟩
  · cases i with
    | zero => intro h; contradiction
    | succ i => exact fun h => (cover a i ((left_ok a).allowed i h)).2
  exact fun h => (cover a i ((right_ok a).allowed i h)).1

def path (a : Gaps) : ℕ → Symbol
  | 0 => 7
  | i+1 => index (mark a i)

theorem read_step (a : Gaps) (i : ℕ) : read (path a (i+1)) = mark a i :=
  identify _ (valid a i)

theorem path_arc (a : Gaps) (i : ℕ) : arc (path a i) (path a (i+1)) = true := by
  rw [arc,decide_eq_true_eq,read_step]
  cases i with
  | zero =>
    change Follows single (mark a 0)
    simp [Follows,possible,single,mark,(left_ok a).zero,(right_ok a).zero]
  | succ i => rw [read_step]; exact follows a i

theorem path_closed (a : Gaps) : path a (a.length+1) = path a 0 := by
  have e : cap (gap a a.length) = 1 := by rw [gap,List.getElem?_eq_none le_rfl]; rfl
  change index (mark a a.length) = 7
  rw [no_arrows _ _ e]
  decide +kernel

end HP3D.Scan
