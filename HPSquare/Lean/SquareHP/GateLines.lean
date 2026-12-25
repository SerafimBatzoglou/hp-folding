module

public import SquareHP.Gate
public import SquareHP.AxisMeet

/-! A clean column and row with signed distances between 7d and 8d.
    The corner face is the last whole face in each signed direction. -/
@[expose] public section
namespace SquareHP.Quadrant
variable {s : Signs} {o p g : Site} {d z r : ℤ} {D : Box}

def offsetLo (b : Bool) (o d : ℤ) := if b then o+7*d else o-8*d
def level (b : Bool) (o d i : ℤ) := 7*d ≤ oriented b (i-o) ∧ oriented b (i-o) ≤ 8*d
def Gate (s : Signs) (o : Site) (d : ℤ) (g : Site) :=
  level s.1 o.1 d g.1 ∧ level s.2 o.2 d g.2

theorem level_of_mem {b : Bool} {a i : ℤ}
    (l : offsetLo b a d ≤ i) (h : i ≤ offsetLo b a d + d) : level b a d i := by
  cases b <;> simp [offsetLo,level,oriented] at l h ⊢ <;> omega

theorem Gate.sq (h : Gate s o d g) (pos : 0 < d) (wide : 400*d ≤ z) : Square s o z d g := by
  unfold Gate level at h
  unfold Square Inside
  omega

theorem clean_gate {F : Site → ℤ} {E : Finset Seam}
    (A : Assigned D o z d s) (B : Scan.Budget F E D d) (wide : 400*d ≤ z) :
    ∃ g, Gate s o d g ∧ Scan.Good F E D d false g.1 ∧ Scan.Good F E D d true g.2 := by
  let i := offsetLo s.1 o.1 d
  let j := offsetLo s.2 o.2 d
  have pos := B.pos
  have p : Gate s o d (i,j) :=
    ⟨level_of_mem le_rfl (le_add_of_nonneg_right pos.le),
      level_of_mem le_rfl (le_add_of_nonneg_right pos.le)⟩
  have q : Gate s o d (i+d,j+d) :=
    ⟨level_of_mem (le_add_of_nonneg_right pos.le) le_rfl,
      level_of_mem (le_add_of_nonneg_right pos.le) le_rfl⟩
  have a := A.square _ (p.sq pos wide)
  have b := A.square _ (q.sq pos wide)
  simp only [Box.Trim] at a b
  obtain ⟨x,l,h,u⟩ := B.find false i (by change D.x0 ≤ i; omega)
    (by change i+d ≤ D.x1; omega)
  obtain ⟨y,v,w,t⟩ := B.find true j (by change D.y0 ≤ j; omega)
    (by change j+d ≤ D.y1; omega)
  exact ⟨(x,y),⟨level_of_mem l h.le,level_of_mem v w.le⟩,u,t⟩

theorem Gate.before (a : Gate s o d g) (pos : 0 < d) (near : supDist o p ≤ d) :
    Before s g p := by
  unfold supDist at near
  unfold Gate level oriented at a
  unfold Before oriented
  split_ifs at * <;> omega

theorem Gate.trapped (a : Gate s o d g) (big : 100*d < r)
    (n : -6*d ≤ oriented s.1 (p.1-o.1) ∧ -6*d ≤ oriented s.2 (p.2-o.2))
    (h : UpTo s g p) : FaceArea o r p := by
  unfold Gate level oriented at a
  unfold UpTo oriented at h
  unfold oriented at n
  unfold FaceArea
  split_ifs at * <;> omega

def tip (b : Bool) (a r : ℤ) := if b then a+r-1 else a-r
def cornerFace (o : Site) (r : ℤ) (s : Signs) := (tip s.1 o.1 r,tip s.2 o.2 r)

theorem corner_in (pos : 0 < d) (big : 100*d < r) (upper : r ≤ z-10*d) (s : Signs) (o : Site) :
    Square s o z d (cornerFace o r s) ∧ FaceArea o r (cornerFace o r s) := by
  unfold Square Inside FaceArea cornerFace
  simp only [oriented,tip]
  split_ifs <;> omega

end SquareHP.Quadrant
