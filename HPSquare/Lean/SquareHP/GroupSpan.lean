module

public import SquareHP.Scaled

/-! The whole central attachment interval of an activation is between
    its own two movements, even if the activation lies on a different row. -/
@[expose] public section
namespace SquareHP.Rails

namespace Grid.Kept
variable {n k : ℕ} {G : Grid n k} {base g j i a m : ℕ}
  (K : G.Kept base g j) {r s : Fin 5}
include K

theorem between {u : ℕ} (p : number j 3 ≤ u) (q : u ≤ number (j+1) 0)
    (x : (G s).Holds m (slot base g u)) :
    G.startGroup base g j ≤ m ∧ m ≤ G.endGroup base g j :=
  ⟨(K.start s).ordered x (slot_mono base g p), x.ordered (K.stop s) (slot_mono base g q)⟩

theorem bracket {b t : ℕ} (p : AtActivation j a) (x : (G r).Holds i (slot base g a))
    (first : (G s).Holds b (slot base g (29+33*j)))
    (last : (G s).Holds t (slot base g (43+33*j))) :
    slot base g (29+33*j) < (G s).atCol i ∧
    (G s).atCol (i+1) ≤ slot base g (43+33*j) := by
  obtain ⟨lo,hi⟩ := K.locates p x
  obtain ⟨u,v⟩ := K.between (by unfold number; omega) (by unfold number; omega) first
  obtain ⟨w,z⟩ := K.between (by unfold number; omega) (by unfold number; omega) last
  have diff := K.compare u v lo hi first x (by unfold AtActivation at p; omega)
  have diff' := K.compare lo hi w z x last (by unfold AtActivation at p; omega)
  have ok := x.1
  have stop := last.1
  exact ⟨first.2.2.trans_le ((G s).weak diff (by omega)),
    ((G s).weak diff' (by omega)).trans last.2.1⟩

end Grid.Kept

namespace Size.Plan
variable (P : Plan) {l j i a : ℕ}

def startRank (l j : ℕ) := P.place l (29+33*j)+1
def endRank (l j : ℕ) := P.place l (43+33*j)

theorem limits (h : Program.Block l) (hj : j < P.size.countF l) :
    P.size.guards/2 ≤ P.place l (29+33*j) ∧ P.startRank l j ≤ P.endRank l j ∧
      P.endRank l j < P.size.width l - P.size.guards/2 := by
  have u := (P.size.code_inside h hj.le (by decide : 3 ≤ 3)).1
  have v := (P.size.code_inside h (j := j+1) hj (by decide : 0 ≤ 3)).2
  refine ⟨u.trans (slot_mono _ _ (show number j 3 ≤ 29+33*j by unfold number; omega)),?_,
    (slot_mono _ _ (show 43+33*j ≤ number (j+1) 0 by unfold number; omega)).trans_lt v⟩
  have := P.size.pitch_pos l
  have step := slot_step P.size.baseLink (P.size.pitch l) (show 29+33*j < 43+33*j by omega)
  unfold startRank endRank place
  omega

theorem plain_center (h : Program.Block l) (hj : j < P.size.countF l) (u : P.startRank l j ≤ a)
    (v : a < P.endRank l j) : P.program.intra (l+2) a = 118 := by
  rw [P.read h (show 2 ≤ 4 by decide),listStep,Size.kind]
  split
  next eq =>
    let m := (a-P.size.baseLink)/P.size.pitch l
    have left : 29+33*j < m := by
      by_contra! bad
      have lt : P.place l (29+33*j) < a := u
      exact (not_lt_of_ge (eq.le.trans (slot_mono _ _ bad))) lt
    have right : m < 43+33*j := by
      by_contra! bad
      exact (not_lt_of_ge ((slot_mono _ _ bad).trans eq.ge)) v
    change P.dist l 2 (kindAt (P.size.countF l) m) = 118
    unfold kindAt
    split_ifs <;> first | omega | rfl
  next => rfl

namespace Trigger
variable {P} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {h : Program.Block l} {r : Fin 5} (T : P.Trigger f low h j i a r)
include T

theorem middle (s : Fin 5) :
    P.startRank l j ≤ (P.program.grid f low h s).atCol i ∧
      (P.program.grid f low h s).atCol (i+1) ≤ P.endRank l j := by
  obtain ⟨u,w,v⟩ := P.limits h T.valid
  unfold startRank at w
  have x := P.program.grid_find f low h s u (lt_trans (show P.place l (29+33*j) <
    P.endRank l j from w) v)
  have y := P.program.grid_find f low h s (u.trans (by omega)) v
  exact T.kept.bracket T.pos T.held x y

end Trigger
end Size.Plan
end SquareHP.Rails
