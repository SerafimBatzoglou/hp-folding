module
public import TriAPX.Thresholds

/-! Each private advancing gate is tested on both the clause row
and a short row. The two observations must use the same center
and column. -/
@[expose] public section
namespace TriAPX
variable {M m : ℤ} {R : Transit M m}

def Trial.checked (T : Trial R) : Prop :=
  ∃ S : Transit M m, ∃ V : Trial S, S.Short ∧ V.lead ∧ V.schedule (-1000*M) ∧
    T.s = V.s ∧ T.o = V.o

theorem Trial.checked.offset {T : Trial R} (h : T.checked) : 98000*M < T.gamma := by
  obtain ⟨S,V,a,b,c,u,v⟩ := h
  have t := V.reliable a b c
  unfold Trial.gamma
  rw [u,v]
  exact t

structure Bridge (A B : Trial R) (p : ℤ) where
  run : Fin 23 → Trial R
  first : A.ahead (run 0)
  next : ∀ i j, i.val+1 = j.val → (run i).ahead (run j)
  last : (run 22).ahead B
  times : ∀ i, (run i).schedule (p+advanceTime M i.val)
  checked : ∀ i, (run i).checked

namespace Bridge
variable {A B : Trial R} {p : ℤ} (G : Bridge A B p)
    (start : p+8000*M < R.delay A.exit)
include start

theorem step (i : Fin 23) :
    p+advanceLo M (i.val+1) < R.delay (G.run i).exit := by
  apply (G.run i).advance (G.times i) (G.checked i).offset
  by_cases zero : i.val = 0
  · obtain rfl := Fin.ext (show i.val = (0 : Fin 23).val from zero)
    have k := A.next _ G.first (G.times 0)
    exact le_trans start.le k
  let j : Fin 23 := ⟨i.val-1,by omega⟩
  have eq : j.val+1 = i.val := by dsimp [j]; omega
  have prev := step j
  rw [eq] at prev
  exact prev.le.trans ((G.run j).next _ (G.next j i eq) (G.times i))
termination_by i.val
decreasing_by omega

include G in
theorem cross {u : ℤ} (time : B.schedule u) :
    p+192000*M < R.delay B.entry := by
  have r := G.step start 22
  have q := (G.run 22).next _ G.last time
  exact r.trans_le q

end Bridge
end TriAPX
