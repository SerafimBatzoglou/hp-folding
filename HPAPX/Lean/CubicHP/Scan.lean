module

public import CubicHP.Indices

/-! The two scans recover the exact visit numbers of a row. -/
@[expose] public section
namespace CubicHP
variable {gs : List Gate} {ds : List ℕ} {B i : ℕ}

theorem idle_of_inactive {l : List ℕ} {x : Gate} (h : x ∈ inactive l) : idleGate x = true := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem left_scan (u v : List Gate) (l : List ℕ) (a : ℕ) (pre : AfterHit u)
    (le : a ≤ l.length) :
    leftRun (u ++ inactive l ++ v) (u.length+a) = a := by
  have h : u.reverse.takeWhile idleGate = [] := by
    rcases pre with rfl|⟨p,rfl⟩
    · rfl
    · rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.takeWhile_cons]
      rfl
  have small : a ≤ (inactive l).length := by rwa [inactive_length]
  rw [leftRun,List.append_assoc,take_past (by omega),Nat.add_sub_cancel_left,
    List.take_append_of_le_length small,List.reverse_append,List.takeWhile_append_of_pos,
    h,List.append_nil,List.length_reverse,List.length_take_of_le small]
  exact fun _ hx => idle_of_inactive (List.mem_of_mem_take (List.mem_reverse.mp hx))

theorem right_scan (u v : List Gate) (l : List ℕ) (a : ℕ)
    (post : v.takeWhile idleGate = []) (le : a ≤ l.length) :
    rightRun (u ++ inactive l ++ v) (u.length+a) = l.length-a := by
  have small : a ≤ (inactive l).length := by rwa [inactive_length]
  rw [rightRun,List.append_assoc,List.drop_append,List.drop_of_length_le (by omega),
    List.nil_append,Nat.add_sub_cancel_left,List.drop_append_of_le_length small,
    List.takeWhile_append_of_pos,post,List.append_nil,List.length_drop,inactive_length]
  exact fun _ hx => idle_of_inactive (List.mem_of_mem_drop hx)

theorem Layout.indices (h : Layout B gs ds) (hi : i ≤ gs.length) :
    ∃ z : Row B gs ds, z.level = i ∧ z.first = firstVisit gs i ∧ z.back = returnVisit gs i := by
  obtain ⟨z,rfl,pre⟩ := h.exactRow hi
  have post : z.s.rest.takeWhile idleGate = [] := by
    rcases z.s.resume with ⟨eq,_⟩|⟨t,_,eq,_⟩ <;> rw [eq] <;> rfl
  have left : leftRun gs z.level = z.a :=
    (congrArg (fun l => leftRun l z.level) z.s.logical).trans
      (left_scan _ _ _ _ pre z.le)
  have right : rightRun gs z.level = z.s.l.length-z.a :=
    (congrArg (fun l => rightRun l z.level) z.s.logical).trans
      (right_scan _ _ _ _ post z.le)
  refine ⟨z,rfl,?_⟩
  rw [returnVisit,firstVisit,left,right]
  have := z.s.count
  have := z.le
  unfold Row.level Row.back Row.first
  omega

end CubicHP
