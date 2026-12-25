module

public import SquareFold.TokenScan
public import Mathlib.Data.List.Rotate

/-! Start at the first surviving center. Reattach any balanced
prefix to the very last run so no marked run is split. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type} {A B L : List (α ⊕ β)}

theorem Balanced.join (l : Balanced A) (r : Balanced B) : Balanced (A++B) := by
  refine ⟨?_,by rw [net_append,l.2,r.2]; rfl⟩
  intro U V h
  rcases List.append_eq_append_iff.mp h with ⟨C,rfl,e⟩|⟨C,e,_⟩
  · rw [net_append,l.2]
    have := r.1 _ _ e
    omega
  exact l.1 _ _ e

def attach (R : List (α ⊕ β)) : List (Piece α β) → List (Piece α β)
  | [] => []
  | [p] => [⟨p.plain,p.run++R⟩]
  | p::q::ps => p::attach R (q::ps)

theorem attach_ok (r : Balanced A) (ps : List (Piece α β))
    (v : Valid ps) (ne : ps ≠ []) :
    Valid (attach A ps) ∧ unfoldRow (attach A ps) = unfoldRow ps++A ∧
    (attach A ps).length = ps.length := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    have i := v _ List.mem_cons_self
    have j : Valid ps := fun q k => v q (List.mem_cons_of_mem _ k)
    cases ps with
    | nil =>
      rw [attach]
      exact ⟨j.more (i.join r) _,by simp [unfoldRow,tokens],rfl⟩
    | cons q ps =>
      obtain ⟨h,e,d⟩ := ih j (by simp)
      rw [attach]
      refine ⟨h.more i _,?_,by simp only [List.length_cons,d]⟩
      change tokens p ++ unfoldRow (attach A (q::ps)) = (tokens p ++ unfoldRow (q::ps))++A
      rw [e,List.append_assoc]

def pieces (L : List (α ⊕ β)) :=
  let p := scan (turn L)
  attach p.1 p.2

theorem pieces_ok (h : 0 < net L) :
    Valid (pieces L) ∧ unfoldRow (pieces L) = unfoldRow (scan (turn L)).2 ++ (scan (turn L)).1 ∧
    net L = (pieces L).length := by
  have g := turn_good (by omega : 0 ≤ net L)
  obtain ⟨r,v,e⟩ := scan_good g
  rw [turn_net] at e
  have ne : (scan (turn L)).2 ≠ [] := by
    intro emp
    rw [emp,List.length_nil] at e
    omega
  obtain ⟨z,i,j⟩ := attach_ok r _ v ne
  exact ⟨z,i,by unfold pieces; rw [j]; exact e⟩

theorem project_cycle {γ : Type} (F : List (α ⊕ β) → List γ)
    (add : ∀ X Y, F (X++Y) = F X ++ F Y) (h : 0 < net L) :
    List.IsRotated (F L) (F (unfoldRow (pieces L))) := by
  have q {M X Y : List (α ⊕ β)} (e : M=X++Y) : List.IsRotated (F M) (F (Y++X)) := by
    rw [e,add,add]
    exact List.isRotated_append
  have z : List.IsRotated (F L) (F (turn L)) := q (minimum L).1
  rw [(pieces_ok h).2.1]
  exact z.trans (q (scan_ok (turn L)).1)

theorem circular (h : 0 < net L) : List.IsRotated L (unfoldRow (pieces L)) :=
  project_cycle id (fun _ _ => rfl) h

theorem xs_cycle (h : 0 < net L) : List.IsRotated (xs L) (xs (unfoldRow (pieces L))) :=
  project_cycle xs (fun _ _ => List.filterMap_append) h

theorem ys_cycle (h : 0 < net L) : List.IsRotated (ys L) (ys (unfoldRow (pieces L))) :=
  project_cycle ys (fun _ _ => List.filterMap_append) h

end SquareFold.Alignment
