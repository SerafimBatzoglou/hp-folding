module

public import CubicHP.TrackSuccessor

/-! Recover one contiguous batch of generated markers, the original
interval word that authorized the move, and its first excluded marker. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt
noncomputable section

variable {a : Action} {xs : List Action} {k i j : ℕ} {p : Slot}

theorem Action.owner (m : p ∈ a.slots k i) : p.owner = i := by
  rcases List.mem_append.mp m with x|x
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp x
    rfl
  split at x
  · obtain rfl := List.mem_singleton.mp x
    rfl
  cases x

theorem Action.OK.first_slot (h : a.OK) (k i : ℕ) :
    (a.slots k i)[0]? = some ⟨k,i,false,a.credit 0⟩ := by
  have e : 0 ∉ a.rule.deleted := fun m => lt_irrefl _ (h.fits.2.2.1 _ m).1
  have u : a.width = (a.width-1)+1 := by have := h.fits.1; omega
  unfold Action.slots survivors
  rw [u,List.range_succ_eq_map]
  simp [e]

theorem generate_first (v : ∀ a ∈ xs, a.OK) (k i : ℕ) :
    ∃ r, (generate xs k i)[0]? = some ⟨k,i,false,r⟩ := by
  cases xs with
  | nil => exact ⟨0,rfl⟩
  | cons a xs =>
    have h := (v _ List.mem_cons_self).first_slot k i
    rw [generate,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
    exact ⟨_,h⟩

theorem bonus_owner (m : p ∈ generate xs k i) (b : 0 < p.bonus) :
    p.owner < i+xs.length := by
  induction xs generalizing k i with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact False.elim (Nat.lt_irrefl _ b)
  | cons a xs ih =>
    rw [generate] at m
    rw [List.length_cons]
    rcases List.mem_append.mp m with h|h
    · have := Action.owner h
      omega
    have := ih h
    omega

theorem issue_length (s : Stream) (ds : List Opt.Move) : (issue s ds).length = ds.length := by
  induction ds generalizing s <;> simp_all [issue]

structure Batch (l h : Bool) (s : Stream) (ds : List Opt.Move) (k i j : ℕ) : Prop where
  valid : (issued s ds j).OK
  pos : 0 < (issued s ds j).width
  bound : prefixWidth ds j + (issued s ds j).width ≤ s.length
  legal : Legal l h ((s.drop (prefixWidth ds j)).take (issued s ds j).width) (record ds j).pick
  segment : ∃ start, (∀ r < (batch s ds k i j).length,
      (generate (issue s ds) k i)[start+r]? = (batch s ds k i j)[r]?) ∧
    ∃ credit, (generate (issue s ds) k i)[start+(batch s ds k i j).length]? =
      some ⟨k+prefixWidth ds j+(issued s ds j).width,i+j+1,false,credit⟩

theorem issued_cons (s : Stream) (d : Opt.Move) (ds : List Opt.Move) (j : ℕ) :
    issued s (d::ds) (j+1) = issued (s.drop d.width) ds j := by
  simp only [issued,prefix_cons,List.drop_drop,record,List.getElem?_cons_succ]

theorem owner_ge (m : p ∈ generate xs k i) : i ≤ p.owner := by
  induction xs generalizing k i with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact le_rfl
  | cons a xs ih =>
    rw [generate] at m
    rcases List.mem_append.mp m with h|h
    · exact (Action.owner h).ge
    have := ih h
    omega

theorem owned_mem {s : Stream} {ds : List Opt.Move} (u : j < ds.length)
    (m : p ∈ generate (issue s ds) k i) (e : p.owner = i+j) : p ∈ batch s ds k i j := by
  induction ds generalizing k i j s with
  | nil => cases u
  | cons d ds ih =>
    rw [issue,generate] at m
    cases j with
    | zero =>
      rcases List.mem_append.mp m with h|h
      · simpa [batch,issued,record] using h
      have := owner_ge h
      omega
    | succ j =>
      rw [batch_cons]
      rcases List.mem_append.mp m with h|h
      · have := Action.owner h
        omega
      exact ih (Nat.lt_of_succ_lt_succ u) h (by omega)

theorem batch_valid {s : Stream} {l h : Bool} {ds : List Opt.Move}
    (f : Follows l h s ds) (u : j < ds.length) (k i : ℕ) :
    Batch l h s ds k i j := by
  induction f generalizing k i j with
  | nil => cases u
  | @cons x y q ds b e tail ih =>
    let d : Opt.Move := ⟨x.length,q⟩
    let a := action (x++y) d
    have w : d.width = x.length := rfl
    have m : a.width = x.length := rfl
    have sel : issue (x++y) (d::ds) = a::issue y ds := by
      simp only [issue,w,List.drop_left,a]
    change Batch l h (x++y) (d::ds) k i j
    cases j with
    | zero =>
      have z : issued (x++y) (d::ds) 0 = a := by simp [issued,record,a]
      have r : batch (x++y) (d::ds) k i 0 = a.slots k i := by simp [batch,z]
      obtain ⟨fit,pay⟩ := safe e b
      have p : a.OK := ⟨fit,pay.2 _⟩
      refine ⟨z.symm ▸ p,by rw [z,m]; exact List.length_pos_of_ne_nil b,
        by simp [z,m],?_,?_⟩
      · rw [z,m,prefix_zero,List.drop_zero,List.take_left]
        exact e
      rw [sel,generate,r,z,prefix_zero,Nat.add_zero,Nat.add_zero]
      refine ⟨0,fun r u => by rw [Nat.zero_add,List.getElem?_append_left u],?_⟩
      rw [Nat.zero_add,List.getElem?_append_right le_rfl,Nat.sub_self]
      exact generate_first (account tail).valid _ _
    | succ j =>
      have g := ih (Nat.lt_of_succ_lt_succ u) (k+d.width) (i+1)
      have r : issued (x++y) (d::ds) (j+1) = issued y ds j := by
        rw [issued_cons,w,List.drop_left]
      have v : batch (x++y) (d::ds) k i (j+1) = batch y ds (k+d.width) (i+1) j := by
        rw [batch_cons,w,List.drop_left]
      refine ⟨r.symm ▸ g.valid,r.symm ▸ g.pos,?_,?_,?_⟩
      · rw [r,prefix_cons,List.length_append,w]
        have := g.bound
        omega
      · rw [r,prefix_cons,w,← List.drop_drop,List.drop_left]
        exact g.legal
      rw [v,r,prefix_cons,sel,generate]
      obtain ⟨start,atSlot,c,last⟩ := g.segment
      refine ⟨(a.slots k i).length + start,?_,c,?_⟩
      · intro t l
        rw [Nat.add_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
        exact atSlot t l
      rw [Nat.add_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
        ← Nat.add_assoc k d.width,show i+(j+1)=i+1+j by omega]
      exact last

end
end CubicHP.Ratio.Frontier.Interval.Edit
