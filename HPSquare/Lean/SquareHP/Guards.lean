module

public import SquareHP.Loads

/-! A global count of all full B visits saves two copies of T in the
    lower bound for the number of components covering every B arm. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open scoped Classical
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)

def bArms := Finset.univ.filter fun a : Fin 21 => 11 ≤ a.val

theorem ten : bArms.card = 10 := by decide +kernel

theorem second {i : HPos B.schedule.tape.word} :
    evenIdx i.val = (!B.schedule.tape.firstColor) ↔ B.arms.label i.val ∈ bArms := by
  obtain ⟨p,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 i
  have h := p.side_iff B.schedule.tape
  rw [mem_side,and_iff_right (p.site B.schedule.tape).property] at h
  rw [B.arm_site,bArms,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  rw [← not_lt,← h]
  cases evenIdx (p.site B.schedule.tape).val <;> cases B.schedule.tape.firstColor <;> decide

noncomputable def visited (c : f.graph.ConnectedComponent) :=
  (f.members (!B.schedule.tape.firstColor) c).image (fun i => B.arms.label i.val)

theorem visited_size (c : f.graph.ConnectedComponent) :
    (B.visited f c).card = (f.members (!B.schedule.tape.firstColor) c).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  obtain ⟨⟨_,di⟩,ei⟩ := f.mem_members.mp hi
  obtain ⟨⟨_,dj⟩,ej⟩ := f.mem_members.mp hj
  exact B.only_visit f di dj eq (ei.trans ej.symm)

theorem visited_subset (c : f.graph.ConnectedComponent) : B.visited f c ⊆ bArms := by
  intro a h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact B.second.mp (f.mem_members.mp hi).1.1

theorem limit (c : f.graph.ConnectedComponent) :
    (f.members (!B.schedule.tape.firstColor) c).card ≤ 10 := by
  rw [← B.visited_size,← ten]
  exact Finset.card_le_card (B.visited_subset f c)

noncomputable def spanning := f.rich (!B.schedule.tape.firstColor) 10

theorem all_B {c : f.graph.ConnectedComponent} (mem : c ∈ B.spanning f) :
    B.visited f c = bArms := by
  apply Finset.eq_of_subset_of_card_le (B.visited_subset f c)
  rw [B.visited_size,ten]
  exact (Finset.mem_filter.mp mem).2

theorem visit_exists {c : f.graph.ConnectedComponent} (mem : c ∈ B.spanning f)
    (a : Fin 21) (ha : 11 ≤ a.val) :
    ∃! i : HPos B.schedule.tape.word,
      f.Full i ∧ B.arms.label i.val = a ∧ f.graph.connectedComponentMk i = c := by
  have h : a ∈ B.visited f c := by rw [B.all_B f mem]; simp [bArms,ha]
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
  obtain ⟨⟨_,di⟩,ei⟩ := f.mem_members.mp hi
  refine ⟨i,⟨di,e,ei⟩,?_⟩
  rintro j ⟨dj,hj,ej⟩
  exact B.only_visit f dj di (hj.trans e.symm) (ej.trans ei.symm)

theorem spanning_bound :
    s.guards ≤ (B.spanning f).card + 7*s.extra + 10*(s.ceiling-f.score) := by
  have h := f.count_rich B.schedule.tape.capped (!B.schedule.tape.firstColor) 9 (B.limit f)
  rw [s.second_sites,s.paths,s.deficit] at h
  change 10*s.guards + 2*s.extra ≤ 9*(s.guards + s.extra + (s.ceiling - f.score)) +
    (B.spanning f).card + (s.ceiling-f.score) at h
  omega

theorem many (low : 672*(s.ceiling-f.score) < s.mobile) :
    985*s.anchor < (B.spanning f).card := by
  have h := B.spanning_bound f
  unfold guards extra anchor at *
  omega

end SquareHP.Rails.Size.Program
