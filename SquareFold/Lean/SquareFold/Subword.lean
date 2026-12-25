module

public import SquareFold.Merge
public import SquareFold.Orbit

/-! The spacing proof on a projected word. Its target belongs to the
original balanced problem, even when the projected word is unbalanced.
Renaming the two colors preserves every move test. -/
@[expose] public section
namespace SquareFold.Circle
open Partial

variable {n k m j : ℕ} {g : Fin n → ℕ} {c : Fin n → Bool} {f : Fin k → Fin n}

def flip (c : Fin n → Bool) (i : Fin n) := !(c i)

theorem flip_count (c : Fin n → Bool) :
    (Finset.univ.filter fun i => c i = true).card +
    (Finset.univ.filter fun i => flip c i = true).card = n := by
  simpa [flip] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => c i = true)

theorem flip_test (s : Info n) (c : Fin n → Bool) (p : Path n) :
    p.test s (flip c) = p.test s c := by
  have one (a i l : Fin n) (b : Bool) (w : Step n) :
      passes s (flip c) a i l b w = passes s c a i l b w := by
    have neg (x y : Bool) : ((!x) == (!y)) = (x == y) := by cases x <;> cases y <;> rfl
    cases e : w.mode <;> simp [passes,e,flip,neg]
  have all (ws : List (Step n)) (a i l : Fin n) (b : Bool) :
      pathOK s (flip c) a i l b ws = pathOK s c a i l b ws := by
    induction ws generalizing i l b with
    | nil => rfl
    | cons w ws ih =>
      rw [pathOK,pathOK,one,ih]
  exact all _ _ _ _ _

theorem color_choice (p : ∀ i, 0 < g i)
    (a : ∀ i, g i % 2 = 0 ↔ c i = c (next i)) (u : units g < n) :
    ∃ b m j, valid m j b g ∧ (b = c ∨ b = flip c) := by
  let x := (Finset.univ.filter fun i => c i = true).card
  let y := (Finset.univ.filter fun i => flip c i = true).card
  have h : x + y = n := flip_count _
  by_cases l : x ≤ y
  · exact ⟨c,x,y-x,⟨by omega,rfl,p,a,u⟩,Or.inl rfl⟩
  refine ⟨flip c,y,x-y,⟨by omega,rfl,p,?_,u⟩,Or.inr rfl⟩
  intro i
  simp [a,flip]

theorem merged_valid (v : valid m j c g) (hf : StrictMono f) (size : 2 ≤ k) :
    ∃ b u w, valid u w b (merged g f) ∧ (b = c ∘ f ∨ b = flip (c ∘ f)) := by
  apply color_choice _ _ (merged_units v hf size)
  · intro i
    have ne : i ≠ next i := by
      intro eq
      have e := congrArg Fin.val eq
      simp only [next] at e
      split at e <;> omega
    have := dist_pos v.2.2.1 (fun e => ne (hf.injective e))
    unfold merged
    omega
  · intro i
    have q := arc_parity v (f i) (f (next i))
    rw [← merged_gap] at q
    simp only [Function.comp_apply]
    rw [← q]
    omega

theorem fixed_target {s : Info k} {t : Tree k} (v : valid m j c g)
    (hf : StrictMono f) (size : 2 ≤ k) (fit : s.fits (merged g f))
    (h : t.test (fun _ => rungTarget m) (c ∘ f) s = true) :
    Orbit.Wins m g := by
  obtain ⟨b,u,w,valid',change⟩ := merged_valid v hf size
  induction t generalizing s with
  | impossible =>
    rw [Tree.test,decide_eq_true_eq] at h
    exact False.elim (valid'.2.2.2.2.not_ge (h.2.trans (count fit h.1)))
  | leaf p =>
    simp only [Tree.test,Bool.and_eq_true,decide_eq_true_eq] at h
    have good : p.test s b = true := by
      rcases change with rfl|rfl
      · exact h.1.2
      rw [flip_test]; exact h.1.2
    obtain ⟨ok,le⟩ := Path.validated valid' fit good
    obtain ⟨ck,sc⟩ := lift_merged hf size g p.plan
    exact ⟨_,ck.trans ok,h.2.trans (le.trans sc.ge)⟩
  | branch i y z left right =>
    rw [Tree.test,Bool.and_eq_true] at h
    by_cases unit : merged g f i = 1
    · apply left _ h.1
      refine ⟨?_,fit.2⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|b
      · exact unit
      exact fit.1 _ b
    apply right _ h.2
    refine ⟨fit.1,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|b
    · exact unit
    exact fit.2 _ b

def Proves (m : ℕ) (q : List Bool) :=
  2 ≤ q.length ∧ ∃ t : Tree q.length, t.test (fun _ => rungTarget m) q.get empty = true

theorem transfer_sublist {q : List Bool} (v : valid m j c g)
    (sub : q.Sublist (List.ofFn c)) (p : Proves m q) : Orbit.Wins m g := by
  obtain ⟨h,t,test⟩ := p
  obtain ⟨emb,he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  let f : Fin q.length → Fin n := fun i => (emb i).cast (List.length_ofFn (f := c))
  have eq : q.get = c ∘ f := by
    funext i
    rw [he,List.get_ofFn]
    rfl
  have mono : StrictMono f := fun _ _ lt => emb.strictMono lt
  rw [eq] at test
  exact fixed_target v mono h (by simp [Info.fits,empty]) test

end SquareFold.Circle
