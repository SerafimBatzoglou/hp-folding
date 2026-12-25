module
public import Ratio.Tail
public import Ratio.Graph

/-! A forbidden set overapproximates all used sites. Each remembered
H must actually be present. Coordinates are relative to the current H. -/
@[expose] public section
namespace Ratio
open Letter

structure Frame where
  blocked : Site → Prop
  known : Finset Site

def debit : Flag → ℕ
  | .zero => 1
  | _ => 0

theorem zeros_cons (k : Flag) (w : Flags) : zeros (k::w) = debit k + zeros w := by
  cases k <;> simp [zeros,debit,add_comm]

namespace Frame

structure Start (F : Frame) (d : Site) : Prop where
  dir : d ∈ dirs
  safe : ∀ x, Ray 0 d x → F.blocked x
  exactH : ∀ x ∈ F.known, x = 0

structure Stop (F : Frame) (d : Site) : Prop where
  dir : d ∈ dirs
  clear : ∀ x, Ray d d x → ¬ F.blocked x

structure Step (F T : Frame) (k : Flag) (m : Move) (v : ℕ) : Prop where
  legal : m.Legal k
  free : ∀ x, m.used k x → ¬ F.blocked x
  keep : ∀ x, F.blocked x → T.blocked (x - m.q)
  mark : ∀ x, m.used k x → T.blocked (x - m.q)
  known : ∀ x ∈ T.known, x = 0 ∨ m.q + x ∈ F.known
  credit : v + debit k ≤ hits F.known m.q

structure Present (F : Frame) (p : Site) (w : Word) (xs : List Site) : Prop where
  walk : Walk w xs
  last : xs.getLast? = some p
  covered : ∀ x ∈ xs, F.blocked (x - p)
  remembered : ∀ x ∈ F.known, p + x ∈ paint w xs

variable {F T : Frame} {p d : Site} {v n : ℕ} {w : Word} {xs : List Site}

theorem Start.present (s : F.Start d) (l : ℕ) :
    F.Present 0 (polar l [H]) (initial d l) where
  walk := initial_walk s.dir l
  last := by rw [initial,List.getLast?_reverse]; rfl
  covered x m := by rw [sub_zero]; exact s.safe _ (initial_ray m)
  remembered x m := by simp [initial_paint,s.exactH _ m]

theorem Stop.finish (st : F.Stop d) (a : F.Present p w xs) (r : ℕ) :
    Walk (w ++ polar r []) (xs ++ tailSites p d r) := by
  apply a.walk.append (tail_walk st.dir p r)
  · rintro x m y h rfl
    apply st.clear (x-p) _ (a.covered x m)
    obtain ⟨n,e⟩ := tail_ray h
    exact ⟨n,by rw [e]; abel⟩
  · intro x hx y hy
    have eq : p = x := by simpa [a.last] using hx
    subst x
    exact (List.isChain_cons.mp (tail_chain st.dir p r).2).1 y hy

theorem Step.advance {m : Move} (e : F.Step T (flag n) m v) (a : F.Present p w xs) :
    T.Present (p+m.q) (w ++ polar n [H]) (xs ++ m.render p n) ∧
    (inside (paint w xs)).card + 2 * (v + debit (flag n)) ≤
      (inside (paint (w ++ polar n [H]) (xs ++ m.render p n))).card := by
  obtain ⟨seg,chain,last,colors⟩ := e.legal.place p
  have no (x : Site) (h : m.used (flag n) x) : p+x ∉ xs := by
    intro g
    exact e.free _ h (by simpa using a.covered _ g)
  have fresh : p+m.q ∉ paint w xs := fun g => no _ (.inl rfl) (paint_mem g)
  have eq : paint (w ++ polar n [H]) (xs ++ m.render p n) =
      insert (p+m.q) (paint w xs) := by
    rw [paint_append a.walk.size,colors,Finset.union_comm]
    simp
  refine ⟨⟨?_,by simp [List.getLast?_append,last],?_,?_⟩,?_⟩
  · apply a.walk.append seg
    · rintro x mx y my rfl
      obtain ⟨u,g,rfl⟩ := e.legal.used my
      exact no u g mx
    · intro x hx y hy
      have t : p = x := by simpa [a.last] using hx
      subst x
      exact (List.isChain_cons.mp chain).1 _ hy
  · intro x h
    rcases List.mem_append.mp h with old|new
    · rw [sub_add_eq_sub_sub]
      exact e.keep _ (a.covered _ old)
    · obtain ⟨u,g,rfl⟩ := e.legal.used new
      rw [add_sub_add_left_eq_sub]
      exact e.mark _ g
  · intro x h
    rw [eq,Finset.mem_insert]
    rcases e.known _ h with rfl|old
    · exact .inl (add_zero _)
    · rw [add_assoc]
      exact .inr (a.remembered _ old)
  · rw [eq]
    have := remember_credit a.remembered fresh
    have := e.credit
    omega

end Frame
end Ratio
