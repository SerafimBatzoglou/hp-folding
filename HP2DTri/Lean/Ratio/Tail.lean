module
public import Ratio.Move

/-! Initial and final P runs of any length on free rays. -/
@[expose] public section
namespace Ratio
open Letter

def tailSites (a d : Site) : ℕ → List Site
  | 0 => []
  | n+1 => (a+d) :: tailSites (a+d) d n

@[simp] theorem tail_length (a d : Site) (n : ℕ) : (tailSites a d n).length = n := by
  induction n generalizing a <;> simp [tailSites, *]

theorem tail_ray {a d x : Site} {n : ℕ} (h : x ∈ tailSites a d n) : Ray (a+d) d x := by
  induction n generalizing a with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact Ray.here _ _
    · exact (ih m).back

theorem tail_chain {d : Site} (hd : d ∈ dirs) (a : Site) (n : ℕ) :
    (a::tailSites a d n).Nodup ∧ (a::tailSites a d n).IsChain Adj := by
  induction n generalizing a with
  | zero => simp [tailSites]
  | succ n ih =>
    have ne : a ∉ tailSites a d (n+1) :=
      fun m => ahead_not_near hd (Or.inl rfl) (forward hd a).ne.symm (tail_ray m)
    obtain ⟨nd,walk⟩ := ih (a+d)
    exact ⟨List.nodup_cons.mpr ⟨ne,nd⟩,List.isChain_cons_cons.mpr ⟨forward hd a,walk⟩⟩

theorem tail_walk {d : Site} (hd : d ∈ dirs) (a : Site) (n : ℕ) :
    Walk (polar n []) (tailSites a d n) := by
  obtain ⟨nd,walk⟩ := tail_chain hd a n
  exact ⟨by simp,List.nodup_cons.mp nd |>.2,List.isChain_cons.mp walk |>.2⟩

def initial (d : Site) (l : ℕ) := (0 :: tailSites 0 d l).reverse

theorem initial_walk {d : Site} (hd : d ∈ dirs) (l : ℕ) :
    Walk (polar l [H]) (initial d l) := by
  obtain ⟨nd,walk⟩ := tail_chain hd 0 l
  exact ⟨by simp [initial],List.nodup_reverse.mpr nd,
    List.isChain_reverse.mpr (walk.imp fun _ _ a => a.symm)⟩

theorem initial_paint (d : Site) (l : ℕ) : paint (polar l [H]) (initial d l) = {0} := by
  rw [initial,List.reverse_cons,paint_polar l (by simp)]
  simp [paint]

theorem initial_ray {d x : Site} {l : ℕ} (m : x ∈ initial d l) : Ray 0 d x := by
  rcases List.mem_cons.mp (List.mem_reverse.mp m) with rfl|h
  · exact Ray.here _ _
  exact (tail_ray h).back

theorem polar_append (n : ℕ) (w v : Word) :
    polar n w ++ v = polar n (w ++ v) := by
  induction n <;> simp [polar, *]

theorem after_split (n : ℕ) (ns : List ℕ) (r : ℕ) :
    after (n::ns) r = polar n [H] ++ after ns r := by
  rw [after,polar_append]
  rfl

theorem spell_split (l : ℕ) (ns : List ℕ) (r : ℕ) :
    spell l ns r = polar l [H] ++ after ns r := by
  rw [spell,polar_append]
  rfl

theorem polar_empty (a d : Site) (r : ℕ) :
    paint (polar r []) (tailSites a d r) = ∅ := by
  simpa [paint] using paint_polar r (tail_length a d r) [] []

end Ratio
