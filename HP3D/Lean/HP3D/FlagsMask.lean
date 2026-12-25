module

public import HP3D.Mask

/-! Reduce compatibility of visible colors to a masked equality.
No assumptions on which marks are realizable are needed here. -/
@[expose] public section
namespace HP3D.Mask
open FccHP Upper Finset

def visible (d : Site) := dirs.filter fun u => u = -d ∨ d+u ∈ dirs
def pattern (d : Site) (s : Finset Site) :=
  dirs.filter fun u => d+u ∈ dirs ∧ d+u ∈ s

def incoming (o : ℕ) (d : Site) (s : Finset Site) :=
  decide (d ∉ s) && (o &&& code (visible d) == code (pattern d s))

theorem incoming_spec {o : Finset Site} (ho : o ⊆ dirs) (d : Site) (s : Finset Site) :
    incoming (code o) d s ↔ Trio.incoming o d s := by
  simp only [incoming,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,← code_inter,
    code_eq (inter_subset_left.trans ho) (show pattern d s ⊆ dirs from filter_subset _ _),
    Trio.incoming]
  have zero : (0 : Site) ∉ dirs := by decide
  constructor
  · rintro ⟨n,h⟩
    refine ⟨?_,n,?_⟩
    · intro m
      have i : -d ∈ o ∩ visible d :=
        mem_inter.mpr ⟨m,mem_filter.mpr ⟨ho m,Or.inl rfl⟩⟩
      rw [h] at i
      exact zero (by simpa using (mem_filter.mp i).2.1)
    intro u a b
    have i := Finset.ext_iff.mp h u
    simpa [visible,pattern,a,b] using i
  rintro ⟨n,t,h⟩
  refine ⟨t,?_⟩
  ext u
  by_cases a : u ∈ dirs
  · by_cases b : d+u ∈ dirs
    · simp [visible,pattern,a,b,h u a b]
    · by_cases e : u = -d
      · subst u; simp [visible,pattern,zero,n]
      simp [visible,pattern,e,b]
  simp [visible,pattern,a]

def faceSet (t : Trio) : Finset Site := {t.p,t.q,t.r}

def keep (t : Trio) (o : ℕ) :=
  o == code (faceSet t) || o == code (crown t.p) ||
    o == code (crown t.q) || o == code (crown t.r)

def ends (t : Trio) (o : ℕ) :=
  !keep t o && (incoming o t.step (faceSet t) || incoming o t.step (crown t.p) ||
    incoming o t.step (crown t.q) || incoming o t.step (crown t.r))

def place (t : Trio) (o : ℕ) :=
  (!(o == code (crown t.p)) && incoming o (t.q-t.r) (crown t.p)) ||
  (!(o == code (crown t.q)) && incoming o (t.p-t.r) (crown t.q))

def starts (t : Trio) (o : ℕ) := o == code (crown t.p)

theorem face_sub {t : Trio} (ht : t ∈ bearings) : faceSet t ⊆ dirs := by
  obtain ⟨a,b,c,_⟩ := Trio.moves _ ht
  intro x h
  simp [faceSet] at h
  rcases h with rfl|rfl|rfl <;> assumption

theorem crown_sub (p : Site) : crown p ⊆ dirs := filter_subset _ _

theorem keep_spec {o : Finset Site} (ho : o ⊆ dirs) {t : Trio} (ht : t ∈ bearings) :
    keep t (code o) ↔ t.keeps o := by
  simp only [keep,Bool.or_eq_true,beq_iff_eq,code_eq ho (face_sub ht),code_eq ho (crown_sub _),
    Trio.keeps,or_assoc]
  rfl

theorem ends_spec {o : Finset Site} (ho : o ⊆ dirs) {t : Trio} (ht : t ∈ bearings) :
    ends t (code o) ↔ t.endAt o := by
  simp only [ends,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,Bool.or_eq_true,
    Bool.eq_false_iff,ne_eq,keep_spec ho ht,incoming_spec ho,Trio.endAt,faceSet,or_assoc]

theorem place_spec {o : Finset Site} (ho : o ⊆ dirs) (t : Trio) :
    place t (code o) ↔ t.slot o := by
  simp only [place,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,Bool.or_eq_true,
    Bool.eq_false_iff,beq_iff_eq,code_eq ho (crown_sub _),incoming_spec ho,Trio.slot,ne_eq]

theorem starts_spec {o : Finset Site} (ho : o ⊆ dirs) (t : Trio) :
    starts t (code o) ↔ initial t o := by
  simp only [starts,beq_iff_eq,code_eq ho (crown_sub _),initial]

theorem distinct : triples.Nodup := by decide +kernel

def tally (p : Trio → ℕ → Bool) (o : ℕ) :=
  (triples.map fun t => if p t o then 1 else 0).sum

theorem tally_spec {p : Trio → ℕ → Bool} {a : Property} [∀ t s, Decidable (a t s)]
    {o : Finset Site} (h : ∀ t ∈ bearings, p t (code o) ↔ a t o) :
    tally p (code o) = occurs a o := by
  rw [tally,← List.sum_toFinset _ distinct,occurs,card_filter]
  exact sum_congr rfl fun t ht => if_congr (h t ht) rfl rfl

def plus (o : ℕ) := 19*count o + tally keep o + 9*tally ends o + 45*tally place o
def minus (o : ℕ) := 11*tally starts o

theorem load_eq {o : Finset Site} (ho : o ⊆ dirs) (m : ℕ) :
    load o m = (plus (code o) : ℤ) - minus (code o) - (if 0 < m then 63 else 0) := by
  rw [plus,minus,count_spec ho,tally_spec (a:=Trio.keeps) (fun _ ht => keep_spec ho ht),
    tally_spec (a:=Trio.endAt) (fun _ ht => ends_spec ho ht),
    tally_spec (a:=Trio.slot) (fun t _ => place_spec ho t),
    tally_spec (a:=initial) (fun t _ => starts_spec ho t)]
  unfold load
  split <;> omega

end HP3D.Mask
