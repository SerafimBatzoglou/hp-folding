module

public import FccHP.Offsets

/-! First step of SYNC. Classification for actual PP bonds between
pieces of surviving centers, with no further exceptional set. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {R T N J k M : ℕ} {i j : Idx w} {S : Finset (Idx w)}

structure Ready (f : Fold w) (S : Finset (Idx w)) (R T N J k M : ℕ) (i : Idx w) : Prop where
  clock : f.Clocked N k M J i
  common : f.CommonClock k M i
  gates : f.Presented S R T N k M i

theorem Ready.join (a : f.Ready S R T N J k M i) (b : f.Ready S R T N J k M j)
    (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R)
    {c h : Piece w k M} (ci : c.finish ∈ bonded i) (hj : h.finish ∈ bonded j)
    (edge : Along c.start h.start) :
    ∃ g : f.Gate S R T N c.start, ∃ r : f.Gate S R T N h.start,
      (r.face.normal = g.face.normal ∧
        (f.pos h.start = f.pos c.start + g.face.axis ∨ f.pos h.start = f.pos c.start - g.face.axis)) ∨
      (r.face.normal = -g.face.normal ∧ g.face.Across (f.pos c.start) (f.pos h.start) ∧
        g.face.Offset (r.base-g.base)) := by
  obtain ⟨g⟩ := a.gates c ci
  obtain ⟨r⟩ := b.gates h hj
  refine ⟨g,r,?_⟩
  rcases g.offsets r le room edge with same|⟨op,offset⟩
  · exact .inl same
  · rcases g.join r le room edge with ⟨eq,_⟩|⟨_,c'⟩
    · exact (dir_ne_neg g.face.frame.normal (eq.symm.trans op)).elim
    · exact .inr ⟨op,c',offset⟩

theorem gate_length (f : Fold w) (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T)
    (room : 3*N+4 ≤ R) (length : 400 ≤ k) (wide : 21*k < N)
    (space : Room N M J) (seeds : pieceSeeds w k M ⊆ S) :
    ∃ F : Finset (Idx w),
      (f.discarded S R T).card * (T+1) ≤
        (f.deficit + S.card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*J+1) ≤ (hs w).card * 12 * tipCost M ∧
      ∀ i : Idx w, Center i → i ∉ f.discarded S R T ∪ F → f.Ready S R T N J k M i := by
  obtain ⟨F,sz,good⟩ := f.strip_length_at lo le room length wide space seeds
  refine ⟨F,f.discard_bound S R T,sz,?_⟩
  intro i mid safe
  have c := good _ mid safe
  have common : f.CommonClock k M i := fun _ _ _ _ _ _ _ _ _ _ _ _ a s => c.observed space a s
  have outside : i ∉ f.discarded S R T := fun e => safe (Finset.mem_union_left _ e)
  exact ⟨c,common,present_center mid lo le room length wide (by have := space.rows; omega)
    seeds outside common⟩

theorem pp_length (f : Fold w) (R T k M : ℕ) (lower : 10000 ≤ 2*k) (upper : 2*k ≤ M)
    (large : 10^8*M ≤ R) (align : 100*R ≤ T) :
    ∃ F : Finset (Idx w),
      (f.discarded (pieceSeeds w k M) R T).card * (T+1) ≤
        (f.deficit + (pieceSeeds w k M).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*(R/1000)+1) ≤ (hs w).card * 12 * tipCost M ∧
      ∀ i : Idx w, Center i → i ∉ f.discarded (pieceSeeds w k M) R T ∪ F →
        f.Ready (pieceSeeds w k M) R T (R/4) (R/1000) k M i := by
  change 100000000*M ≤ R at large
  exact f.gate_length (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,by omega⟩ (Finset.Subset.refl _)

end FccHP.Fold
