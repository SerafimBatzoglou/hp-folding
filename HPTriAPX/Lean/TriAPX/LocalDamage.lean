module
public import TriAPX.Level

/-! Outside the inter-unit repairs, the first marker of each pair
either supplies a prescribed edge or is missing from the scan. -/
@[expose] public section
namespace TriAPX.Level
open Finset
variable {w : Word} {p s : ℕ} (L : Level w p) {f : Fold w} {i j : Fin L.n}

theorem touched {b : Bool} (h : L.joins f b i j) :
    i.val ∈ L.repairs f ∧ j.val ∈ L.repairs f := by
  have m := L.in_links h
  have sub : Arches.touched (L.links f b) ⊆ L.repairs f := by
    cases b
    · exact subset_union_right
    exact subset_union_left
  exact ⟨sub (mem_union_left _ (mem_image_of_mem Prod.fst m)),
    sub (mem_union_right _ (mem_image_of_mem Prod.snd m))⟩

theorem linked (cap : Isolated w) {a : Edge w} (ha : a ∈ f.scan)
    (x : root w a.1 ∈ (L.item i).rootsOf) (y : root w a.2 ∈ (L.item j).rootsOf)
    (ne : i ≠ j) : i.val ∈ L.repairs f ∧ j.val ∈ L.repairs f := by
  have order : i.val < j.val := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun t => ne (Fin.ext t)) with k|k
    · exact k
    exact ((f.scan_order cap ha).asymm (L.monotone y x k)).elim
  exact L.touched (b := f.page a) ⟨order,a,ha,rfl,x,y⟩

theorem prescribed (cap : Isolated w) (out : i.val ∉ L.repairs f)
    (t : Fin 4) (seen : ((L.item i).pair t).u ∈ f.scan.biUnion roots) :
    (((L.item i).pair t).pool f).Nonempty := by
  let A := (L.item i).pair t
  have own : A.u ∈ (L.item i).rootsOf := (L.item i).mem_rootsOf.mpr ⟨t,.inl rfl⟩
  obtain ⟨a,ha,m⟩ := mem_biUnion.mp seen
  obtain ⟨_,ne,sub,eq⟩ := f.scanned ha
  have lt := f.scan_order cap ha
  have order := A.order
  change A.u ∈ roots a at m
  simp only [roots,mem_insert,mem_singleton] at m
  rcases m with l|r
  · have marked := sub (show root w a.2 ∈ roots a by simp [roots])
    rcases L.reserved i t _ marked (l.symm ▸ eq : (block w A.u).card = _) with (u|v)|⟨j,n,z⟩
    · exact (ne (l.symm.trans u.symm)).elim
    · exact ⟨a,mem_filter.mpr ⟨ha,l.symm,v⟩⟩
    exact (out (L.linked cap ha (l ▸ own) z n).1).elim
  have marked := sub (show root w a.1 ∈ roots a by simp [roots])
  rcases L.reserved i t _ marked (r.symm ▸ eq.symm : (block w A.u).card = _) with (u|v)|⟨j,n,z⟩
  · exact (ne (u.trans r)).elim
  · change root w a.1 = A.v at v
    rw [v,←r] at lt
    exact (order.asymm lt).elim
  exact (out (L.linked cap ha z (r ▸ own) n.symm).2).elim

def bad (f : Fold w) := univ.filter fun i => ¬(L.item i).good f

def lost (f : Fold w) := (L.bad f).filter fun i => i.val ∉ L.repairs f

theorem omitted (cap : Isolated w) (h : i ∈ L.lost f) :
    ∃ k ∈ markers w \ f.scan.biUnion roots, k ∈ (L.item i).rootsOf := by
  obtain ⟨q,out⟩ := mem_filter.mp h
  have n := (mem_filter.mp q).2
  unfold LocalUnit.good at n
  obtain ⟨t,no⟩ := not_forall.mp n
  exact ⟨_,mem_sdiff.mpr ⟨((L.item i).pair t).left,fun m => no (L.prescribed cap out t m)⟩,
    (L.item i).mem_rootsOf.mpr ⟨t,.inl rfl⟩⟩

theorem missing_count (cap : Isolated w) (odd : OddBlocks w) (f : Fold w) :
    (L.lost f).card ≤ 11 * deficit f := by
  have each (i : L.lost f) := L.omitted cap i.property
  choose k miss own using each
  rw [←card_attach]
  refine le_trans ?_ (f.extract cap odd).2.2.2
  apply card_le_card_of_injOn k (fun i _ => miss i)
  intro i _ j _ eq
  have a := own i
  rw [eq] at a
  apply Subtype.ext
  apply Fin.ext
  exact le_antisymm
    (le_of_not_gt (fun lt => (lt_irrefl _ (L.monotone (own j) a lt))))
    (le_of_not_gt (fun lt => (lt_irrefl _ (L.monotone a (own j) lt))))

theorem damage (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s) (f : Fold w) :
    (L.bad f).card*p ≤ 11*deficit f*p + 4*(L.n-1) := by
  have u : (L.bad f).image Fin.val ⊆ (L.lost f).image Fin.val ∪ L.repairs f := by
    intro y hy
    obtain ⟨a,m,rfl⟩ := mem_image.mp hy
    by_cases h : a.val ∈ L.repairs f
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨m,h⟩))
  have b := (card_le_card u).trans (card_union_le ..)
  rw [card_image_of_injective _ Fin.val_injective,card_image_of_injective _ Fin.val_injective] at b
  have c := Nat.mul_le_mul_right p b
  rw [Nat.add_mul] at c
  exact c.trans (Nat.add_le_add (Nat.mul_le_mul_right p (L.missing_count cap odd f))
    (L.repair_budget cap tail f))

/-- With at most 242 disks per clause on this level, the repair
coefficient in (9.2) can be reduced from 5808 to 968. -/
theorem clause_budget (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    {n : ℕ} (density : L.n ≤ 242*n) (f : Fold w) :
    (L.bad f).card*p ≤ 11*deficit f*p + 968*n :=
  (L.damage cap odd tail f).trans (by omega)

theorem small_level (cap : Isolated w) (odd : OddBlocks w) (f : Fold w) (short : L.n ≤ p) :
    (L.bad f).card ≤ 11*deficit f := by
  have no (b : Bool) : L.links f b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨i,j,⟨lt,a,m,_,u,v⟩,rfl⟩ := L.read he
    obtain ⟨k,eq⟩ := L.period i j lt _ u _ v (f.scanned m).2.2.2
    cases k with
    | zero => rw [Nat.zero_mul] at eq; omega
    | succ k => rw [Nat.succ_mul] at eq; omega
  have eq : L.lost f = L.bad f := by simp [lost,repairs,no,Arches.touched]
  exact eq ▸ L.missing_count cap odd f

end TriAPX.Level
