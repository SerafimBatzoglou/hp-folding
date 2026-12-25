module

public import HP3D.Reduction

/-! A mixed-radix code for all bounded-turn candidates. The length of
a single run is bounded by the input length, even for unconstrained P gaps. -/
@[expose] public section
namespace HP3D.Search
open FccHP

def compass : List Site :=
  [(1,1,0), (1,-1,0), (-1,1,0), (-1,-1,0),
   (1,0,1), (1,0,-1), (-1,0,1), (-1,0,-1),
   (0,1,1), (0,1,-1), (0,-1,1), (0,-1,-1)]

def face (i : ℕ) := compass[i % 12]'(Nat.mod_lt i (by decide : 0 < 12))

theorem legal (i : ℕ) : face i ∈ dirs :=
  (show ∀ d ∈ compass, d ∈ dirs by decide) _ (List.getElem_mem _)

theorem covers {d : Site} (hd : d ∈ dirs) : ∃ i < 12, face i = d := by
  have h := (show ∀ d ∈ dirs, d ∈ compass by decide) d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  change i < 12 at hi
  exact ⟨i,hi,by simp [face,Nat.mod_eq_of_lt hi]; rfl⟩

def count (n b : ℕ) := (12*(n+1))^b

theorem count_pos (n b : ℕ) : 0 < count n b :=
  Nat.pow_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))

def decode (n : ℕ) : ℕ → ℕ → Path
  | 0, _ => []
  | b+1, t => List.replicate (t / 12 % (n+1)) (face t) ++ decode n b (t / 12 / (n+1))

theorem decoded (n b t : ℕ) :
    Short b (decode n b t) ∧ ∀ d ∈ decode n b t, d ∈ dirs := by
  induction b generalizing t with
  | zero => exact ⟨⟨[],le_rfl,rfl⟩,by simp [decode]⟩
  | succ b ih =>
    obtain ⟨⟨s,ls,hs⟩,m⟩ := ih (t/12/(n+1))
    constructor
    · refine ⟨(t/12%(n+1),face t)::s, Nat.succ_le_succ ls, ?_⟩
      rw [decode, ← hs]
      rfl
    intro d hd
    rw [decode,List.mem_append] at hd
    rcases hd with h | h
    · rw [(List.mem_replicate.mp h).2]
      exact legal _
    exact m d h

theorem encode_head {i l n b j : ℕ} (hi : i < 12) (hl : l ≤ n) (hj : j < count n b) :
    ∃ t < count n (b+1),
      decode n (b+1) t = List.replicate l (face i) ++ decode n b j := by
  let x := l + (n+1)*j
  refine ⟨i + 12*x,?_,?_⟩
  · have hx : x < (n+1) * count n b := by
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (n+1) hj)
      rw [Nat.mul_succ]
      unfold x
      omega
    unfold count at *
    rw [pow_succ',mul_assoc]
    omega
  · have e : (i+12*x)/12 = x := by rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hi,zero_add]
    have f : x / (n+1) = j := by
      rw [show x = l + (n+1)*j from rfl, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (show l < n+1 by omega),zero_add]
    have g : x % (n+1) = l := by
      rw [show x = l + (n+1)*j from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    simp only [decode,e,f,g,face,Nat.add_mul_mod_self_left]
    rfl

theorem complete {n b : ℕ} {p : Path} (h : Short b p)
    (span : p.length ≤ n) (ok : ∀ d ∈ p, d ∈ dirs) :
    ∃ t < count n b, decode n b t = p := by
  induction b generalizing p with
  | zero =>
    obtain ⟨s,ls,rfl⟩ := h
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ls)]
    exact ⟨0,count_pos _ _,rfl⟩
  | succ b ih =>
    suffices ∃ l d q, l ≤ n ∧ d ∈ dirs ∧ Short b q ∧ p = List.replicate l d ++ q by
      obtain ⟨l,d,q,hl,hd,hs,rfl⟩ := this
      obtain ⟨i,hi,rfl⟩ := covers hd
      rw [List.length_append,List.length_replicate] at span
      obtain ⟨j,hj,rfl⟩ := ih hs (by omega) (fun v m => ok v (List.mem_append_right _ m))
      exact encode_head hi hl hj
    obtain ⟨s,ls,rfl⟩ := h
    cases s with
    | nil => exact ⟨0,up,[],Nat.zero_le _,by decide,⟨[],Nat.zero_le _,rfl⟩,rfl⟩
    | cons r s =>
      have sh : Short b (expand s) := ⟨s,Nat.le_of_succ_le_succ ls,rfl⟩
      change (List.replicate r.1 r.2 ++ expand s).length ≤ n at span
      rw [List.length_append,List.length_replicate] at span
      by_cases he : r.1 = 0
      · exact ⟨0,up,expand s,Nat.zero_le _,by decide,sh,by simp [expand,he]⟩
      exact ⟨r.1,r.2,expand s,by omega,ok _ (List.mem_append_left _ (List.mem_replicate.mpr
        ⟨he,rfl⟩)),sh,rfl⟩

end HP3D.Search
