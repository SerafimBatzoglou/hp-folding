module

public import FccHP.NetChain

/-! Turn a disjunction of equal-size alternatives into a loop, including the empty disjunction. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

theorem tip_pos (t n : ℕ) (v : X → ℕ) (f : Form X) (h : 0 < f.cost) :
    tip t n v f = t+n+f.cost-1 := by
  cases f with
  | leaf => exact False.elim (Nat.lt_irrefl 0 h)
  | lit => rfl
  | bin => rfl

theorem any (f : Y → Form X) (g : Fin m → Y) (t n : ℕ) (v : X → ℕ)
    (h : ∀ y, (f y).cost = k) (p : 0 < k) :
    block t v n (Form.anyOf f (List.ofFn g)) =
      Flat.uniform t k v n (f ∘ g) ++ finish t n k m := by
  induction m generalizing n with
  | zero =>
    simp [Form.anyOf,block,Flat.uniform,finish,chain]
  | succ m ih =>
    let l := List.ofFn (fun i : Fin m => g i.succ)
    have e : (Form.anyOf f l).cost = 1+m*(k+1) := by
      rw [disj f l h]; simp [l]
    have q : Flat.uniform t k v n (f ∘ g) =
        block t v n (f (g 0)) ++ Flat.uniform t k v (n+k) (fun i : Fin m => f (g i.succ)) := by
      unfold Flat.uniform
      rw [List.ofFn_succ,List.flatten_cons]
      simp only [Function.comp_apply,Fin.val_zero,zero_mul,add_zero,Fin.val_succ,Nat.succ_mul]
      simp only [add_assoc,add_comm (_ * k) k]
    rw [List.ofFn_succ,Form.anyOf,block,tip_pos _ _ _ (f (g 0)) (by rw [h]; exact p),
      h,tip_pos _ _ _ (Form.anyOf f l) (by omega),e,ih,q,finish_succ]
    simp only [List.append_assoc,Function.comp_def]
    rw [show t+(n+k)+(1+m*(k+1))-1 = t+(n+k)+m*(k+1) by omega]

theorem alternatives (idx : Y ≃ Fin m) (f : Y → Form X) (t n : ℕ) (v : X → ℕ)
    (h : ∀ y, (f y).cost = k) (p : 0 < k) :
    block t v n (Form.someOf idx f) =
      Flat.uniform t k v n (f ∘ idx.symm) ++ finish t n k m := by
  have a := any (f ∘ idx.symm) (id : Fin m → Fin m) t n v (fun i => h _) p
  simpa only [Form.someOf,List.ofFn_id,Function.comp_id] using a

end FccHP.Net
