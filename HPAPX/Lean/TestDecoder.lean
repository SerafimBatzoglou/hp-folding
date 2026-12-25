import CubicHP

/-! Executable regression test on the full emitted word. The three
    relevant middle indices are 2, 210154 and 420385. The long bends
    realize the two required adjacencies on an otherwise sparse walk.
    This exercises a positive result even though the estimate need not
    force a surviving packet in this small instance. -/

open CubicHP

private def graph : Graph 1 where
  ab := fun _ => (0,0)
  bc := fun _ => (0,0)
  ac := fun _ => (0,0)
  ab_inj := fun _ _ _ => Subsingleton.elim _ _
  bc_inj := fun _ _ _ => Subsingleton.elim _ _
  ac_inj := fun _ _ _ => Subsingleton.elim _ _

private def names : Vertex → Name 1 1 := fun _ _ _ => false
private def p : Fin 1 × Fin 1 := (0,0)

private def route (i : ℕ) : Site :=
  if i ≤ 2 then (0,0,(i : ℤ)-2)
  else if i ≤ 105077 then (0,(i : ℤ)-2,0)
  else if i = 105078 then (1,105075,0)
  else if i ≤ 315269 then (2,210154-(i : ℤ),0)
  else if i ≤ 420385 then (1,(i : ℤ)-420385,0)
  else (1,0,(i : ℤ)-420385)

private theorem route_inj : Function.Injective route := by
  intro i j h
  unfold route at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

set_option maxHeartbeats 600000 in
private theorem route_step (i : ℕ) : Adj (route i) (route (i+1)) := by
  unfold route
  split_ifs <;> try omega
  all_goals
    simp only [Adj,dirs,Finset.mem_insert,Finset.mem_singleton,Prod.mk_sub_mk,Prod.mk.injEq]
    omega

private def bends (w : Word) : Fold w where
  pos i := route i.val
  unique := fun _ _ e => Fin.ext (route_inj e)
  step := by
    intro i j h
    rw [← h]
    exact route_step _

private def broken : Graph 1 :=
  { graph with bc := fun _ => (1,0), bc_inj := fun _ _ _ => Subsingleton.elim _ _ }

private def distinctB (v : Vertex) : Name 1 1 := fun _ _ => v == .B 1

def main : IO Unit := do
  let w := graph.word names
  let pos : 0 < 1 := by decide
  let ids := [(graph.dataId names .AB p).val,(graph.dataId names .BC p).val,
    (graph.returnId names pos p).val]
  unless ids == [2,210154,420385] do
    throw (IO.userError "packet positions changed")
  unless graph.extract names pos (bends w) p == some (p,p) do
    throw (IO.userError "missed comparison on bends")
  unless graph.extract names pos (line w) p == none do
    throw (IO.userError "false positive on line")
  -- With a collision the local comparisons cannot certify the vertex.
  unless broken.extract names pos (bends (broken.word names)) p == some (p,p) do
    throw (IO.userError "unexpected behavior on a deliberate name collision")
  unless (graph.recover names pos (bends w)).card == 1 do
    throw (IO.userError "failed to recover the triangle")
  unless (graph.recover names pos (line w)).card == 0 do
    throw (IO.userError "recovered a triangle without a comparison")
  unless (broken.recover names pos (bends (broken.word names))).card == 0 do
    throw (IO.userError "converted a false vertex match into a triangle")
  let changed := [(broken.dataId distinctB .AB p).val,(broken.dataId distinctB .BC p).val,
    (broken.returnId distinctB pos p).val]
  unless changed == ids && broken.extract distinctB pos (bends (broken.word distinctB)) p == none do
    throw (IO.userError "mismatched B bits passed at the same locations")
  IO.println s!"Decoder and packing passed on bends and line, {w.length} letters, middle indices {ids}"
