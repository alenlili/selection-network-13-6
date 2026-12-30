import ExactThirteen

/-!
Fourteen-wire halvers in the ExactThirteen model (Lean 4.24.0).
Oliveira, arXiv:2612.27521v1, Corollary 2 and §8.
The list below is SNpy's top7_of_14_L33D9.txt, in file order.
See SNpy-LICENSE.txt for the source notice.
-/
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace ExactFourteen
open LayerCuts Packed

/-- The only numerical premise needed from the thirteen-wire result. -/
theorem layer30 (p : N 13) (ok : Collapses p (starts 13 6)) : 30 ≤ p.length := by
  obtain ⟨out, nd, len, sel⟩ := EarlyContact.ofCollapse (by decide +kernel) (by decide) p ok
  exact ExactThirteen.lower30 p out nd len sel

/-- The two lifts account for either extreme, even on a relabelled active set. -/
theorem lower33 (p : N 14) (out : List (W 14)) (nd : out.Nodup)
    (len : out.length = 7) (sel : Selects p out) : 33 ≤ p.length := by
  have en : EnumW 13 := by decide +kernel
  have lo : Bound (W 14) 13 7 30 := Packed.lift 30 en layer30 true
  have hi : Bound (W 14) 13 6 30 := Packed.lift 30 en layer30 false
  have bound : Bound (W 14) 14 7 33 := PathBounds.three 14 7 30 (by decide) lo hi
  have col := singleton p out nd sel
  rw [len] at col
  have allW : EnumW 14 := by decide +kernel
  apply bound (List.finRange 14) (Layer 7) p allW.1 List.length_finRange _ _ col
  · intro b hb lb _
    refine ⟨fun i => decide (i ∈ b), ⟨b,hb,lb,?_⟩,?_⟩ <;> simp
  · exact fun i h => (h (allW.2 i)).elim

def witness : N 14 :=
  [(7,11),(2,6),(3,13),(0,10),(4,8),(5,9),(2,4),(9,11),(0,3),(10,13),(0,2),
   (11,13),(1,12),(5,7),(6,8),(6,7),(3,6),(7,10),(2,5),(8,11),(1,3),(10,12),
   (4,7),(6,9),(5,8),(3,5),(8,10),(4,6),(7,9),(6,7),(5,6),(7,8),(6,7)]

def winners : List (W 14) := [7,8,9,10,11,12,13]

theorem shape : witness.length = 33 ∧ winners.Nodup ∧ winners.length = 7 ∧
    ∀ g ∈ witness, g.1 ≠ g.2 := by decide +kernel

variable {α : Type}

/-- Same operations as Select13, now on fourteen wires. -/
def applyGate (op : Select13.Ops α) (g : G 14) (x : W 14 → α) (i : W 14) : α :=
  if i = g.1 then op.lo (x g.1) (x g.2)
  else if i = g.2 then op.hi (x g.1) (x g.2)
  else x i

def execute (op : Select13.Ops α) : N 14 → (W 14 → α) → (W 14 → α)
  | [], x => x
  | g :: p, x => execute op p (applyGate op g x)

/-- Covers both reading a bit of each truth-table column and applying a threshold. -/
private theorem mapBits (op : Select13.Ops α) (f : α → Bool)
    (lo : ∀ a b, f (op.lo a b) = (f a && f b))
    (hi : ∀ a b, f (op.hi a b) = (f a || f b))
    (p : N 14) (x : W 14 → α) : (fun i => f (execute op p x i)) = run p (fun i => f (x i)) := by
  induction p generalizing x with
  | nil => rfl
  | cons g p ih =>
    rw [execute, ih, run]
    congr 1
    funext i
    unfold applyGate step
    split
    · exact lo _ _
    · split
      · exact hi _ _
      · rfl

private def bitOps : Select13.Ops Nat := ⟨(· &&& ·), (· ||| ·)⟩
private def columns := execute bitOps witness (fun i => Select13.col 14 i.val)

theorem upper : Selects witness winners := by
  have check : ∀ i j : W 14, i ∉ winners → j ∈ winners →
      columns i &&& columns j = columns i := by decide +kernel
  intro x i j hi hj
  obtain ⟨r, _, eq⟩ := Select13.coverage 14 x
  have read : (fun i => (columns i).testBit r) = run witness x :=
    (mapBits bitOps (fun z => z.testBit r)
      (fun a b => Nat.testBit_and a b r) (fun a b => Nat.testBit_or a b r)
      witness (fun k => Select13.col 14 k.val)).trans (congrArg (run witness) (funext eq))
  rw [← read]
  intro on
  have both := congrArg (fun z : Nat => z.testBit r) (check i j hi hj)
  simpa [Nat.testBit_and, on] using both

theorem exactSize : ThreeLayers.Exact 14 7 33 :=
  ⟨lower33, witness, winners, shape.2.1, shape.2.2.1, upper, shape.1⟩

/-- Every execution permutes the input, including when distinct keys tie. -/
theorem preserves (o : Select13.Order α) (p : N 14) (x : W 14 → α) :
    ∃ f : Label (W 14), execute (Select13.compareOps o) p x = x ∘ f.idx := by
  induction p generalizing x with
  | nil => exact ⟨identity, rfl⟩
  | cons g p ih =>
    rw [execute]
    obtain ⟨f, eq⟩ := ih (applyGate (Select13.compareOps o) g x)
    rw [eq]
    by_cases h : o.le (x g.1) (x g.2) = true
    · refine ⟨f, ?_⟩
      funext i
      simp only [Function.comp_apply, applyGate, Select13.compareOps, if_pos h]
      split <;> simp_all
    · let s : Label (W 14) := identity.flip g.1 g.2
      refine ⟨⟨s.idx ∘ f.idx, fun e => f.inj (s.inj e), ?_⟩, ?_⟩
      · intro i
        obtain ⟨j, rfl⟩ := s.onto i
        obtain ⟨k, rfl⟩ := f.onto j
        exact ⟨k,rfl⟩
      · funext i
        change applyGate _ g x (f.idx i) =
          x (if f.idx i = g.1 then g.2 else if f.idx i = g.2 then g.1 else f.idx i)
        simp only [applyGate, Select13.compareOps, if_neg h]
        split
        · rfl
        · split <;> rfl

def SelectsOn (o : Select13.Order α) (p : N 14) (out : List (W 14)) : Prop :=
  ∀ x : W 14 → α, ∀ i j, i ∉ out → j ∈ out →
    o.le (execute (Select13.compareOps o) p x i) (execute (Select13.compareOps o) p x j) = true

theorem threshold (o : Select13.Order α) (p : N 14) (x : W 14 → α) (t : α) :
    (fun i => o.le t (execute (Select13.compareOps o) p x i)) =
    run p (fun i => o.le t (x i)) := by
  have chain (a b : α) (h : o.le a b = true) :
      o.le t a = (o.le t a && o.le t b) ∧ o.le t b = (o.le t a || o.le t b) := by
    cases e : o.le t a with
    | false => simp
    | true => simp [o.trans t a b e h]
  have gates (a b : α) :
      o.le t ((Select13.compareOps o).lo a b) = (o.le t a && o.le t b) ∧
      o.le t ((Select13.compareOps o).hi a b) = (o.le t a || o.le t b) := by
    by_cases h : o.le a b = true
    · simpa only [Select13.compareOps, if_pos h] using chain a b h
    · simpa only [Select13.compareOps, if_neg h, Bool.and_comm (o.le t b) (o.le t a),
        Bool.or_comm (o.le t b) (o.le t a)] using chain b a ((o.total a b).resolve_left h)
  exact mapBits _ _ (fun a b => (gates a b).1) (fun a b => (gates a b).2) p x

theorem orderedUpper (o : Select13.Order α) : SelectsOn o witness winners := by
  intro x i j hi hj
  let t := execute (Select13.compareOps o) witness x i
  have ok := upper (fun k => o.le t (x k)) i j hi hj
  rw [← threshold] at ok
  exact ok ((o.total t t).elim id id)

theorem exactOrdered (o : Select13.Order α) (a b : α) (strict : o.le b a = false) :
    (∀ (p : N 14) (out : List (W 14)), out.Nodup → out.length = 7 →
      SelectsOn o p out → 33 ≤ p.length) ∧
    ∃ (p : N 14) (out : List (W 14)), out.Nodup ∧ out.length = 7 ∧
      SelectsOn o p out ∧ p.length = 33 := by
  refine ⟨?_, witness, winners, shape.2.1, shape.2.2.1, orderedUpper o, shape.1⟩
  intro p out nd len ok
  apply lower33 p out nd len
  intro x i j hi hj
  let input := fun k => if x k then b else a
  have eq : (fun k => o.le b (input k)) = x := by
    funext k
    cases h : x k <;> simp [input, h, strict, (o.total b b).elim id id]
  have comm := threshold o p input b
  rw [eq] at comm
  rw [← comm]
  exact fun on => o.trans _ _ _ on (ok input i j hi hj)

#print axioms preserves
#print axioms upper
#print axioms exactSize
#print axioms exactOrdered
end ExactFourteen
