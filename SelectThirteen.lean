import Std

/-!
Two 30-comparator networks from the accompanying JSON files, in the
original gate order. See SNpy-LICENSE.txt for the source notice.
Each comparison sends the smaller value to its first endpoint.
-/

namespace Select13

abbrev Wire := Fin 13
abbrev Gate := Wire × Wire
abbrev Net := List Gate
abbrev Row (α : Type) := Wire → α

def d9 : Net :=
  [(0,4),(3,6),(11,12),(7,9),(1,10),(3,5),(6,10),(2,8),(0,7),(5,7),
   (4,9),(8,12),(2,11),(4,8),(3,4),(1,11),(4,11),(1,4),(9,12),(6,9),
   (0,6),(2,6),(9,10),(7,11),(8,9),(4,5),(6,7),(5,6),(7,8),(6,7)]

def d10 : Net :=
  [(3,9),(1,5),(0,11),(2,12),(7,10),(6,8),(1,4),(3,6),(0,2),(5,12),
   (4,6),(0,1),(8,10),(9,11),(8,9),(1,8),(5,9),(7,8),(9,11),(2,8),
   (10,12),(9,10),(5,7),(6,8),(2,4),(4,6),(3,7),(6,9),(4,7),(6,7)]

structure Ops (α : Type) where
  lo : α → α → α
  hi : α → α → α

variable {α β : Type}

def step (op : Ops α) (g : Gate) (x : Row α) : Row α := fun i =>
  if i = g.1 then op.lo (x g.1) (x g.2)
  else if i = g.2 then op.hi (x g.1) (x g.2)
  else x i

def run (op : Ops α) : Net → Row α → Row α
  | [], x => x
  | g :: gs, x => run op gs (step op g x)

private theorem mapRun (u : Ops α) (v : Ops β) (f : α → β)
    (lo : ∀ a b, f (u.lo a b) = v.lo (f a) (f b))
    (hi : ∀ a b, f (u.hi a b) = v.hi (f a) (f b))
    (gs : Net) (x : Row α) : (fun i => f (run u gs x i)) = run v gs (fun i => f (x i)) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [run, ih]
    congr 1
    funext i
    unfold step
    split
    · exact lo _ _
    · split
      · exact hi _ _
      · rfl

/- Pack all binary inputs into 13 columns of 8192 bits. On adding a wire
the old rows are repeated in each half, with the new bit 0 then 1. -/
private def high (w : Nat) := (2 ^ w - 1) <<< w
private def twice (w z : Nat) :=
  let low := z % 2 ^ w
  low ||| (low <<< w)

def col : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, 0 => high (2 ^ n)
  | n+1, i+1 => twice (2 ^ n) (col n i)

private theorem highBit (w r : Nat) (b : Bool) (hr : r < w) :
    (high w).testBit (if b then w + r else r) = b := by
  cases b <;> simp [high, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    hr, Nat.not_le.mpr hr]

private theorem twiceBit (w z r : Nat) (b : Bool) (hr : r < w) :
    (twice w z).testBit (if b then w + r else r) = z.testBit r := by
  cases b <;> simp [twice, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    hr, Nat.not_le.mpr hr, show ¬ w + r < w by omega]

theorem coverage (n : Nat) (x : Fin n → Bool) :
    ∃ r, r < 2 ^ n ∧ ∀ i : Fin n, (col n i.val).testBit r = x i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨r, hr, e⟩ := ih (fun i => x i.succ)
    refine ⟨if x 0 then 2 ^ n + r else r, ?_, ?_⟩
    · rw [Nat.pow_succ]
      split <;> omega
    · intro i
      induction i using Fin.cases with
      | zero => exact highBit _ _ _ hr
      | succ j => exact (twiceBit _ _ _ _ hr).trans (e j)

def binary : Ops Bool := ⟨(· && ·), (· || ·)⟩
private def packed : Ops Nat := ⟨(· &&& ·), (· ||| ·)⟩
private def masks (gs : Net) : Row Nat := run packed gs (fun i => col 13 i.val)

abbrev Shape (gs : Net) :=
  gs.length = 30 ∧ ∀ g ∈ gs, g.1 ≠ g.2

private abbrev Test (gs : Net) :=
  ∀ i j : Wire, i.val < 7 → 7 ≤ j.val → masks gs i &&& masks gs j = masks gs i

def Separated (x : Row Bool) :=
  ∀ i j : Wire, i.val < 7 → 7 ≤ j.val → x i = true → x j = true

private theorem unpack (gs : Net) (ht : Test gs) (x : Row Bool) :
    Separated (run binary gs x) := by
  obtain ⟨r, _, eq⟩ := coverage 13 x
  have e : (fun i => (masks gs i).testBit r) = run binary gs x := by
    unfold masks
    rw [mapRun packed binary (fun z => z.testBit r)
      (fun a b => Nat.testBit_and a b r) (fun a b => Nat.testBit_or a b r)]
    exact congrArg (run binary gs) (funext eq)
  rw [← e]
  intro i j hi hj hx
  have h := congrArg (fun a : Nat => a.testBit r) (ht i j hi hj)
  simpa [Nat.testBit_and, hx] using h

theorem shapes : Shape d9 ∧ Shape d10 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem allBits (x : Row Bool) :
    Separated (run binary d9 x) ∧ Separated (run binary d10 x) :=
  ⟨unpack d9 (by decide +kernel) x, unpack d10 (by decide +kernel) x⟩

/- A decidable total preorder suffices. In particular the argument
requires no strictness and no assumption of distinct keys. -/
structure Order (α : Type) where
  le : α → α → Bool
  total : ∀ a b, le a b = true ∨ le b a = true
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true

def compareOps (o : Order α) : Ops α :=
  ⟨fun a b => if o.le a b then a else b, fun a b => if o.le a b then b else a⟩

private theorem cuts (o : Order α) (t a b : α) :
    o.le t ((compareOps o).lo a b) = (o.le t a && o.le t b) ∧
    o.le t ((compareOps o).hi a b) = (o.le t a || o.le t b) := by
  have chain (u v : α) (huv : o.le u v = true) :
      o.le t u = (o.le t u && o.le t v) ∧ o.le t v = (o.le t u || o.le t v) := by
    cases hu : o.le t u with
    | false => simp
    | true => simp [o.trans t u v hu huv]
  by_cases h : o.le a b = true
  · simpa only [compareOps, if_pos h] using chain a b h
  · have hh := (o.total a b).resolve_left h
    simpa only [compareOps, if_neg h, Bool.and_comm (o.le t b) (o.le t a),
      Bool.or_comm (o.le t b) (o.le t a)] using chain b a hh

theorem threshold (gs : Net) (o : Order α) (x : Row α) (t : α) :
    (fun i => o.le t (run (compareOps o) gs x i)) = run binary gs (fun i => o.le t (x i)) :=
  mapRun _ _ (o.le t) (fun a b => (cuts o t a b).1) (fun a b => (cuts o t a b).2) gs x

/-- An explicit pair of mutually inverse index maps preserves multiplicity. -/
def Rearranges (x y : Row α) :=
  ∃ f g : Wire → Wire, (∀ i, f (g i) = i) ∧ (∀ i, g (f i) = i) ∧ ∀ i, y i = x (f i)

private def swap (a b i : Wire) := if i = a then b else if i = b then a else i

private theorem swapTwice (a b i : Wire) : swap a b (swap a b i) = i := by
  by_cases h : i = a
  · subst i
    by_cases e : b = a <;> simp [swap, e]
  · by_cases e : i = b
    · subst i
      simp [swap, h]
    · simp [swap, h, e]

private theorem gatePerm (o : Order α) (g : Gate) (x : Row α) :
    Rearranges x (step (compareOps o) g x) := by
  by_cases h : o.le (x g.1) (x g.2) = true
  · refine ⟨id, id, fun _ => rfl, fun _ => rfl, ?_⟩
    intro i
    simp only [step, compareOps, if_pos h, id_eq]
    split <;> simp_all
  · refine ⟨swap g.1 g.2, swap g.1 g.2, swapTwice _ _, swapTwice _ _, ?_⟩
    intro i
    simp only [step, compareOps, if_neg h, swap]
    split
    · rfl
    · split <;> rfl

theorem preserves (gs : Net) (o : Order α) (x : Row α) :
    Rearranges x (run (compareOps o) gs x) := by
  induction gs generalizing x with
  | nil => exact ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨a, b, ab, ba, e⟩ := gatePerm o g x
    obtain ⟨c, d, cd, dc, f⟩ := ih (step (compareOps o) g x)
    exact ⟨a ∘ c, d ∘ b, fun i => by simp [cd, ab], fun i => by simp [ba, dc],
      fun i => (f i).trans (e (c i))⟩

def TopSix (gs : Net) (o : Order α) :=
  ∀ x : Row α, Rearranges x (run (compareOps o) gs x) ∧
    ∀ i j : Wire, i.val < 7 → 7 ≤ j.val →
      o.le (run (compareOps o) gs x i) (run (compareOps o) gs x j) = true

theorem liftBits (gs : Net) (ok : ∀ x, Separated (run binary gs x)) (o : Order α) :
    TopSix gs o := by
  intro x
  refine ⟨preserves gs o x, ?_⟩
  intro i j hi hj
  let a := run (compareOps o) gs x i
  have good := ok (fun k => o.le a (x k))
  rw [← threshold] at good
  exact good i j hi hj ((o.total a a).elim id id)

theorem selectors (o : Order α) : TopSix d9 o ∧ TopSix d10 o :=
  ⟨liftBits d9 (fun x => (allBits x).1) o, liftBits d10 (fun x => (allBits x).2) o⟩

#print axioms coverage
#print axioms shapes
#print axioms allBits
#print axioms threshold
#print axioms preserves
#print axioms selectors

end Select13
