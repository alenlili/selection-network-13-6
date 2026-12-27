import Std

/-!
Soundness lemmas for binary selection-network lower bounds.
These are statements about actual gates and sets of rows. They do not
assume that any particular tree was parsed or that all cases were visited.
-/

namespace LayerCuts

abbrev Row (ι : Type) := ι → Bool
abbrev Family (ι : Type) := Row ι → Prop
abbrev Gate (ι : Type) := ι × ι
abbrev Net (ι : Type) := List (Gate ι)

variable {ι : Type} [DecidableEq ι]

def step (g : Gate ι) (x : Row ι) : Row ι := fun i =>
  if i = g.1 then x g.1 && x g.2
  else if i = g.2 then x g.1 || x g.2
  else x i

def run : Net ι → Row ι → Row ι
  | [], x => x
  | g :: gs, x => run gs (step g x)

def Collapses (gs : Net ι) (X : Family ι) :=
  ∀ x, X x → ∀ y, X y → run gs x = run gs y

def Image (gs : Net ι) (X : Family ι) : Family ι :=
  fun y => ∃ x, X x ∧ run gs x = y

def Varies (X : Family ι) (w : ι) :=
  ∃ x y, X x ∧ X y ∧ x w ≠ y w

theorem runAppend (p q : Net ι) (x : Row ι) : run (p ++ q) x = run q (run p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem suffix (p q : Net ι) (X : Family ι) :
    Collapses (p ++ q) X ↔ Collapses q (Image p X) := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [runAppend] using h x hx y hy
  · intro h x hx y hy
    rw [runAppend, runAppend]
    exact h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩

private def swap (a b i : ι) := if i = a then b else if i = b then a else i

private theorem twice (a b i : ι) : swap a b (swap a b i) = i := by
  by_cases h : i = a
  · subst i
    by_cases e : b = a <;> simp [swap, e]
  · by_cases e : i = b
    · subst i
      simp [swap, h]
    · simp [swap, h, e]

private theorem gateCases (g : Gate ι) (x : Row ι) :
    step g x = x ∨ step g x = x ∘ swap g.1 g.2 := by
  by_cases h : x g.1 = true ∧ x g.2 = false
  · right
    funext i
    simp only [step, Function.comp_apply, swap]
    split
    · simp [h.1, h.2]
    · split <;> simp [h.1, h.2]
  · left
    funext i
    unfold step
    split
    · subst i
      cases ha : x g.1 <;> cases hb : x g.2 <;> simp_all
    · split
      · subst i
        cases ha : x g.1 <;> cases hb : x g.2 <;> simp_all
      · rfl

private theorem coverLength {α : Type} {xs ys : List α}
    (nd : xs.Nodup) (h : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have hm := h x List.mem_cons_self
    have l := List.length_erase_of_mem hm
    have hl := ih (ys := ys.erase x) tail (by
      intro a ha
      have ne : a ≠ x := fun e => fresh (e ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (h _ (List.mem_cons_of_mem _ ha)))
    have nz : 0 < ys.length := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

/-- Support of a row, given without dependence on a specific bit encoding. -/
def Layer (k : Nat) : Family ι := fun x =>
  ∃ s : List ι, s.Nodup ∧ s.length = k ∧ ∀ i, x i = true ↔ i ∈ s

private theorem keepLayer (gs : Net ι) (k : Nat) (x : Row ι)
    (h : Layer k x) : Layer k (run gs x) := by
  induction gs generalizing x with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    rcases gateCases g x with he | he
    · exact he.symm ▸ h
    rw [he]
    obtain ⟨s,nd,len,mem⟩ := h
    refine ⟨s.map (swap g.1 g.2), ?_, by simp [len], ?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ nd
      intro a b ne eq
      exact ne (by simpa only [twice] using congrArg (swap g.1 g.2) eq)
    · intro i
      simp only [Function.comp_apply, mem, List.mem_map]
      constructor
      · exact fun hi => ⟨_, hi, twice _ _ _⟩
      · rintro ⟨j, hj, rfl⟩
        rwa [twice]

def Selects (gs : Net ι) (out : List ι) :=
  ∀ x : Row ι, ∀ i j, i ∉ out → j ∈ out → run gs x i = true → run gs x j = true

private theorem outside (gs : Net ι) (out : List ι) (nd : out.Nodup) (ok : Selects gs out)
    (x : Row ι) (hx : Layer out.length x) (i : ι) (hi : run gs x i = true) : i ∈ out := by
  obtain ⟨s,ns,len,mem⟩ := keepLayer gs _ x hx
  apply Classical.byContradiction
  intro hn
  have le := coverLength (ys := s) (List.nodup_cons.mpr ⟨hn, nd⟩) (by
    intro j hj
    apply (mem j).mp
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi
    · exact ok x i j hn hj hi)
  simp [len] at le
  omega

/-- A selector has a single image on the layer with exactly k ones. -/
theorem singleton (gs : Net ι) (out : List ι) (nd : out.Nodup) (ok : Selects gs out) :
    Collapses gs (Layer out.length) := by
  have exactOut (x : Row ι) (hx : Layer out.length x) (i : ι) :
      run gs x i = true ↔ i ∈ out := by
    refine ⟨outside gs out nd ok x hx i, ?_⟩
    intro hi
    obtain ⟨s,ns,len,mem⟩ := keepLayer gs _ x hx
    apply (mem i).mpr
    apply Classical.byContradiction
    intro hn
    have le := coverLength (ys := out) (List.nodup_cons.mpr ⟨hn, ns⟩) (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact outside gs out nd ok x hx j ((mem j).mpr hj))
    simp [len] at le
    omega
  intro x hx y hy
  funext i
  exact Bool.eq_iff_iff.mpr ((exactOut x hx i).trans (exactOut y hy i).symm)

/- Each output has at most two possible predecessors at a given gate.
It suffices to construct a covering list. Duplicates in it do no harm. -/
private theorem preimages (gs : Net ι) (y : Row ι) :
    ∃ xs : List (Row ι), xs.length = 2 ^ gs.length ∧ ∀ x, run gs x = y → x ∈ xs := by
  induction gs with
  | nil => exact ⟨[y], rfl, fun _ h => List.mem_singleton.mpr h⟩
  | cons g gs ih =>
    obtain ⟨xs, hl, covers⟩ := ih
    refine ⟨xs ++ xs.map (fun z => z ∘ swap g.1 g.2), ?_, ?_⟩
    · simp [hl, Nat.pow_succ, Nat.mul_two]
    · intro x hx
      have hm := covers (step g x) hx
      rcases gateCases g x with he | he
      · exact List.mem_append_left _ (he ▸ hm)
      · apply List.mem_append_right
        refine List.mem_map.mpr ⟨_, hm, ?_⟩
        funext i
        simp [he, twice]

theorem rowCut (gs : Net ι) (X : Family ι) (h : Collapses gs X)
    (rows : List (Row ι)) (nd : rows.Nodup) (inX : ∀ x ∈ rows, X x) :
    rows.length ≤ 2 ^ gs.length := by
  cases rows with
  | nil => simp
  | cons y ys =>
    obtain ⟨zs, hl, hz⟩ := preimages gs (run gs y)
    rw [← hl]
    exact coverLength nd (fun x hx => hz x (h x (inX x hx) y (inX y List.mem_cons_self)))

def Avoids (gs : Net ι) (w : ι) := ∀ g ∈ gs, w ≠ g.1 ∧ w ≠ g.2

private theorem unchanged (gs : Net ι) (w : ι) (h : Avoids gs w) (x : Row ι) :
    run gs x w = x w := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have a := h g List.mem_cons_self
    rw [run, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    simp [step, a.1, a.2]

theorem mustTouch (gs : Net ι) (X : Family ι) (h : Collapses gs X)
    (w : ι) (v : Varies X w) : ¬ Avoids gs w := by
  rintro ha
  obtain ⟨x,y,hx,hy,ne⟩ := v
  exact ne (by simpa only [unchanged gs w ha] using congrFun (h x hx y hy) w)

theorem columnCut (gs : Net ι) (X : Family ι) (h : Collapses gs X)
    (ws : List ι) (nd : ws.Nodup) (mixed : ∀ w ∈ ws, Varies X w) :
    ws.length ≤ 2 * gs.length := by
  have hl : (gs.map Prod.fst ++ gs.map Prod.snd).length = 2 * gs.length := by
    simp [Nat.two_mul]
  rw [← hl]
  apply coverLength nd
  intro w hw
  apply Classical.byContradiction
  intro hn
  apply mustTouch gs X h w (mixed w hw)
  intro g hg
  exact ⟨fun e => hn (List.mem_append_left _ (List.mem_map.mpr ⟨_, hg, e.symm⟩)),
    fun e => hn (List.mem_append_right _ (List.mem_map.mpr ⟨_, hg, e.symm⟩))⟩

/- Reusing a suffix requires one common relabelling of whole words. -/
structure Label (ι : Type) where
  idx : ι → ι
  inj : ∀ {a b}, idx a = idx b → a = b
  onto : ∀ b, ∃ a, idx a = b

def identity : Label ι := ⟨id, fun h => h, fun b => ⟨b,rfl⟩⟩

def Label.flip (p : Label ι) (a b : ι) : Label ι where
  idx := p.idx ∘ swap a b
  inj := by
    intro x y h
    exact (by simpa only [twice] using congrArg (swap a b) (p.inj h))
  onto := by
    intro v
    obtain ⟨u,rfl⟩ := p.onto v
    exact ⟨swap a b u, by simp [twice]⟩

omit [DecidableEq ι] in
private theorem Label.cancel (p : Label ι) {x y : Row ι} (h : x ∘ p.idx = y ∘ p.idx) : x = y := by
  funext i
  obtain ⟨j,rfl⟩ := p.onto i
  exact congrFun h j

def Label.rename (p : Label ι) (g : Gate ι) : Gate ι := (p.idx g.1, p.idx g.2)

private theorem renameStep (p : Label ι) (g : Gate ι) (x : Row ι) :
    step (p.rename g) x ∘ p.idx = step g (x ∘ p.idx) := by
  have eq (a b : ι) : p.idx a = p.idx b ↔ a = b := ⟨p.inj, congrArg _⟩
  funext i
  simp only [step, Label.rename, Function.comp_apply, eq]

theorem renameRun (p : Label ι) (gs : Net ι) (x : Row ι) :
    run (gs.map p.rename) x ∘ p.idx = run gs (x ∘ p.idx) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons, run, ih, renameStep, run]

theorem reuse (p : Label ι) (X Y : Family ι) (same : ∀ y, Y y → X (y ∘ p.idx))
    (gs : Net ι) (h : Collapses gs X) : Collapses (gs.map p.rename) Y := by
  intro x hx y hy
  apply p.cancel
  rw [renameRun, renameRun]
  exact h _ (same _ hx) _ (same _ hy)

theorem shorter (p q alt : Net ι) (X : Family ι) (f : Label ι)
    (same : ∀ y, Image alt X y → Image p X (y ∘ f.idx))
    (ok : Collapses (p ++ q) X) (shorterPrefix : alt.length < p.length) :
    ∃ gs : Net ι, Collapses gs X ∧ gs.length < (p ++ q).length := by
  refine ⟨alt ++ q.map f.rename, (suffix _ _ _).mpr ?_, by simp [shorterPrefix]⟩
  exact reuse f _ _ same q ((suffix _ _ _).mp ok)

/- If one ordering never occurs, the gate acts as a fixed permutation.
The same global relabelling argument lets the reader try one orientation. -/
def Useful (X : Family ι) (g : Gate ι) :=
  ∀ bit : Bool, ∃ x, X x ∧ x g.1 = bit ∧ x g.2 = !bit

private def ordering (g : Gate ι) (bit : Bool) : Label ι :=
  if bit then identity else identity.flip g.1 g.2

private theorem fixedGate (g : Gate ι) (bit : Bool) (x : Row ι)
    (h : ¬(x g.1 = bit ∧ x g.2 = !bit)) : step g x = x ∘ (ordering g bit).idx := by
  funext i
  cases bit <;> by_cases a : i = g.1 <;> by_cases b : i = g.2 <;>
    cases ha : x g.1 <;> cases hb : x g.2 <;>
    simp_all [step, ordering, identity, Label.flip, swap]

theorem usefulInShortest (p q : Net ι) (g : Gate ι) (X : Family ι)
    (ok : Collapses ((p ++ [g]) ++ q) X)
    (best : ∀ gs, Collapses gs X → ((p ++ [g]) ++ q).length ≤ gs.length) :
    Useful (Image p X) g := by
  intro bit
  apply Classical.byContradiction
  intro bad
  have same : ∀ y, Image p X y → Image (p ++ [g]) X (y ∘ (ordering g bit).idx) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x,hx,?_⟩
    rw [runAppend]
    exact fixedGate _ _ _ (fun h => bad ⟨_,⟨x,hx,rfl⟩,h⟩)
  obtain ⟨gs,h,lt⟩ := shorter _ _ _ _ _ same ok (by simp)
  exact Nat.not_le.mpr lt (best gs h)

private theorem flipStep (g : Gate ι) (x : Row ι) :
    step g x = step (g.2,g.1) x ∘ (identity.flip g.1 g.2).idx := by
  funext i
  by_cases e : g.2 = g.1
  · by_cases a : i = g.1 <;> simp_all [step, identity, Label.flip, swap]
  · by_cases a : i = g.1 <;> by_cases b : i = g.2 <;>
      simp_all [step, identity, Label.flip, swap, Bool.and_comm, Bool.or_comm, Ne.symm e]

theorem reverseGate (p q : Net ι) (g : Gate ι) (X : Family ι)
    (ok : Collapses ((p ++ [g]) ++ q) X) :
    ∃ suffix' : Net ι, suffix'.length = q.length ∧
      Collapses ((p ++ [(g.2,g.1)]) ++ suffix') X := by
  refine ⟨q.map (identity.flip g.1 g.2).rename, List.length_map _, (suffix _ _ _).mpr ?_⟩
  refine reuse (identity.flip g.1 g.2) _ _ ?_ q ((suffix _ _ _).mp ok)
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨x,hx,?_⟩
  rw [runAppend, runAppend]
  exact flipStep g (run p x)

/- Extreme path deletion. The deleted wire is left idle, so the smaller
network has the same index type. Its fixed column can simply be ignored. -/
abbrev Hit (w : ι) (g : Gate ι) := w = g.1 ∨ w = g.2
def dest (e : Bool) (g : Gate ι) := if e then g.2 else g.1

def path (e : Bool) (w : ι) : Net ι → ι × Nat
  | [] => (w, 0)
  | g :: gs =>
    if Hit w g then
      let t := path e (dest e g) gs
      (t.1, t.2 + 1)
    else path e w gs

private theorem extremeStep (g : Gate ι) (e : Bool) (w : ι) (x : Row ι)
    (hit : Hit w g) (bit : x w = e) : step g x = x ∘ swap w (dest e g) := by
  funext i
  cases e <;> rcases hit with rfl | rfl <;>
    by_cases a : i = g.1 <;> by_cases b : i = g.2 <;>
    simp_all [step, dest, swap]

private theorem flipDest (p : Label ι) (w j : ι) : (p.flip w j).idx j = p.idx w := by
  by_cases h : j = w <;> simp [Label.flip, swap, h]

/-- Invariant for deleting the path from a network with an arbitrary
initial wire labelling. The final labelling works for every allowed input. -/
theorem bypass (gs : Net ι) (e : Bool) (w : ι) (p : Label ι) :
    ∃ (small : Net ι) (t : Label ι),
      small.length + (path e w gs).2 = gs.length ∧
      Avoids small (p.idx w) ∧ (∀ i, Avoids gs i → Avoids small (p.idx i)) ∧
      t.idx (path e w gs).1 = p.idx w ∧
      ∀ y : Row ι, y (p.idx w) = e → run small y ∘ t.idx = run gs (y ∘ p.idx) := by
  induction gs generalizing w p with
  | nil => exact ⟨[], p, rfl, by simp [Avoids], by simp [Avoids], rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
    by_cases h : Hit w g
    · obtain ⟨a,t,len,idle,other,last,eq⟩ := ih (dest e g) (p.flip w (dest e g))
      rw [flipDest] at idle last eq
      refine ⟨a, t, ?_, idle, ?_, ?_, ?_⟩
      · simp only [path, if_pos h, List.length_cons]
        omega
      · intro i hi
        have pair := hi g List.mem_cons_self
        have ne : i ≠ w := by rcases h with rfl | rfl <;> simp_all
        have nj : i ≠ dest e g := by unfold dest; split <;> simp_all
        simpa [Label.flip, swap, ne, nj] using
          other i (fun v hv => hi v (List.mem_cons_of_mem _ hv))
      · simpa only [path, if_pos h] using last
      · intro y hy
        rw [run, extremeStep _ _ _ _ h hy, eq y hy]
        rfl
    · obtain ⟨a,t,len,idle,other,last,eq⟩ := ih w p
      have ha : p.idx w ≠ p.idx g.1 := fun he => h (Or.inl (p.inj he))
      have hb : p.idx w ≠ p.idx g.2 := fun he => h (Or.inr (p.inj he))
      refine ⟨p.rename g :: a, t, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [path, if_neg h, List.length_cons]
        omega
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨ha, hb⟩
        · exact idle v hv
      · intro i hi v hv
        have pair := hi g List.mem_cons_self
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨fun e => pair.1 (p.inj e), fun e => pair.2 (p.inj e)⟩
        · exact other i (fun r hr => hi r (List.mem_cons_of_mem _ hr)) v hv
      · simpa only [path, if_neg h] using last
      · intro y hy
        have hs : step (p.rename g) y (p.idx w) = e := by
          simp [step, Label.rename, ha, hb, hy]
        rw [run, eq _ hs, renameStep, run]

/-- Restrict the original input bit before taking the image. -/
def Fixed (X : Family ι) (w : ι) (e : Bool) : Family ι := fun x => X x ∧ x w = e

def Projection (p a : Net ι) (X : Family ι) (w : ι) (e : Bool) (t : Label ι) :=
  t.idx (path e w p).1 = w ∧
  ∀ y : Row ι, Image a (Fixed X w e) y ↔
    ∃ x, X x ∧ x w = e ∧ run p x = y ∘ t.idx

theorem deleteSplit (p q : Net ι) (X : Family ι) (e : Bool) (w : ι)
    (ok : Collapses (p ++ q) X) :
    ∃ (a b : Net ι) (t : Label ι),
      a.length + (path e w p).2 = p.length ∧
      b.length + (path e (path e w p).1 q).2 = q.length ∧
      Avoids (a ++ b) w ∧ Collapses (a ++ b) (Fixed X w e) ∧
      Projection p a X w e t := by
  obtain ⟨a,t,al,ai,_,last,ae⟩ := bypass p e w identity
  change t.idx (path e w p).1 = w at last
  change ∀ y : Row ι, y w = e → run a y ∘ t.idx = run p y at ae
  obtain ⟨b,u,bl,bi,_,_,be⟩ := bypass q e (path e w p).1 t
  rw [last] at bi be
  refine ⟨a,b,t,al,bl,?_,?_,last,?_⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (ai g) (bi g)
  · intro x hx y hy
    apply u.cancel
    have fix (z : Row ι) (hz : z w = e) : run a z w = e :=
      (unchanged a w ai z).trans hz
    rw [runAppend, runAppend, be _ (fix x hx.2), be _ (fix y hy.2),
      ae _ hx.2, ae _ hy.2, ← runAppend, ← runAppend]
    exact ok x hx.1 y hy.1
  · intro y
    constructor
    · rintro ⟨x,⟨hx,hb⟩,rfl⟩
      exact ⟨x,hx,hb,(ae x hb).symm⟩
    · rintro ⟨x,hx,hb,hz⟩
      exact ⟨x,⟨hx,hb⟩,t.cancel ((ae x hb).trans hz)⟩

/-- A smaller bound, stated on the remaining wires with one idle column. -/
def Smaller (X : Family ι) (w : ι) (e : Bool) (L : Nat) :=
  ∀ a : Net ι, Avoids a w → Collapses a (Fixed X w e) → L ≤ a.length

private theorem zeroHits (gs : Net ι) (w : ι) (e : Bool) (h : (path e w gs).2 = 0) :
    Avoids gs w := by
  induction gs with
  | nil => simp [Avoids]
  | cons g gs ih =>
    by_cases hg : Hit w g
    · simp [path, hg] at h
    · rw [path, if_neg hg] at h
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨fun he => hg (.inl he), fun he => hg (.inr he)⟩
      · exact ih h i hi

/-- A mixed wire at the end of the prefix forces another path comparison. -/
theorem costCut (p q : Net ι) (X : Family ι) (e : Bool) (w : ι) (L : Nat)
    (ok : Collapses (p ++ q) X) (lb : Smaller X w e L) :
    L + (path e w p).2 ≤ (p ++ q).length ∧
    (Varies (Image p X) (path e w p).1 → L + (path e w p).2 + 1 ≤ (p ++ q).length) := by
  obtain ⟨a,b,_,al,bl,idle,good,_⟩ := deleteSplit p q X e w ok
  have lo := lb (a ++ b) idle good
  simp only [List.length_append] at lo ⊢
  refine ⟨by omega, ?_⟩
  intro v
  have h : (path e (path e w p).1 q).2 ≠ 0 := fun z =>
    mustTouch _ _ ((suffix p q X).mp ok) _ v (zeroHits _ _ _ z)
  omega

/-- In a tight branch, a projected prefix must occur in a smaller optimum.
This gives a necessary membership test for any table covering such optima. -/
theorem tightProjection (p q : Net ι) (X : Family ι) (e : Bool) (w : ι) (L r : Nat)
    (ok : Collapses (p ++ q) X) (lb : Smaller X w e L)
    (budget : (p ++ q).length ≤ L + r)
    (tight : r ≤ (path e w p).2 ∨
      (r ≤ (path e w p).2 + 1 ∧ Varies (Image p X) (path e w p).1)) :
    (p ++ q).length = L + r ∧
    ∃ (a b : Net ι) (t : Label ι),
      (a ++ b).length = L ∧ a.length + (path e w p).2 = p.length ∧
      Avoids (a ++ b) w ∧ Collapses (a ++ b) (Fixed X w e) ∧ Projection p a X w e t := by
  obtain ⟨a,b,t,al,bl,idle,good,project⟩ := deleteSplit p q X e w ok
  have lo := lb (a ++ b) idle good
  have cost : r ≤ (path e w p).2 + (path e (path e w p).1 q).2 := by
    rcases tight with full | ⟨almost,v⟩
    · omega
    · have h : (path e (path e w p).1 q).2 ≠ 0 := fun z =>
        mustTouch _ _ ((suffix p q X).mp ok) _ v (zeroHits _ _ _ z)
      omega
  simp only [List.length_append] at lo budget ⊢
  exact ⟨by omega, a, b, t, by omega, al, idle, good, project⟩

#print axioms singleton
#print axioms rowCut
#print axioms columnCut
#print axioms reuse
#print axioms shorter
#print axioms usefulInShortest
#print axioms reverseGate
#print axioms bypass
#print axioms deleteSplit
#print axioms costCut
#print axioms tightProjection

end LayerCuts

namespace LayerCuts

/- A numerical corollary independent of the trees. After deletions we
require all weight-k patterns on the active wires. The inactive wires
may carry fixed bits, but the remaining gates cannot touch them. -/
variable {ι : Type} [DecidableEq ι]

def Rich (X : Family ι) (A : List ι) (k : Nat) :=
  ∀ b : List ι, b.Nodup → b.length = k → (∀ i ∈ b, i ∈ A) →
    ∃ x, X x ∧ ∀ i ∈ A, x i = true ↔ i ∈ b

def Inside (gs : Net ι) (A : List ι) := ∀ i, i ∉ A → Avoids gs i

def Bound (ι : Type) [DecidableEq ι] (n k L : Nat) :=
  ∀ (A : List ι) (X : Family ι) (gs : Net ι), A.Nodup → A.length = n →
    Rich X A k → Inside gs A → Collapses gs X → L ≤ gs.length

private theorem pin {X : Family ι} {A : List ι} {k : Nat} (nd : A.Nodup)
    (rich : Rich X A k) (w : ι) (hw : w ∈ A) (e : Bool) (he : e.toNat ≤ k) :
    Rich (Fixed X w e) (A.erase w) (k - e.toNat) := by
  intro b nb len sub
  have hn : w ∉ b := fun hm => nd.not_mem_erase (sub w hm)
  have ha : ∀ i ∈ b, i ∈ A := fun i hi => List.mem_of_mem_erase (sub i hi)
  cases e with
  | false =>
    obtain ⟨x,hx,s⟩ := rich b nb (by simpa using len) ha
    have h : x w = false := by
      cases hv : x w with
      | false => rfl
      | true => exact (hn ((s w hw).mp hv)).elim
    exact ⟨x,⟨hx,h⟩,fun i hi => s i (List.mem_of_mem_erase hi)⟩
  | true =>
    simp at he len
    obtain ⟨x,hx,s⟩ := rich (w :: b) (List.nodup_cons.mpr ⟨hn,nb⟩)
      (by simp; omega) (by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hw
        · exact ha i hi)
    refine ⟨x,⟨hx,(s w hw).mpr List.mem_cons_self⟩,?_⟩
    intro i hi
    have h := nd.mem_erase_iff.mp hi
    simpa [h.1] using s i h.2

omit [DecidableEq ι] in
private theorem nonempty {X : Family ι} {A : List ι} {k : Nat}
    (nd : A.Nodup) (rich : Rich X A k) (hk : k ≤ A.length) : ∃ x, X x := by
  obtain ⟨x,h,_⟩ := rich (A.take k) (nd.sublist (List.take_sublist _ _))
    (List.length_take_of_le hk) (fun _ hm => List.mem_of_mem_take hm)
  exact ⟨x,h⟩

private theorem chooseBit {X : Family ι} {A : List ι} {k : Nat}
    (nd : A.Nodup) (rich : Rich X A k) (w : ι) (hw : w ∈ A)
    (hk : 0 < k ∧ k < A.length) (e : Bool) : ∃ x, X x ∧ x w = e := by
  have he : e.toNat ≤ k := by cases e <;> simp <;> omega
  exact nonempty (nd.erase w) (pin nd rich w hw e he)
    (by rw [List.length_erase_of_mem hw]; omega)

private theorem pairBit {X : Family ι} {A : List ι} {k : Nat}
    (nd : A.Nodup) (rich : Rich X A k) (a b : ι) (ha : a ∈ A) (hb : b ∈ A)
    (hk : 0 < k ∧ k < A.length) (e : Bool)
    (room : if e then 2 ≤ k else k+2 ≤ A.length) :
    ∃ x, X x ∧ x a = e ∧ x b = e := by
  by_cases h : b = a
  · obtain ⟨x,hx,hv⟩ := chooseBit nd rich a ha hk e
    exact ⟨x,hx,hv,h ▸ hv⟩
  · have he : e.toNat ≤ k := by cases e <;> simp <;> omega
    have hsize : 0 < k - e.toNat ∧ k - e.toNat < (A.erase a).length := by
      rw [List.length_erase_of_mem ha]
      cases e <;> simp at room ⊢ <;> omega
    obtain ⟨x,⟨hx,hva⟩,hvb⟩ := chooseBit (nd.erase a) (pin nd rich a ha e he) b
      (nd.mem_erase_iff.mpr ⟨h,hb⟩) hsize e
    exact ⟨x,hx,hva,hvb⟩

private theorem firstMixed {X : Family ι} {A : List ι} {k : Nat}
    (nd : A.Nodup) (rich : Rich X A k) (g : Gate ι) (ha : g.1 ∈ A) (hb : g.2 ∈ A)
    (hk : 0 < k ∧ k < A.length) (e : Bool)
    (room : if e then k+2 ≤ A.length else 2 ≤ k) :
    Varies (Image [g] X) (dest e g) := by
  obtain ⟨x,hx,ax,bx⟩ := pairBit nd rich g.1 g.2 ha hb hk (!e) (by cases e <;> exact room)
  obtain ⟨y,hy,ay⟩ := chooseBit nd rich g.1 ha hk e
  refine ⟨step g x, step g y, ⟨x,hx,rfl⟩, ⟨y,hy,rfl⟩, ?_⟩
  by_cases same : g.2 = g.1 <;> cases e <;> simp_all [step, dest]

/-- Raise a smaller bound by charging the first gate and, when its
extreme output is mixed, a second gate on the same path. -/
theorem raiseBound (n k L cost : Nat) (e : Bool)
    (hk : 0 < k ∧ k < n)
    (can : cost = 1 ∨ (cost = 2 ∧ if e then k+2 ≤ n else 2 ≤ k))
    (prev : Bound ι (n-1) (k-e.toNat) L) : Bound ι n k (L+cost) := by
  intro A X gs nd len rich inside ok
  have size : 0 < k ∧ k < A.length := by omega
  cases gs with
  | nil =>
    have pos : 0 < A.length := by omega
    obtain ⟨a,ha⟩ : ∃ a, a ∈ A := by cases A <;> simp_all
    obtain ⟨x,hx,ax⟩ := chooseBit nd rich a ha size false
    obtain ⟨y,hy,ay⟩ := chooseBit nd rich a ha size true
    have z : x a = y a := congrFun (ok x hx y hy) a
    simp [ax,ay] at z
  | cons g gs =>
    have ha : g.1 ∈ A := by
      apply Classical.byContradiction
      intro hn
      exact (inside _ hn g List.mem_cons_self).1 rfl
    have hb : g.2 ∈ A := by
      apply Classical.byContradiction
      intro hn
      exact (inside _ hn g List.mem_cons_self).2 rfl
    obtain ⟨a,t,al,free,keep,_,eq⟩ := bypass (g :: gs) e g.1 identity
    have idle : Inside a (A.erase g.1) := by
      intro i hi
      by_cases h : i = g.1
      · subst i; exact free
      · exact keep i (inside i (fun hm => hi (nd.mem_erase_iff.mpr ⟨h,hm⟩)))
    have he : e.toNat ≤ k := by cases e <;> simp <;> omega
    have smaller := prev _ _ a (nd.erase g.1) (by rw [List.length_erase_of_mem ha, len])
      (pin nd rich _ ha e he) idle (by
        intro x hx y hy
        apply t.cancel
        rw [eq _ hx.2, eq _ hy.2]
        exact ok x hx.1 y hy.1)
    have firstHit : Hit g.1 g := Or.inl rfl
    simp only [path, if_pos firstHit, List.length_cons] at al
    simp only [List.length_cons]
    rcases can with rfl | ⟨rfl,room⟩
    · omega
    · have v := firstMixed nd rich g ha hb size e (by rwa [len])
      have tail := (suffix [g] gs X).mp ok
      have used : (path e (dest e g) gs).2 ≠ 0 := fun z =>
        mustTouch gs _ tail _ v (zeroHits _ _ _ z)
      omega

private theorem base : Bound ι 2 1 1 := by
  apply raiseBound 2 1 0 1 false (by decide) (by decide)
  intro _ _ _ _ _ _ _ _
  exact Nat.zero_le _

/-- The three-selection step used in the smaller stages of the certificate. -/
theorem threeStep (n L : Nat) (hn : 3 < n) (lb : Bound ι (n-1) 3 L) :
    Bound ι n 3 (L+2) :=
  raiseBound n 3 L 2 false (by omega) (Or.inr ⟨rfl, by simp⟩) lb

private theorem elementary : Bound ι 13 6 22 := by
  have b3 : Bound ι 3 2 2 := raiseBound 3 2 1 1 true (by decide) (by decide) base
  have b4 : Bound ι 4 2 4 := raiseBound 4 2 2 2 false (by decide) (by decide) b3
  have b5 : Bound ι 5 2 6 := raiseBound 5 2 4 2 false (by decide) (by decide) b4
  have b6 : Bound ι 6 2 8 := raiseBound 6 2 6 2 false (by decide) (by decide) b5
  have b7 : Bound ι 7 2 10 := raiseBound 7 2 8 2 false (by decide) (by decide) b6
  have b8 : Bound ι 8 2 12 := raiseBound 8 2 10 2 false (by decide) (by decide) b7
  have b9 : Bound ι 9 2 14 := raiseBound 9 2 12 2 false (by decide) (by decide) b8
  have b10 : Bound ι 10 3 16 := raiseBound 10 3 14 2 true (by decide) (by decide) b9
  have b11 : Bound ι 11 4 18 := raiseBound 11 4 16 2 true (by decide) (by decide) b10
  have b12 : Bound ι 12 5 20 := raiseBound 12 5 18 2 true (by decide) (by decide) b11
  exact raiseBound 13 6 20 2 true (by decide) (by decide) b12

theorem lower22 (gs : Net (Fin 13)) (out : List (Fin 13))
    (nd : out.Nodup) (len : out.length = 6) (ok : Selects gs out) : 22 ≤ gs.length := by
  have col := singleton gs out nd ok
  rw [len] at col
  have allWires : ∀ i : Fin 13, i ∈ List.finRange 13 := by decide +kernel
  apply elementary (List.finRange 13) (Layer 6) gs (by decide +kernel) rfl _ _ col
  · intro b hb lb _
    refine ⟨fun i => decide (i ∈ b), ⟨b,hb,lb,?_⟩,?_⟩ <;> simp
  · exact fun i h => (h (allWires i)).elim

#print axioms raiseBound
#print axioms threeStep
#print axioms lower22

end LayerCuts
