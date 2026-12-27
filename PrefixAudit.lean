import RouteBound26

/-!
Postorder proof rules for binary selection-network certificates.
A row family is a set, so duplicate images count only once. Work in
one fixed ambient wire type. Deleted input columns remain present but
constant. Profiles may include these constants as padding.
-/
namespace TreeSound

open LayerCuts
variable {ι : Type} [DecidableEq ι]

def Best (X : Family ι) (p : Net ι) :=
  Collapses p X ∧ ∀ q, Collapses q X → p.length ≤ q.length

theorem shortest (X : Family ι) (n : Nat) (q : Net ι) (len : q.length ≤ n)
    (h : Collapses q X) : ∃ p : Net ι, p.length ≤ n ∧ Best X p := by
  induction n generalizing q with
  | zero => exact ⟨q,len,h,fun _ _ => by omega⟩
  | succ n ih =>
    by_cases cond : ∃ p : Net ι, p.length ≤ n ∧ Collapses p X
    · obtain ⟨p,hp,hc⟩ := cond
      obtain ⟨r,hr,s⟩ := ih p hp hc
      exact ⟨r,by omega,s⟩
    · refine ⟨q,len,h,?_⟩
      intro p hp
      have larger : ¬ p.length ≤ n := fun le => cond ⟨p,le,hp⟩
      omega

/-- A shortest collapsing network never touches a currently constant column. -/
theorem idle (X : Family ι) (p q : Net ι) (best : Best X (p ++ q))
    (i : ι) (fixed : ¬ Varies (Image p X) i) : Avoids q i := by
  induction q generalizing p with
  | nil => simp [Avoids]
  | cons g q ih =>
    rw [show p ++ g :: q = (p ++ [g]) ++ q by simp] at best
    have both := usefulInShortest p q g X best.1 best.2
    obtain ⟨x,hx,x1,x2⟩ := both true
    obtain ⟨y,hy,y1,y2⟩ := both false
    have a : i ≠ g.1 := fun he => fixed ⟨x,y,hx,hy,by rw [he,x1,y1]; decide⟩
    have b : i ≠ g.2 := fun he => fixed ⟨x,y,hx,hy,by rw [he,x2,y2]; decide⟩
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact ⟨a,b⟩
    apply ih _ best _ h hh
    rintro ⟨_,_,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,ne⟩
    apply fixed
    exact ⟨_,_,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,by simpa [runAppend,run,step,a,b] using ne⟩

def Iso (f : Label ι) (X Y : Family ι) := ∀ x, X x ↔ Y (x ∘ f.idx)

omit [DecidableEq ι] in
private theorem cancel (f : Label ι) {x y : Row ι} (h : x ∘ f.idx = y ∘ f.idx) : x = y := by
  funext i
  obtain ⟨j,rfl⟩ := f.onto i
  exact congrFun h j

omit [DecidableEq ι] in
private theorem inverse (f : Label ι) :
    ∃ g : Label ι, (∀ i, f.idx (g.idx i) = i) ∧ ∀ i, g.idx (f.idx i) = i := by
  let b := fun i => Classical.choose (f.onto i)
  have fb (i : ι) : f.idx (b i) = i := Classical.choose_spec (f.onto i)
  have bf (i : ι) : b (f.idx i) = i := f.inj (fb _)
  exact ⟨⟨b, fun {i j} h => by simpa only [fb] using congrArg f.idx h,
    fun i => ⟨f.idx i,bf i⟩⟩,fb,bf⟩

omit [DecidableEq ι] in
theorem Iso.symm {X Y : Family ι} {f : Label ι} (h : Iso f X Y) : ∃ g, Iso g Y X := by
  obtain ⟨g,_,gf⟩ := inverse f
  refine ⟨g,fun y => ?_⟩
  rw [h]
  have he : (y ∘ g.idx) ∘ f.idx = y := by funext i; simp [gf]
  rw [he]

omit [DecidableEq ι] in
theorem Iso.trans {X Y Z : Family ι} {f g : Label ι} (h : Iso f X Y) (k : Iso g Y Z) :
    ∃ t, Iso t X Z := by
  have surj : ∀ i, ∃ j, (f.idx ∘ g.idx) j = i := by
    intro i
    obtain ⟨a,rfl⟩ := f.onto i
    obtain ⟨b,rfl⟩ := g.onto a
    exact ⟨b,rfl⟩
  exact ⟨⟨f.idx ∘ g.idx, fun e => g.inj (f.inj e),surj⟩,fun x => (h x).trans (k _)⟩

theorem Iso.follow {X Y : Family ι} {f : Label ι} (h : Iso f X Y) (q : Net ι) :
    Iso f (Image (q.map f.rename) X) (Image q Y) := by
  intro z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,(h x).mp hx,(renameRun f q x).symm⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨g,_,gf⟩ := inverse f
    have eq : (y ∘ g.idx) ∘ f.idx = y := by funext i; simp [gf]
    refine ⟨y ∘ g.idx, (h _).mpr (by rwa [eq]), cancel f ?_⟩
    rw [renameRun,eq,he]

private theorem imageJoin (X : Family ι) (p q : Net ι) :
    Image (p ++ q) X = Image q (Image p X) := by
  funext z
  apply propext
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(runAppend _ _ _).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,runAppend _ _ _⟩

/-- A profile table takes a depth, a number of distinct rows and a function
of column counts. Saved closes this test under one common relabelling. -/
abbrev Table (ι : Type) := Nat → Nat → (ι → Nat) → Prop
def Represents (xs : List (Row ι)) (X : Family ι) := xs.Nodup ∧ ∀ x, x ∈ xs ↔ X x

def Saved (T : Table ι) (d : Nat) (X : Family ι) :=
  ∃ f : Label ι, ∃ Y : Family ι, Iso f X Y ∧
    ∃ xs, Represents xs Y ∧ T d xs.length (fun i => xs.countP (fun x => x i))

omit [DecidableEq ι] in
theorem saveMove {T : Table ι} {d : Nat} {X Y : Family ι} {f : Label ι}
    (h : Iso f X Y) (s : Saved T d Y) : Saved T d X := by
  obtain ⟨_,Z,iso,t⟩ := s
  obtain ⟨g,hg⟩ := h.trans iso
  exact ⟨g,Z,hg,t⟩

/-- For each shorter stage the previous proof must supply its lower bound.
Only positive stages need a profile set. -/
structure Entry (ι : Type) where
  source : Family ι
  lower : Nat
  table : Option (Table ι)

def Sound (a : Entry ι) :=
  (∀ g : Net ι, Collapses g a.source → a.lower ≤ g.length) ∧
  ∀ T, a.table = some T → ∀ p q : Net ι,
    Collapses (p ++ q) a.source → (p ++ q).length = a.lower →
    Saved T p.length (Image p a.source)

/-- Meaning of a postorder label. Every prefix along a shortest successful
continuation is covered, including those reached only via references. -/
def Verified (X : Family ι) (B : Nat) (T : Table ι) (p : Net ι) (live : Bool) :=
  ∀ q : Net ι, Best X (p ++ q) → (p ++ q).length ≤ B →
    live = true ∧ (p ++ q).length = B ∧
    ∀ j ≤ q.length, Saved T (p.length + j) (Image (p ++ q.take j) X)

variable {X : Family ι} {B : Nat} {T : Table ι} {p a : Net ι} {live : Bool}

theorem move {f : Label ι} (iso : Iso f (Image a X) (Image p X)) (len : a.length = p.length)
    (prev : Verified X B T a live) : Verified X B T p live := by
  intro q best cap
  have hl : (a ++ q.map f.rename).length = (p ++ q).length := by simp [len]
  have works := reuse f _ _ (fun y hy => (iso y).mp hy) q ((suffix _ _ _).mp best.1)
  obtain ⟨hb,eq,all⟩ := prev (q.map f.rename)
    ⟨(suffix _ _ _).mpr works,by rw [hl]; exact best.2⟩ (by rwa [hl])
  refine ⟨hb,hl.symm.trans eq,?_⟩
  intro j hj
  have v := all j (by simpa)
  rw [← List.map_take, len, imageJoin] at v
  rw [imageJoin]
  obtain ⟨_,back⟩ := (iso.follow (q.take j)).symm
  exact saveMove back v

theorem branch (p : Net ι) (mix : ∃ i, Varies (Image p X) i)
    (store : live = true → Saved T p.length (Image p X))
    (children : ∀ g, Useful (Image p X) g → ∃ k, (k = true → live = true) ∧
      Verified X B T (p ++ [g]) k) : Verified X B T p live := by
  intro q best cap
  cases q with
  | nil =>
    obtain ⟨i,h⟩ := mix
    exact (mustTouch [] _ ((suffix _ _ _).mp best.1) _ h (by simp [Avoids])).elim
  | cons g q =>
    rw [show p ++ g :: q = (p ++ [g]) ++ q by simp] at best cap ⊢
    obtain ⟨k,up,child⟩ := children g (usefulInShortest p q g X best.1 best.2)
    obtain ⟨yes,eq,covers⟩ := child q best cap
    refine ⟨up yes,eq,?_⟩
    intro j hj
    cases j with
    | zero => simpa using store (up yes)
    | succ j =>
      have c := covers j (by simpa using hj)
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using c

theorem parentRoot (v : Verified X B T [] live) :
    Sound ⟨X,if live then B else B+1,if live then some T else none⟩ := by
  constructor
  · intro g h
    change (if live then B else B+1) ≤ g.length
    by_cases cap : g.length ≤ B
    · obtain ⟨q,hq,best⟩ := shortest X B g cap h
      obtain ⟨yes,eq,_⟩ := v q best hq
      have minimal := best.2 g h
      simp only [List.nil_append] at eq
      rw [yes, if_pos rfl]
      omega
    · split <;> omega
  · intro U table p q ok len
    change (if live then some T else none) = some U at table
    change (p ++ q).length = (if live then B else B+1) at len
    cases live with
    | false => contradiction
    | true =>
      simp at table
      change (p ++ q).length = B at len
      subst U
      have best : Best X (p ++ q) := by
        refine ⟨ok,?_⟩
        intro g hg
        by_cases le : g.length ≤ B
        · obtain ⟨s,hs,hbest⟩ := shortest X B g le hg
          have eq := (v s hbest hs).2.1
          have mi := hbest.2 g hg
          simp only [List.nil_append] at eq
          omega
        · omega
      have sv := (v (p ++ q) best (by rw [List.nil_append]; omega)).2.2 p.length (by simp)
      simpa using sv

/-- Transport a completed stage to a different common wire labelling. -/
theorem relabel {Y : Family ι} {f : Label ι} {L : Nat} {U : Option (Table ι)}
    (iso : Iso f Y X) (h : Sound ⟨Y,L,U⟩) : Sound ⟨X,L,U⟩ := by
  constructor
  · intro g ok
    have w := reuse f X Y (fun y hy => (iso y).mp hy) g ok
    simpa using h.1 _ w
  · intro V hv a b ok len
    have w := reuse f X Y (fun y hy => (iso y).mp hy) (a ++ b) ok
    rw [List.map_append] at w
    have s := h.2 V hv _ _ w (by simpa using len)
    rw [List.length_map] at s
    obtain ⟨_,back⟩ := (iso.follow a).symm
    exact saveMove back s

#print axioms idle
#print axioms move
#print axioms branch
#print axioms parentRoot
#print axioms relabel

end TreeSound


/-!
Local obligations for the lower-bound proof. No constructor accepts
a claimed lower bound, optimality, or absence of a successful suffix.
-/

namespace TreeSound
open LayerCuts

variable {ι : Type} [DecidableEq ι]

/-- All children are justified before their parent. Sharing is permitted
via a proved occurrence. The inductive type rules out circular references. -/
inductive Checked (C : List (Entry ι)) (X : Family ι) (B : Nat) (T : Table ι) :
    Net ι → Bool → Prop where
  | expand (p : Net ι) (live : Bool) (child : Gate ι → Bool)
      (mixed : ∃ i, Varies (Image p X) i)
      (save : live = true → Saved T p.length (Image p X))
      (up : ∀ g, Useful (Image p X) g → child g = true → live = true)
      (all : ∀ g, Useful (Image p X) g → Checked C X B T (p ++ [g]) (child g)) :
      Checked C X B T p live
  | terminal (p : Net ι) (endAt : p.length = B)
      (save : Saved T p.length (Image p X)) : Checked C X B T p true
  | budget (p : Net ι) (out : B < p.length) : Checked C X B T p false
  | wide (p : Net ι) (rows : List (Row ι)) (nd : rows.Nodup)
      (inSet : ∀ x ∈ rows, Image p X x) (wide : 2^(B-p.length) < rows.length) :
      Checked C X B T p false
  | many (p : Net ι) (cols : List ι) (nd : cols.Nodup)
      (vary : ∀ i ∈ cols, Varies (Image p X) i) (many : 2*(B-p.length) < cols.length) :
      Checked C X B T p false
  | reduced (p a : Net ι) (f : Label ι) (short : a.length < p.length)
      (sub : ∀ y, Image a X y → Image p X (y ∘ f.idx)) : Checked C X B T p false
  | reference (p a : Net ι) (live : Bool) (f : Label ι)
      (eq : Iso f (Image a X) (Image p X)) (len : a.length = p.length)
      (previous : Checked C X B T a live) : Checked C X B T p live
  | expensive (p : Net ι) (i : ι) (e : Bool) (L : Nat) (U : Option (Table ι))
      (earlier : ⟨Fixed X i e,L,U⟩ ∈ C)
      (price : B < L + (path e i p).2 ∨
        (B < L + (path e i p).2 + 1 ∧ Varies (Image p X) (path e i p).1)) :
      Checked C X B T p false
  | absent (p : Net ι) (i : ι) (e : Bool) (L r : Nat) (U : Table ι)
      (earlier : ⟨Fixed X i e,L,some U⟩ ∈ C) (budget : B = L+r)
      (tight : r ≤ (path e i p).2 ∨
        (r ≤ (path e i p).2 + 1 ∧ Varies (Image p X) (path e i p).1))
      (miss : ¬ Saved U (p.length - (path e i p).2) (Image p (Fixed X i e))) :
      Checked C X B T p false
  | frozen (p : Net ι) (i : ι) (e : Bool) (L : Nat) (U : Option (Table ι))
      (earlier : ⟨Fixed X i e,L,U⟩ ∈ C) (tight : B = L + (path e i p).2)
      (j : ι) (varies : Varies (Image p X) j) (fixed : ¬ Varies (Image p (Fixed X i e)) j) :
      Checked C X B T p false

/-- A proved direction discharges the reverse direction with the same
live flag. The reference rule will also transfer all later profiles. -/
theorem reversePair {C : List (Entry ι)} {X : Family ι} {B : Nat} {T : Table ι}
    (p : Net ι) (a b : ι) (live : Bool) (h : Checked C X B T (p ++ [(a,b)]) live) :
    Checked C X B T (p ++ [(b,a)]) live := by
  let f := (identity : Label ι).flip a b
  have rev (x : Row ι) : step (b,a) x = step (a,b) x ∘ f.idx := by
    funext i
    change step (b,a) x i = step (a,b) x (if i = a then b else if i = b then a else i)
    by_cases e : a = b
    · subst a; by_cases u : i = b <;> simp [step,u]
    · by_cases u : i = a <;> by_cases v : i = b <;>
        simp_all [step,Bool.and_comm,Bool.or_comm,Ne.symm e]
  apply Checked.reference _ _ live f _ (by simp) h
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,by rw [runAppend,runAppend]; exact rev _⟩
  · rintro ⟨x,hx,he⟩
    refine ⟨x,hx,cancel f ?_⟩
    rw [runAppend] at he
    rw [runAppend]
    exact (rev _).symm.trans he

private theorem frozenCut (X : Family ι) (p q : Net ι) (i : ι) (e : Bool) (L : Nat)
    (lb : ∀ g, Collapses g (Fixed X i e) → L ≤ g.length)
    (cap : (p ++ q).length ≤ L + (path e i p).2) (ok : Collapses (p ++ q) X)
    (j : ι) (varies : Varies (Image p X) j) (fixed : ¬ Varies (Image p (Fixed X i e)) j) :
    False := by
  obtain ⟨a,f,len,_,_,_,eq⟩ := bypass p e i identity
  change ∀ x : Row ι, x i = e → run a x ∘ f.idx = run p x at eq
  have best : Best (Fixed X i e) (a ++ q.map f.rename) := by
    constructor
    · intro x hx y hy
      have same := ok x hx.1 y hy.1
      rw [runAppend,runAppend] at same
      funext w
      obtain ⟨k,rfl⟩ := f.onto w
      have h : run (a ++ q.map f.rename) x ∘ f.idx = run (a ++ q.map f.rename) y ∘ f.idx := by
        rw [runAppend,runAppend,renameRun,renameRun,eq x hx.2,eq y hy.2,same]
      exact congrFun h k
    · intro g hg
      have h := lb g hg
      simp only [List.length_append,List.length_map] at cap ⊢
      omega
  have fix : ¬ Varies (Image a (Fixed X i e)) (f.idx j) := by
    rintro ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,ne⟩
    refine fixed ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,?_⟩
    rw [← eq x hx.2, ← eq y hy.2]
    exact ne
  have h := idle _ _ _ best (f.idx j) fix
  apply mustTouch q _ ((suffix _ _ _).mp ok) _ varies
  intro g hg
  have pair := h (f.rename g) (List.mem_map.mpr ⟨g,hg,rfl⟩)
  exact ⟨fun e => pair.1 (congrArg _ e), fun e => pair.2 (congrArg _ e)⟩

private theorem projected (X : Family ι) (p a : Net ι) (i : ι) (e : Bool)
    (t : Label ι) (pr : Projection p a X i e t) :
    Iso t (Image a (Fixed X i e)) (Image p (Fixed X i e)) := by
  intro y
  rw [pr.2]
  constructor
  · rintro ⟨x,hx,hb,eq⟩
    exact ⟨x,⟨hx,hb⟩,eq⟩
  · rintro ⟨x,⟨hx,hb⟩,eq⟩
    exact ⟨x,hx,hb,eq⟩

theorem checkedSound {C : List (Entry ι)} {X : Family ι} {B : Nat} {T : Table ι}
    {p : Net ι} {live : Bool} (cache : ∀ a ∈ C, Sound a)
    (h : Checked C X B T p live) : Verified X B T p live := by
  induction h with
  | expand p live child mixed save up all ih =>
    exact branch p mixed save (fun g hg => ⟨child g,up g hg,ih g hg⟩)
  | terminal p endAt save =>
    intro q _ cap
    have zero : q.length = 0 := by rw [List.length_append] at cap; omega
    have eq := List.eq_nil_of_length_eq_zero zero
    subst q
    exact ⟨rfl,by simpa using endAt,fun j hj => by
      obtain rfl : j = 0 := by simpa using hj
      simpa using save⟩
  | budget p out =>
    intro q _ cap
    simp only [List.length_append] at cap
    omega
  | wide p rows nd inSet wide =>
    intro q ok cap
    have bound := rowCut q _ ((suffix _ _ _).mp ok.1) rows nd inSet
    rw [List.length_append] at cap
    exact (Nat.not_le.mpr wide (Nat.le_trans bound (Nat.pow_le_pow_right (by decide) (by omega)))).elim
  | many p cols nd vary many =>
    intro q ok cap
    have bound := columnCut q _ ((suffix _ _ _).mp ok.1) cols nd vary
    rw [List.length_append] at cap
    omega
  | reduced p a f short sub =>
    intro q best _
    obtain ⟨g,hg,lt⟩ := shorter p q a _ f sub best.1 short
    exact (Nat.not_le.mpr lt (best.2 g hg)).elim
  | reference _ _ _ _ eq len _ ih => exact move eq len ih
  | expensive p i e L U earlier price =>
    intro q best cap
    have lb : Smaller X i e L := fun g _ hg => (cache _ earlier).1 g hg
    obtain ⟨a,b⟩ := costCut _ _ _ _ _ _ best.1 lb
    rcases price with direct | ⟨late,v⟩
    · omega
    · have := b v
      omega
  | absent p i e L r U earlier budget tight miss =>
    intro q best cap
    have good := cache _ earlier
    have lb : Smaller X i e L := fun g _ hg => good.1 g hg
    obtain ⟨_,a,b,t,len,al,_,works,pr⟩ :=
      tightProjection p q X e i L r best.1 lb (by rwa [← budget]) tight
    have saved := good.2 U rfl a b works len
    obtain ⟨g,back⟩ := (projected _ _ _ _ _ _ pr).symm
    rw [show p.length - (path e i p).2 = a.length by omega] at miss
    exact (miss (saveMove back saved)).elim
  | frozen p i e L U earlier tight j varies fixed =>
    intro q best cap
    exact (frozenCut X p q i e L (cache _ earlier).1 (by rwa [← tight]) best.1 j varies fixed).elim

/- A common polarity on varying columns implements ordinary duality.
Constant padding columns may be toggled independently. The transformed
profile table permits every common relabelling of the toggle mask. -/

def flipRow (m : ι → Bool) (x : Row ι) : Row ι :=
  fun i => if m i then !(x i) else x i

def flipped (m : ι → Bool) (X : Family ι) : Family ι := fun x => X (flipRow m x)

def reverseIf (d : Bool) (g : Gate ι) : Gate ι := if d then (g.2,g.1) else g

def flipTable (m : ι → Bool) (T : Table ι) : Table ι := fun j n c =>
  ∃ f : Label ι, T j n (fun i => if m (f.idx i) then n - c i else c i)

omit [DecidableEq ι] in
private theorem twice (m : ι → Bool) (x : Row ι) : flipRow m (flipRow m x) = x := by
  funext i
  unfold flipRow
  split <;> simp

omit [DecidableEq ι] in
private theorem invertCount (xs : List (Row ι)) (m : ι → Bool) (i : ι) :
    (xs.map (flipRow m)).countP (fun x => x i) =
      if m i then xs.length - xs.countP (fun x => x i) else xs.countP (fun x => x i) := by
  have both : xs.countP (fun x => !(x i)) + xs.countP (fun x => x i) = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases hx : x i <;> simp [hx] <;> omega
  cases hm : m i <;> simp [Function.comp_def,flipRow,hm] <;> omega

omit [DecidableEq ι] in
theorem saveFlip {j : Nat} (m : ι → Bool) (s : Saved T j X) :
    Saved (flipTable m T) j (flipped m X) := by
  obtain ⟨f,Y,h,xs,⟨nd,rep⟩,ht⟩ := s
  let u : ι → Bool := fun i => m (f.idx i)
  refine ⟨f,flipped u Y,fun x => h (flipRow m x), xs.map (flipRow u), ⟨?_,?_⟩,f,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro a b ne eq
    exact ne (by simpa only [twice] using congrArg (flipRow u) eq)
  · intro x
    constructor
    · rintro hmem
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hmem
      exact (show Y (flipRow u (flipRow u y)) by rw [twice]; exact (rep _).mp hy)
    · intro hx
      exact List.mem_map.mpr ⟨_,(rep _).mpr hx,twice u x⟩
  · rw [List.length_map]
    have eq : (fun i => if m (f.idx i) then
        xs.length - (xs.map (flipRow u)).countP (fun x => x i)
        else (xs.map (flipRow u)).countP (fun x => x i)) =
        (fun i => xs.countP (fun x => x i)) := by
      funext i
      rw [invertCount]
      have le := List.countP_le_length (p := fun x : Row ι => x i) (l := xs)
      unfold u
      split <;> omega
    rwa [eq]

private theorem flipRun (m : ι → Bool) (d : Bool) (gs : Net ι)
    (onGates : ∀ g ∈ gs, m g.1 = d ∧ m g.2 = d) (x : Row ι) :
    run (gs.map (reverseIf d)) (flipRow m x) = flipRow m (run gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨a,b⟩ := onGates g List.mem_cons_self
    have first : step (reverseIf d g) (flipRow m x) = flipRow m (step g x) := by
      funext i
      by_cases u : i = g.1 <;> by_cases v : i = g.2 <;> cases d <;>
        simp [step,reverseIf,flipRow,a,b,u,v,Bool.and_comm,Bool.or_comm] <;> simp_all
    rw [List.map_cons,run,first,ih (fun h hh => onGates h (List.mem_cons_of_mem _ hh)),run]

private theorem variableGates (X : Family ι) (p : Net ι) (h : Best X p)
    (i : ι) (g : Gate ι) (hg : g ∈ p) (hi : Hit i g) : Varies X i := by
  apply Classical.byContradiction
  intro hn
  have fixed : ¬ Varies (Image [] X) i := by
    rintro ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,ne⟩
    exact hn ⟨x,y,hx,hy,ne⟩
  have a := idle X [] p h i fixed g hg
  exact hi.elim a.1 a.2

theorem polarity {L : Nat} {U : Option (Table ι)} (s : Sound ⟨X,L,U⟩)
    (m : ι → Bool) (d : Bool) (same : ∀ i, Varies X i → m i = d) :
    Sound ⟨flipped m X,L,U.map (flipTable m)⟩ := by
  have use (p : Net ι) (best : Best (flipped m X) p) :
      ∀ g ∈ p, m g.1 = d ∧ m g.2 = d := by
    intro g hg
    have u (i : ι) (hi : Hit i g) : m i = d := by
      obtain ⟨x,y,hx,hy,ne⟩ := variableGates _ _ best i g hg hi
      refine same i ⟨flipRow m x,flipRow m y,hx,hy,?_⟩
      unfold flipRow
      split <;> simp [ne]
    exact ⟨u _ (.inl rfl),u _ (.inr rfl)⟩
  have works (p : Net ι) (h : Best (flipped m X) p) : Collapses (p.map (reverseIf d)) X := by
    intro x hx y hy
    have xx : flipped m X (flipRow m x) := by unfold flipped; rwa [twice]
    have yy : flipped m X (flipRow m y) := by unfold flipped; rwa [twice]
    have e := congrArg (flipRow m) (h.1 _ xx _ yy)
    rwa [← flipRun _ d _ (use _ h), ← flipRun _ d _ (use _ h), twice, twice] at e
  have lower : ∀ p : Net ι, Collapses p (flipped m X) → L ≤ p.length := by
    intro g good
    obtain ⟨p,len,best⟩ := shortest _ g.length g (Nat.le_refl _) good
    have le : L ≤ p.length := by simpa using s.1 _ (works p best)
    exact Nat.le_trans le len
  refine ⟨lower,?_⟩
  intro V hv a b ok len
  change U.map (flipTable m) = some V at hv
  obtain ⟨T,hT,rfl⟩ := Option.map_eq_some_iff.mp hv
  have best : Best (flipped m X) (a ++ b) := ⟨ok,fun p hp => by rw [len]; exact lower p hp⟩
  have w := works _ best
  rw [List.map_append] at w
  have stored := s.2 T hT _ _ w (by simpa using len)
  rw [List.length_map] at stored
  have onA : ∀ g ∈ a, m g.1 = d ∧ m g.2 = d := fun g hg =>
    use _ best g (List.mem_append_left _ hg)
  have eq : flipped m (Image (a.map (reverseIf d)) X) = Image a (flipped m X) := by
    funext z
    apply propext
    constructor
    · rintro ⟨x,hx,he⟩
      have hx' : flipped m X (flipRow m x) := by unfold flipped; rwa [twice]
      have v := flipRun m d a onA (flipRow m x)
      rw [twice,he] at v
      exact ⟨_,hx',by simpa only [twice] using congrArg (flipRow m) v.symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨flipRow m x,hx,flipRun m d a onA x⟩
  rw [← eq]
  exact saveFlip m stored


/- Seven-wire base cases, and their repeated two-gate increments.
Here `d` denotes a count of extra wires beyond seven. -/
private theorem seedBound (d : Nat) (dual : Bool) :
    Bound ι (7+d) (if dual then 4+d else 3) (11+2*d) := by
  induction d with
  | zero => simpa using (LiftSeven.base (ι:=ι) dual)
  | succ d ih =>
    rw [show 11+2*(d+1) = 11+2*d+2 by omega]
    cases dual with
    | false =>
      exact threeStep (7+(d+1)) (11+2*d) (by omega) ih
    | true =>
      apply raiseBound (7+(d+1)) (4+(d+1)) (11+2*d) 2 true
        (by omega) (Or.inr ⟨rfl,by simp; omega⟩)
      exact ih

/-- Lower bounds for padded copies from the fully verified base case. -/
theorem seed (X : Family ι) (A : List ι) (d : Nat) (dual : Bool)
    (nd : A.Nodup) (len : A.length = 7+d)
    (rich : Rich X A (if dual then 4+d else 3))
    (pad : ∀ i, i ∉ A → ¬ Varies X i) : Sound ⟨X,11+2*d,none⟩ := by
  constructor
  · intro g ok
    obtain ⟨p,pl,best⟩ := shortest X g.length g (Nat.le_refl _) ok
    have ins : Inside p A := by
      intro i hi
      apply idle X [] p best i
      rintro ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,ne⟩
      exact pad i hi ⟨x,y,hx,hy,ne⟩
    exact Nat.le_trans (seedBound d dual A X p nd len rich ins best.1) pl
  · intro _ h; contradiction

/-- Stages may refer only to entries proved earlier. A live stage supplies
a covering table at its budget. A dead stage raises the bound by one. -/
inductive Ledger : List (Entry ι) → Prop where
  | start : Ledger []
  | base {C} (prior : Ledger C) (X : Family ι) (A : List ι) (d : Nat) (dual : Bool)
      (nd : A.Nodup) (len : A.length = 7+d)
      (rich : Rich X A (if dual then 4+d else 3))
      (pad : ∀ i, i ∉ A → ¬ Varies X i) :
      Ledger (⟨X,11+2*d,none⟩ :: C)
  | stage {C X B T live} (prior : Ledger C) (root : Checked C X B T [] live) :
      Ledger (⟨X,if live then B else B+1,if live then some T else none⟩ :: C)
  | rename {C X Y L U} (prior : Ledger C) (mem : ⟨Y,L,U⟩ ∈ C)
      (f : Label ι) (eq : Iso f Y X) : Ledger (⟨X,L,U⟩ :: C)
  | transform {C X L U} (prior : Ledger C) (mem : ⟨X,L,U⟩ ∈ C)
      (m : ι → Bool) (d : Bool) (same : ∀ i, Varies X i → m i = d) :
      Ledger (⟨flipped m X,L,U.map (flipTable m)⟩ :: C)

theorem ledgerSound {C : List (Entry ι)} (log : Ledger C) : ∀ a ∈ C, Sound a := by
  induction log with
  | start => simp
  | base _ X A d dual nd len rich pad ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact seed X A d dual nd len rich pad
    · exact ih _ h
  | stage _ root ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact parentRoot (checkedSound ih root)
    · exact ih _ h
  | rename _ mem _ eq ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact relabel eq (ih _ mem)
    · exact ih _ h
  | transform _ mem m d same ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact polarity (ih _ mem) m d same
    · exact ih _ h

/-- Conditional result. The two proof objects here are obligations, not
data read from the tree files or assertions of a numerical bound. -/
theorem lower30_of_checks (C : List (Entry (Fin 13))) (T : Table (Fin 13))
    (earlier : Ledger C) (finalCheck : Checked C (Layer 6) 29 T [] false)
    (gs : Net (Fin 13)) (out : List (Fin 13))
    (nd : out.Nodup) (len : out.length = 6) (ok : Selects gs out) : 30 ≤ gs.length := by
  have ht := parentRoot (checkedSound (ledgerSound earlier) finalCheck)
  have h := singleton gs out nd ok
  rw [len] at h
  exact ht.1 gs h

#print axioms reversePair
#print axioms checkedSound
#print axioms polarity
#print axioms seed
#print axioms ledgerSound
#print axioms lower30_of_checks

/- The beginning of the actual (13,6) stage. Every possible first
two gates reduce to the three depth-two prefixes in u13_6.tree. -/
abbrev W13 := Fin 13
abbrev Top := Layer (ι := W13) 6

private theorem permLayer (f : Label W13) (x : Row W13) (h : Top x) :
    Top (x ∘ f.idx) := by
  obtain ⟨g,fg,gf⟩ := inverse f
  obtain ⟨xs,nd,len,mem⟩ := h
  refine ⟨xs.map g.idx, ?_, by simp [len], ?_⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun n e => n (g.inj e)) nd
  · intro i
    simp only [Function.comp_apply,mem,List.mem_map]
    constructor
    · exact fun hi => ⟨_,hi,gf i⟩
    · rintro ⟨j,hj,rfl⟩
      rwa [fg]

private theorem initialIso (f : Label W13) : Iso f Top Top := by
  intro x
  refine ⟨permLayer f x,?_⟩
  intro h
  obtain ⟨g,fg,_⟩ := inverse f
  have eq : (x ∘ f.idx) ∘ g.idx = x := by funext i; simp [fg]
  simpa only [eq] using permLayer g _ h

variable {D : List (Entry W13)} {U : Table W13}
abbrev Reject (D : List (Entry W13)) (U : Table W13) (p : Net W13) :=
  Checked D Top 29 U p false

private theorem permReject {p : Net W13} (h : Reject D U p) (f : Label W13) :
    Reject D U (p.map f.rename) := by
  obtain ⟨g,rev⟩ := ((initialIso f).follow p).symm
  exact Checked.reference _ _ _ g rev (by simp) h

/-- Extend a partial wire assignment by a swap, preserving earlier choices. -/
private theorem place (f : Label W13) (i a : W13) :
    ∃ g : Label W13, g.idx i = a ∧ ∀ j, j ≠ i → f.idx j ≠ a → g.idx j = f.idx j := by
  obtain ⟨k,rfl⟩ := f.onto a
  refine ⟨f.flip i k,?_,?_⟩
  · change f.idx (if i = i then k else if i = k then i else i) = f.idx k
    simp
  · intro j ne nj
    change f.idx (if j = i then k else if j = k then i else j) = f.idx j
    simp [ne,show j ≠ k from fun e => nj (congrArg _ e)]

private theorem firstTwo (a b : W13) (ne : a ≠ b) :
    ∃ f : Label W13, f.idx 0 = a ∧ f.idx 1 = b := by
  obtain ⟨p,hp,_⟩ := place identity 0 a
  obtain ⟨f,hf,keep⟩ := place p 1 b
  exact ⟨f,(keep 0 (by decide) (by rwa [hp])).trans hp,hf⟩

private theorem diff {a b : W13} (h : a.val ≠ b.val) : a ≠ b :=
  fun e => h (congrArg Fin.val e)

private theorem twoMore (a b : W13) (lo : 2 ≤ a.val) (lt : a.val < b.val) :
    ∃ f : Label W13, f.idx 0 = 0 ∧ f.idx 1 = 1 ∧ f.idx 2 = a ∧ f.idx 3 = b := by
  obtain ⟨p,hp,keep⟩ := place identity 2 a
  have p0 : p.idx 0 = 0 := keep 0 (by decide) (by apply diff; change 0 ≠ a.val; omega)
  have p1 : p.idx 1 = 1 := keep 1 (by decide) (by apply diff; change 1 ≠ a.val; omega)
  obtain ⟨f,hf,kf⟩ := place p 3 b
  refine ⟨f, (kf _ (by decide) ?_).trans p0, (kf _ (by decide) ?_).trans p1,
    (kf _ (by decide) ?_).trans hp,hf⟩
  · rw [p0]; apply diff; change 0 ≠ b.val; omega
  · rw [p1]; apply diff; change 1 ≠ b.val; omega
  · rw [hp]; exact diff (by omega)

private theorem startMixed (p : Net W13) (untouched : ∀ x, run p x 12 = x 12) :
    ∃ i, Varies (Image p Top) i := by
  have rich : Rich Top (List.finRange 13) 6 := by
    intro b hb lb _
    exact ⟨fun i => decide (i ∈ b),⟨b,hb,lb,by simp⟩,by simp⟩
  have bit (b : Bool) : ∃ x, Top x ∧ x 12 = b := by
    obtain ⟨x,hx,h⟩ := PathBounds.uniform (by decide +kernel) rich b [12] (by decide)
      (by cases b <;> decide)
    exact ⟨x,hx,h 12 List.mem_cons_self (by decide +kernel)⟩
  obtain ⟨x,hx,x0⟩ := bit false
  obtain ⟨y,hy,y1⟩ := bit true
  exact ⟨12,_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,by rw [untouched,untouched,x0,y1]; decide⟩

private theorem expandUp (p : Net W13) (untouched : ∀ x, run p x 12 = x 12)
    (steps : ∀ a b : W13, a.val < b.val → Useful (Image p Top) (a,b) →
      Reject D U (p ++ [(a,b)])) : Reject D U p := by
  apply Checked.expand p false (fun _ => false) (startMixed p untouched)
    (fun h => by contradiction) (fun _ _ h => h)
  rintro ⟨a,b⟩ useful
  by_cases h : a.val < b.val
  · exact steps _ _ h useful
  have ne : a.val ≠ b.val := by
    obtain ⟨x,_,u,v⟩ := useful true
    change x a = true at u
    change x b = false at v
    intro e
    rw [Fin.ext e,v] at u
    contradiction
  have inv : Useful (Image p Top) (b,a) := by
    intro e
    obtain ⟨x,hx,u,v⟩ := useful (!e)
    exact ⟨x,hx,by simpa using v,u⟩
  exact reversePair _ _ _ _ (steps b a (by omega) inv)

theorem threePrefixes
    (low : Reject D U [(0,1),(0,2)]) (high : Reject D U [(0,1),(1,2)])
    (apart : Reject D U [(0,1),(2,3)]) : Reject D U [] := by
  have one : Reject D U [(0,1)] := by
    apply expandUp _ (fun _ => rfl)
    intro a b lt useful
    by_cases hb : b.val < 2
    · have ha : a = 0 := Fin.ext (by change a.val = 0; omega)
      have h1 : b = 1 := Fin.ext (by change b.val = 1; omega)
      subst a; subst b
      obtain ⟨_,⟨x,_,rfl⟩,on,off⟩ := useful true
      change (x 0 && x 1) = true at on
      change (x 0 || x 1) = false at off
      simp_all
    by_cases ha : a.val < 2
    · obtain ⟨p,hp,keep⟩ := place identity 2 b
      have h0 : p.idx 0 = 0 := keep 0 (by decide) (by apply diff; change 0 ≠ b.val; omega)
      have h1 : p.idx 1 = 1 := keep 1 (by decide) (by apply diff; change 1 ≠ b.val; omega)
      have small : a = 0 ∨ a = 1 := by
        rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases small with rfl | rfl
      · simpa [Label.rename,h0,h1,hp] using permReject low p
      · simpa [Label.rename,h0,h1,hp] using permReject high p
    · obtain ⟨p,h0,h1,h2,h3⟩ := twoMore a b (by omega) lt
      simpa [Label.rename,h0,h1,h2,h3] using permReject apart p
  apply expandUp _ (fun _ => rfl)
  intro a b lt _
  obtain ⟨p,h0,h1⟩ := firstTwo a b (diff (by omega))
  simpa [Label.rename,h0,h1] using permReject one p

theorem lower30_of_three (earlier : Ledger D)
    (low : Reject D U [(0,1),(0,2)]) (high : Reject D U [(0,1),(1,2)])
    (apart : Reject D U [(0,1),(2,3)]) (gs : Net W13) (out : List W13)
    (nd : out.Nodup) (len : out.length = 6) (ok : Selects gs out) : 30 ≤ gs.length :=
  lower30_of_checks D U earlier (threePrefixes low high apart) gs out nd len ok

#print axioms threePrefixes
#print axioms lower30_of_three

end TreeSound

/-!
Finite profile keys and projection. This section connects the abstract
table test to sorting counts of distinct rows and retaining input flags.
-/
namespace TreeSound
open LayerCuts

variable {ι : Type}

/-- Wires in any fixed order, each exactly once. -/
structure Wires (ι : Type) where
  ids : List ι
  nodup : ids.Nodup
  all : ∀ i, i ∈ ids

abbrev Data := Nat → Nat → List Nat → Prop

def Wires.rowEq (w : Wires ι) : DecidableEq (Row ι) := fun x y =>
  if h : ∀ i ∈ w.ids, x i = y i then isTrue (funext (fun i => h i (w.all i)))
  else isFalse (fun eq => h (fun i _ => congrFun eq i))

/-- Insertion sort for short column lists, including equal counts. -/
def putCount (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: putCount x ys

def sortedCounts : List Nat → List Nat
  | [] => []
  | x :: xs => putCount x (sortedCounts xs)

private theorem putPerm (x : Nat) (xs : List Nat) : (putCount x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .rfl
  | cons y ys ih =>
    rw [putCount]
    split
    · exact .rfl
    · exact (List.Perm.cons y ih).trans (.swap _ _ _)

private theorem puts (x : Nat) {xs : List Nat} (h : xs.Pairwise (· ≤ ·)) :
    (putCount x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [putCount]
  | cons y ys ih =>
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp h
    rw [putCount]
    split
    · rename_i xy
      apply List.pairwise_cons.mpr
      refine ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact xy
      · exact Nat.le_trans xy (all _ hz)
    · rename_i xy
      refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
      intro z hz
      rcases List.mem_cons.mp ((putPerm x ys).mem_iff.mp hz) with rfl | hz
      · omega
      · exact all _ hz

theorem sortSpec (xs : List Nat) : (sortedCounts xs).Perm xs ∧
    (sortedCounts xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact ⟨.rfl,by simp [sortedCounts]⟩
  | cons x xs ih =>
    exact ⟨(putPerm _ _).trans (.cons x ih.1),puts _ ih.2⟩

def signed (dual : Bool) (m c : Nat) := if dual then m-c else c

def canonical (w : Wires ι) (R : Data) (dual : Bool) : Table ι :=
  fun d m c => R d m (sortedCounts (w.ids.map (fun i => signed dual m (c i))))

def counts (xs : List (Row ι)) (i : ι) := xs.countP (fun x => x i)

private theorem sameMembers {α : Type} {xs ys : List α} (a : xs.Nodup) (b : ys.Nodup)
    (mem : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  simp only [a.count,b.count,mem]

private theorem sameSort {xs ys : List Nat} (p : xs.Perm ys) :
    sortedCounts xs = sortedCounts ys := by
  exact List.Perm.eq_of_sorted (fun _ _ _ _ => Nat.le_antisymm) (sortSpec xs).2 (sortSpec ys).2
    ((sortSpec xs).1.trans (p.trans (sortSpec ys).1.symm))

private theorem permuted {α β : Type} {xs : List α} {ys : List β}
    (a : xs.Nodup) (b : ys.Nodup) (f : α → β) (inj : ∀ {x y}, f x = f y → x = y)
    (mem : ∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = y) : (xs.map f).Perm ys := by
  apply sameMembers _ b (fun y => List.mem_map.trans (mem y).symm)
  exact List.pairwise_map.mpr (List.Pairwise.imp (fun {_ _} ne eq => ne (inj eq)) a)

private theorem canonIso {xs ys : List (Row ι)} {X Y : Family ι} {f : Label ι}
    (a : Represents xs X) (b : Represents ys Y) (iso : Iso f X Y)
    (w : Wires ι) (R : Data) (dual : Bool) (d : Nat) :
    canonical w R dual d xs.length (counts xs) ↔ canonical w R dual d ys.length (counts ys) := by
  have wires : (w.ids.map f.idx).Perm w.ids := by
    apply permuted w.nodup w.nodup _ f.inj
    intro j
    obtain ⟨i,rfl⟩ := f.onto j
    exact ⟨fun _ => ⟨i,w.all _,rfl⟩,fun _ => w.all _⟩
  have rows : (xs.map (fun x => x ∘ f.idx)).Perm ys := by
    apply permuted a.1 b.1 _ (fun h => cancel f h)
    intro y
    obtain ⟨g,_,gf⟩ := inverse f
    have eq : (y ∘ g.idx) ∘ f.idx = y := by funext j; simp [gf]
    constructor
    · intro hy
      exact ⟨y ∘ g.idx,(a.2 _).mpr ((iso _).mpr (by rw [eq]; exact (b.2 _).mp hy)),eq⟩
    · rintro ⟨x,hx,rfl⟩
      exact (b.2 _).mpr ((iso _).mp ((a.2 _).mp hx))
  have len : xs.length = ys.length := by simpa using rows.length_eq
  have eq : counts ys = counts xs ∘ f.idx := by
    funext i
    simpa [counts,Function.comp_def] using (rows.countP_eq (fun x => x i)).symm
  have p := sameSort (wires.map (fun i => signed dual ys.length (counts xs i)))
  unfold canonical
  rw [len,eq]
  simpa [Function.comp_def] using
    (show R d ys.length (sortedCounts (w.ids.map (fun i => signed dual ys.length (counts xs i)))) ↔
      R d ys.length (sortedCounts ((w.ids.map f.idx).map (fun i => signed dual ys.length (counts xs i)))) by rw [p])

/-- A lookup needs no search over wire or row permutations. -/
theorem saved_iff {xs : List (Row ι)} {X : Family ι} (rep : Represents xs X)
    (w : Wires ι) (R : Data) (dual : Bool) (d : Nat) :
    Saved (canonical w R dual) d X ↔ canonical w R dual d xs.length (counts xs) := by
  constructor
  · rintro ⟨f,_,h,_,q,u⟩
    exact (canonIso rep q h w R dual d).mpr u
  · exact fun h => ⟨identity,X,fun _ => Iff.rfl,xs,rep,h⟩

theorem dualTable (w : Wires ι) (R : Data) (dual : Bool) :
    flipTable (fun _ => dual) (canonical w R false) = canonical w R dual := by
  funext d m c
  apply propext
  constructor
  · rintro ⟨_,h⟩
    exact h
  · exact fun h => ⟨identity,h⟩

variable [DecidableEq ι]

abbrev Flags (ι : Type) := Row ι → ι → Bool → Bool

/-- A bit is marked when some original input with that bit reaches this word. -/
def Tracks (p : Net ι) (X : Family ι) (F : Flags ι) :=
  ∀ y, Image p X y → ∀ i e, F y i e = true ↔ ∃ x, X x ∧ x i = e ∧ run p x = y

theorem initial (X : Family ι) : Tracks [] X (fun y i e => decide (y i = e)) := by
  rintro _ ⟨x,hx,rfl⟩ i e
  simp [run,hx]

/-- OR preimage flags on a collision. Only the parent rows are needed. -/
def mergeFlags [DecidableEq (Row ι)] (g : Gate ι) (xs : List (Row ι)) (F : Flags ι) :
    Flags ι := fun y i e => xs.any (fun z => decide (step g z = y) && F z i e)

theorem merged [DecidableEq (Row ι)] {xs : List (Row ι)} {X : Family ι}
    {p : Net ι} {F : Flags ι} (rep : Represents xs (Image p X)) (flags : Tracks p X F)
    (g : Gate ι) : Tracks (p ++ [g]) X (mergeFlags g xs F) := by
  intro y _ i e
  simp only [mergeFlags,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨z,hz,hy,h⟩
    obtain ⟨x,hx,he,rfl⟩ := (flags z ((rep.2 _).mp hz) i e).mp h
    exact ⟨x,hx,he,by rw [runAppend]; exact hy⟩
  · rintro ⟨x,hx,he,rfl⟩
    have hy : Image p X (run p x) := ⟨x,hx,rfl⟩
    exact ⟨_,(rep.2 _).mpr hy,by rw [runAppend]; rfl,(flags _ hy i e).mpr ⟨x,hx,he,rfl⟩⟩

def keep (xs : List (Row ι)) (F : Flags ι) (i : ι) (e : Bool) :=
  xs.filter (fun y => F y i e)

theorem filtered {xs : List (Row ι)} {X : Family ι} {p : Net ι} {F : Flags ι}
    (rep : Represents xs (Image p X)) (flags : Tracks p X F) (i : ι) (e : Bool) :
    Represents (keep xs F i e) (Image p (Fixed X i e)) := by
  refine ⟨rep.1.sublist (List.filter_sublist),?_⟩
  intro y
  rw [keep,List.mem_filter]
  constructor
  · rintro ⟨hy,he⟩
    obtain ⟨x,hx,hb,eq⟩ := (flags _ ((rep.2 _).mp hy) _ _).mp he
    exact ⟨x,⟨hx,hb⟩,eq⟩
  · rintro ⟨x,⟨hx,hb⟩,rfl⟩
    have hy : Image p X (run p x) := ⟨x,hx,rfl⟩
    exact ⟨(rep.2 _).mpr hy,(flags _ hy i e).mpr ⟨x,hx,hb,rfl⟩⟩

theorem onRoute (p : Net ι) (x : Row ι) (e : Bool) (i : ι) (h : x i = e) :
    run p x (path e i p).1 = e := by
  induction p generalizing x i with
  | nil => exact h
  | cons g p ih =>
    by_cases hit : Hit i g
    · rw [path,if_pos hit,run]
      apply ih
      rcases hit with rfl | rfl <;> cases e <;> by_cases eq : g.2 = g.1 <;>
        simp_all [step,dest]
    · rw [path,if_neg hit,run]
      apply ih
      simp [step,show i ≠ g.1 from fun e => hit (.inl e),show i ≠ g.2 from fun e => hit (.inr e),h]

/-- Remove the route column, complement remaining counts in the dual case,
and restore the known constant as padding for the common ambient type. -/
def projectedKey (w : Wires ι) (dual : Bool) (ys : List (Row ι)) (j : ι) (e : Bool) :=
  sortedCounts (signed dual ys.length (if e then ys.length else 0) ::
    (w.ids.erase j).map (fun i => signed dual ys.length (counts ys i)))

theorem lookup {xs : List (Row ι)} {X : Family ι} {p : Net ι} {F : Flags ι}
    (rep : Represents xs (Image p X)) (flags : Tracks p X F) (i : ι) (e : Bool)
    (w : Wires ι) (R : Data) (dual : Bool) (d : Nat) :
    Saved (canonical w R dual) d (Image p (Fixed X i e)) ↔
      R d (keep xs F i e).length (projectedKey w dual (keep xs F i e) (path e i p).1 e) := by
  have f := filtered rep flags i e
  rw [saved_iff f]
  let ys := keep xs F i e
  let j := (path e i p).1
  have fixed (y : Row ι) (hy : y ∈ ys) : y j = e := by
    obtain ⟨x,⟨_,hx⟩,rfl⟩ := (f.2 y).mp hy
    exact onRoute p x e i hx
  have ct : counts ys j = if e then ys.length else 0 := by
    unfold counts
    split
    · rename_i h; exact List.countP_eq_length.mpr (fun y hy => (fixed y hy).trans h)
    · rename_i h; exact List.countP_eq_zero.mpr (fun y hy q => h ((fixed y hy).symm.trans q))
  have eq := sameSort ((List.perm_cons_erase (w.all j)).map
    (fun k => signed dual ys.length (counts ys k)))
  rw [List.map_cons,ct] at eq
  exact iff_of_eq (congrArg (R d ys.length) eq)

/-- A concrete negative lookup discharges the projected child, subject
to the earlier ledger entry and the deletion budget. -/
theorem missingProfile {C : List (Entry ι)} {T : Table ι}
    {xs : List (Row ι)} {X : Family ι} {p : Net ι} {F : Flags ι} {B : Nat}
    (rep : Represents xs (Image p X)) (flags : Tracks p X F) (i : ι) (e : Bool)
    (w : Wires ι) (R : Data) (dual : Bool) (L r : Nat)
    (earlier : ⟨Fixed X i e,L,some (canonical w R dual)⟩ ∈ C)
    (budget : B = L+r)
    (tight : r ≤ (path e i p).2 ∨
      (r ≤ (path e i p).2 + 1 ∧ Varies (Image p X) (path e i p).1))
    (miss : ¬ R (p.length - (path e i p).2) (keep xs F i e).length
      (projectedKey w dual (keep xs F i e) (path e i p).1 e)) : Checked C X B T p false :=
  Checked.absent p i e L r _ earlier budget tight
    (fun h => miss ((lookup rep flags i e w R dual _).mp h))

#print axioms sortSpec
#print axioms saved_iff
#print axioms dualTable
#print axioms initial
#print axioms merged
#print axioms filtered
#print axioms lookup
#print axioms missingProfile

end TreeSound
