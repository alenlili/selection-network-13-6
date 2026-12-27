import LayerCuts

/-!
A tree-free improvement for selection networks. Before the first repeated
wire every output depends on at most two original wires. When each bit is
available four times, both outputs of the first repeat are still mixed.
-/
namespace PathBounds

open LayerCuts
variable {ι : Type} [DecidableEq ι]

/-- Fix one input and keep a full layer on the other active wires. -/
theorem restrict {X : Family ι} {A : List ι} {k : Nat} (nd : A.Nodup)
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

/-- Simultaneously prescribe one bit on a list, allowing repeated indices. -/
theorem uniform {X : Family ι} {A : List ι} {k : Nat} (nd : A.Nodup)
    (rich : Rich X A k) (b : Bool) (S : List ι)
    (size : k ≤ A.length) (fit : if b then S.length ≤ k else S.length + k ≤ A.length) :
    ∃ x, X x ∧ ∀ i ∈ S, i ∈ A → x i = b := by
  induction S generalizing A k X with
  | nil =>
    obtain ⟨x,hx,_⟩ := rich (A.take k) (nd.sublist (List.take_sublist _ _))
      (List.length_take_of_le size) (fun _ hm => List.mem_of_mem_take hm)
    exact ⟨x,hx,by simp⟩
  | cons w S ih =>
    by_cases hw : w ∈ A
    · have he : b.toNat ≤ k := by cases b <;> simp at fit ⊢ <;> omega
      have ls := List.length_erase_of_mem hw
      obtain ⟨x,⟨hx,hb⟩,rest⟩ := ih (nd.erase w) (restrict nd rich w hw b he)
        (by cases b <;> simp at fit ⊢ <;> omega) (by cases b <;> simp at fit ⊢ <;> omega)
      refine ⟨x,hx,?_⟩
      intro i hi ha
      by_cases e : i = w
      · exact e.symm ▸ hb
      · exact rest i (List.mem_of_ne_of_mem e hi) (nd.mem_erase_iff.mpr ⟨e,ha⟩)
    · obtain ⟨x,hx,rest⟩ := ih nd rich size (by cases b <;> simp at fit ⊢ <;> omega)
      exact ⟨x,hx,fun i hi ha => rest i (List.mem_of_ne_of_mem (show i ≠ w from fun e => hw (e ▸ ha)) hi) ha⟩

theorem pathJoin (p q : Net ι) (e : Bool) (w : ι) :
    path e w (p ++ q) =
      let r := path e w p
      let s := path e r.1 q
      (s.1, r.2 + s.2) := by
  induction p generalizing w with
  | nil => simp [path]
  | cons g p ih =>
    by_cases h : Hit w g
    · simp only [List.cons_append, path, if_pos h, ih]
      simp [Nat.add_right_comm]
    · simp only [List.cons_append, path, if_neg h, ih]

private theorem fresh (p : Net ι) (w : ι) (h : Avoids p w) (x : Row ι) (b : Bool) :
    run p x w = x w ∧ path b w p = (w,0) := by
  induction p generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons g p ih =>
    have a := h g List.mem_cons_self
    have ne : ¬ Hit w g := fun e => e.elim a.1 a.2
    obtain ⟨u,v⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (step g x)
    rw [run, u, path, if_neg ne, v]
    simp [step, a.1,a.2]

/-- A sufficient summary of an initial sequence of disjoint gates. -/
private structure Sparse (A : List ι) (p : Net ι) : Prop where
  support : ∀ i ∈ A, ∃ u v, u ∈ A ∧ v ∈ A ∧
    ∀ (x : Row ι) (b : Bool), x u = b → x v = b → run p x i = b
  trace : ∀ i, Avoids p i ∨ ∃ e, path e i p = (i,1)

private theorem addFresh {A : List ι} {p : Net ι} (s : Sparse A p)
    (g : Gate ι) (ha : g.1 ∈ A) (hb : g.2 ∈ A)
    (fa : Avoids p g.1) (fb : Avoids p g.2) : Sparse A (p ++ [g]) := by
  constructor
  · intro i hi
    by_cases h : Hit i g
    · refine ⟨_,_,ha,hb,?_⟩
      intro x b hx hy
      rw [runAppend, run, run]
      have u := (fresh p _ fa x b).1.trans hx
      have v := (fresh p _ fb x b).1.trans hy
      unfold step
      split
      · simp [u,v]
      · split
        · simp [u,v]
        · rename_i m n
          exact (h.elim m n).elim
    · obtain ⟨u,v,hu,hv,eq⟩ := s.support i hi
      refine ⟨u,v,hu,hv,?_⟩
      intro x b hx hy
      simp only [runAppend, run, step, if_neg (show i ≠ g.1 from fun e => h (.inl e)),
        if_neg (show i ≠ g.2 from fun e => h (.inr e))]
      exact eq x b hx hy
  · intro i
    by_cases h : Hit i g
    · right
      have fi : Avoids p i := by rcases h with rfl | rfl <;> assumption
      obtain ⟨b,hd⟩ : ∃ b, dest b g = i := by
        rcases h with rfl | rfl
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
      refine ⟨b,?_⟩
      rw [pathJoin, (fresh p i fi (fun _ => false) b).2]
      simp [path, h, hd]
    · rcases s.trace i with hi | ⟨b,he⟩
      · left
        intro v hv
        rcases List.mem_append.mp hv with hp | hq
        · exact hi v hp
        · rw [List.eq_of_mem_singleton hq]
          exact ⟨fun e => h (.inl e), fun e => h (.inr e)⟩
      · right
        exact ⟨b,by rw [pathJoin, he]; simp [path, h]⟩

private theorem charge (p q : Net ι) (A : List ι) (X : Family ι)
    (nd : A.Nodup) (k L : Nat) (rich : Rich X A k) (ins : Inside (p ++ q) A)
    (ok : Collapses (p ++ q) X) (w : ι) (hw : w ∈ A) (e : Bool)
    (pos : e.toNat ≤ k) (prev : Bound ι (A.length-1) (k-e.toNat) L)
    (mixed : Varies (Image p X) (path e w p).1) :
    L + (path e w p).2 + 1 ≤ (p ++ q).length := by
  obtain ⟨a,t,len,idle,keep,last,eq⟩ := bypass (p ++ q) e w identity
  have inside : Inside a (A.erase w) := by
    intro i hi
    by_cases h : i = w
    · subst i; exact idle
    · exact keep i (ins i (fun hm => hi (nd.mem_erase_iff.mpr ⟨h,hm⟩)))
  have low := prev _ _ a (nd.erase w) (List.length_erase_of_mem hw)
    (restrict nd rich w hw e pos) inside (by
      intro x hx y hy
      funext i
      obtain ⟨j,rfl⟩ := t.onto i
      exact congrFun ((eq x hx.2).trans ((ok _ hx.1 _ hy.1).trans (eq y hy.2).symm)) j)
  have nonzero (i : ι) (h : Varies (Image p X) i) : (path e i q).2 ≠ 0 := by
    intro z
    apply mustTouch q _ ((suffix p q X).mp ok) i h
    clear len ins ok keep eq last
    induction q with
    | nil => simp [Avoids]
    | cons g q ih =>
      by_cases hg : Hit i g
      · simp [path,hg] at z
      · rw [path, if_neg hg] at z
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨fun e => hg (.inl e), fun e => hg (.inr e)⟩
        · exact ih z v hv
  rw [pathJoin] at len
  have h := nonzero _ mixed
  simp only at len
  omega

private theorem repeatCost {A : List ι} {X : Family ι} {k L : Nat}
    {p : Net ι} (s : Sparse A p) (nd : A.Nodup) (rich : Rich X A k)
    (sizes : 4 ≤ k ∧ k+4 ≤ A.length) (prev : ∀ e : Bool, Bound ι (A.length-1) (k-e.toNat) L)
    (g : Gate ι) (q : Net ι) (ins : Inside ((p ++ [g]) ++ q) A)
    (ok : Collapses ((p ++ [g]) ++ q) X) (ha : g.1 ∈ A) (hb : g.2 ∈ A)
    (w : ι) (hw : w ∈ A) (hit : Hit w g) (old : ¬ Avoids p w) :
    L + 3 ≤ ((p ++ [g]) ++ q).length := by
  obtain ⟨e,first⟩ := (s.trace w).resolve_left old
  have pc : path e w (p ++ [g]) = (dest e g,2) := by
    rw [pathJoin, first]
    simp [path,hit]
  have varies : Varies (Image (p ++ [g]) X) (path e w (p ++ [g])).1 := by
    obtain ⟨i,j,hi,hj,hu⟩ := s.support _ ha
    obtain ⟨r,t,hr,ht,hv⟩ := s.support _ hb
    have both (b : Bool) : ∃ y, Image (p ++ [g]) X y ∧ y (dest e g) = b := by
      obtain ⟨x,hx,h⟩ := uniform nd rich b [i,j,r,t] (by omega)
        (by cases b <;> simp <;> omega)
      have a := hu x b (h i (by simp) hi) (h j (by simp) hj)
      have c := hv x b (h r (by simp) hr) (h t (by simp) ht)
      refine ⟨_,⟨x,hx,rfl⟩,?_⟩
      rw [runAppend,run,run]
      unfold step
      split
      · simp [a,c]
      · split
        · simp [a,c]
        · cases e <;> simp_all [dest]
    obtain ⟨u,hu,fu⟩ := both false
    obtain ⟨v,hv,fv⟩ := both true
    exact ⟨u,v,hu,hv,by rw [pc]; simp [fu,fv]⟩
  have c := charge _ _ A X nd k L rich ins ok w hw e
    (by cases e <;> simp <;> omega) (prev e) varies
  rw [pc] at c
  exact c

/-- One of the two deletion directions costs at least three gates. -/
theorem three (n k L : Nat) (size : 4 ≤ k ∧ k+4 ≤ n)
    (minPrev : Bound ι (n-1) k L) (maxPrev : Bound ι (n-1) (k-1) L) :
    Bound ι n k (L+3) := by
  intro A X net nd len rich inside ok
  subst n
  have prev (e : Bool) : Bound ι (A.length-1) (k-e.toNat) L := by
    cases e
    · exact minPrev
    · exact maxPrev
  have scan (q p : Net ι) (s : Sparse A p) (ins : Inside (p ++ q) A)
      (h : Collapses (p ++ q) X) : L+3 ≤ (p ++ q).length := by
    induction q generalizing p with
    | nil =>
      have pos : 0 < A.length := by omega
      obtain ⟨w,hw⟩ : ∃ w, w ∈ A := by cases A <;> simp_all
      obtain ⟨u,v,hu,hv,eq⟩ := s.support w hw
      have both (b : Bool) : ∃ x, X x ∧ run p x w = b := by
        obtain ⟨x,hx,f⟩ := uniform nd rich b [u,v] (by omega) (by cases b <;> simp <;> omega)
        exact ⟨x,hx,eq _ _ (f _ (by simp) hu) (f _ (by simp) hv)⟩
      obtain ⟨x,hx,fx⟩ := both false
      obtain ⟨y,hy,fy⟩ := both true
      rw [List.append_nil] at h
      have e := congrFun (h x hx y hy) w
      simp [fx,fy] at e
    | cons g q ih =>
      have mem : g ∈ p ++ g :: q := List.mem_append_right _ List.mem_cons_self
      have ha : g.1 ∈ A := Classical.byContradiction fun hn => (ins _ hn g mem).1 rfl
      have hb : g.2 ∈ A := Classical.byContradiction fun hn => (ins _ hn g mem).2 rfl
      rw [show p ++ g :: q = (p ++ [g]) ++ q by simp] at ins h ⊢
      by_cases fa : Avoids p g.1
      · by_cases fb : Avoids p g.2
        · exact ih _ (addFresh s g ha hb fa fb) ins h
        · exact repeatCost s nd rich size prev g q ins h ha hb _ hb (.inr rfl) fb
      · exact repeatCost s nd rich size prev g q ins h ha hb _ ha (.inl rfl) fa
  have start : Sparse A [] := by
    constructor
    · exact fun i hi => ⟨i,i,hi,hi,fun _ _ h _ => h⟩
    · exact fun _ => Or.inl (by simp [Avoids])
  exact scan net [] start inside ok

theorem fromBound (L : Nat) (lower : Bound (Fin 13) 13 6 L)
    (gs : Net (Fin 13)) (out : List (Fin 13))
    (nd : out.Nodup) (len : out.length = 6) (ok : Selects gs out) : L ≤ gs.length := by
  have col := singleton gs out nd ok
  rw [len] at col
  have allWires : ∀ i : Fin 13, i ∈ List.finRange 13 := by decide +kernel
  apply lower (List.finRange 13) (Layer 6) gs (by decide +kernel) rfl _ _ col
  · intro b hb lb _
    refine ⟨fun i => decide (i ∈ b), ⟨b,hb,lb,?_⟩,?_⟩ <;> simp
  · exact fun i h => (h (allWires i)).elim

#print axioms three

end PathBounds


/-!
A small dead-prefix certificate for selecting three out of seven.
Rows are 7-bit words. Every reuse is checked on full rows under a single
wire bijection. A path that uses two gates and is still mixed is too long.
-/

namespace SevenAudit
open LayerCuts PathBounds

abbrev W := Fin 7
abbrev G := Gate W
abbrev N := Net W

def inputs : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112]
def bits (z : Nat) : Row W := fun i => z.testBit i.val
def X : Family W := fun x => ∃ z ∈ inputs, bits z = x

private theorem fullLayer : Rich X (List.finRange 7) 3 := by
  have mem : ∀ a b c : W, a ≠ b → a ≠ c → b ≠ c →
      (2^a.val ||| 2^b.val ||| 2^c.val) ∈ inputs := by decide +kernel
  intro b nb len _
  match b with
  | [u,v,w] =>
    simp at nb
    refine ⟨_,⟨_,mem u v w nb.1.1 nb.1.2 nb.2,rfl⟩,?_⟩
    intro i _
    simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Fin.ext h.symm)
      · exact Or.inr (Or.inl (Fin.ext h.symm))
      · exact Or.inr (Or.inr (Fin.ext h.symm))
    · rintro (rfl | rfl | rfl) <;> simp
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at len

private theorem small (i : W) (e : Bool) : Smaller X i e 8 := by
  have lo : Bound W 6 2 8 ∧ Bound W 6 3 8 := by
    have a : Bound W 2 1 1 := by
      apply raiseBound 2 1 0 1 false (by decide) (by decide)
      intro _ _ _ _ _ _ _ _
      exact Nat.zero_le _
    have b : Bound W 3 2 2 := raiseBound 3 2 1 1 true (by decide) (by decide) a
    have c : Bound W 4 2 4 := raiseBound 4 2 2 2 false (by decide) (by decide) b
    have d : Bound W 5 2 6 := raiseBound 5 2 4 2 false (by decide) (by decide) c
    exact ⟨raiseBound 6 2 6 2 false (by decide) (by decide) d,
           raiseBound 6 3 6 2 true (by decide) (by decide) d⟩
  have prev : Bound W 6 (3-e.toNat) 8 := by
    cases e
    · exact lo.2
    · exact lo.1
  have nd : (List.finRange 7).Nodup := by decide +kernel
  have all : ∀ j : W, j ∈ List.finRange 7 := by decide +kernel
  intro a idle ok
  refine prev _ _ a (nd.erase i) (by rw [List.length_erase_of_mem (all i)]; rfl)
    (restrict nd fullLayer i (all i) e (by cases e <;> decide)) ?_ ok
  intro j h
  by_cases hj : j = i
  · exact hj.symm ▸ idle
  · exact (h (nd.mem_erase_iff.mpr ⟨hj, all j⟩)).elim

def gate (g : G) (z : Nat) : Nat :=
  if bits z g.1 && !(bits z g.2) then z ^^^ 2^g.1.val ^^^ 2^g.2.val else z

private theorem bitGate (g : G) (z : Nat) : bits (gate g z) = step g (bits z) := by
  funext i
  by_cases a : i = g.1
  · subst i
    cases h : bits z g.1 <;> cases j : bits z g.2 <;> simp [step,gate,h,j]
    have ne : g.2.val ≠ g.1.val := fun e => by rw [Fin.ext e, h] at j; contradiction
    simp [bits, Nat.testBit_xor, ne] at h ⊢
    exact h
  by_cases b : i = g.2
  · subst i
    cases h : bits z g.1 <;> cases j : bits z g.2 <;> simp [step,gate,h,j,a]
    simp [bits, Nat.testBit_xor, show g.1.val ≠ g.2.val from
      fun e => a (Fin.ext e.symm)] at j ⊢
    exact j
  · unfold gate
    split
    · simp [step,bits,a,b,Nat.testBit_xor,
        show g.1.val ≠ i.val from fun e => a (Fin.ext e.symm),
        show g.2.val ≠ i.val from fun e => b (Fin.ext e.symm)]
    · simp [step,a,b]

def evaluate : N → Nat → Nat
  | [], z => z
  | g :: p, z => evaluate p (gate g z)

private theorem correct (p : N) (z : Nat) : bits (evaluate p z) = run p (bits z) := by
  induction p generalizing z with
  | nil => rfl
  | cons g p ih => rw [evaluate, ih, bitGate, run]

def words (p : N) := inputs.map (evaluate p)
abbrev Rows (p : N) (r : List Nat) :=
  (∀ z ∈ words p, z ∈ r) ∧ ∀ z ∈ r, z ∈ words p

private theorem imageRows {p : N} {r : List Nat} (h : Rows p r) (x : Row W) :
    Image p X x ↔ ∃ z ∈ r, bits z = x := by
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,h.1 _ (List.mem_map.mpr ⟨z,hz,rfl⟩),correct p z⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (h.2 z hz)
    exact ⟨_,⟨t,ht,rfl⟩,(correct p t).symm⟩

/-- No shortest solution of size at most ten extends this prefix. -/
def Dead (p : N) :=
  ∀ q : N, (p ++ q).length ≤ 10 → Collapses (p ++ q) X →
    (∀ gs, Collapses gs X → (p ++ q).length ≤ gs.length) → False

abbrev Both (p : N) (r : List Nat) (g : G) :=
  (∀ z ∈ r, bits z g.1 = true → bits z g.2 = true) ∨
  (∀ z ∈ r, bits z g.1 = false → bits z g.2 = false) ∨
  ∃ e : Bool, ∃ i : W,
    (path e i (p ++ [g])).2 = 2 ∧
    (∃ x ∈ r, bits (gate g x) (dest e g) = true) ∧
    (∃ x ∈ r, bits (gate g x) (dest e g) = false) ∧
    (path e i (p ++ [g])).1 = dest e g

private theorem prune {p : N} {r : List Nat} (h : Rows p r) (g : G) (check : Both p r g) :
    Dead (p ++ [g]) := by
  intro q budget ok best
  have useful := usefulInShortest p q g X ok best
  rcases check with increasing | decreasing | ⟨e,i,cost,⟨u,hu,yes⟩,⟨v,hv,no⟩,last⟩
  · obtain ⟨x,hx,a,b⟩ := useful true
    obtain ⟨z,hz,rfl⟩ := (imageRows h x).mp hx
    have w := increasing z hz a
    simp [w] at b
  · obtain ⟨x,hx,a,b⟩ := useful false
    obtain ⟨z,hz,rfl⟩ := (imageRows h x).mp hx
    have w := decreasing z hz a
    simp [w] at b
  · have member (z : Nat) (hz : z ∈ r) : Image (p ++ [g]) X (bits (gate g z)) := by
      obtain ⟨x,hx,hp⟩ := (imageRows h (bits z)).mpr ⟨z,hz,rfl⟩
      exact ⟨x,hx,by rw [runAppend,hp,bitGate]; rfl⟩
    have mix : Varies (Image (p ++ [g]) X) (path e i (p ++ [g])).1 :=
      ⟨_,_,member _ hu,member _ hv,by rw [last,yes,no]; decide⟩
    have lb := (costCut _ _ X e i 8 ok (small i e)).2 mix
    omega

/-- The listed links must account for every increasing pair that survives
the cuts. Reversing a gate is justified by a suffix relabelling. -/
abbrev Valid (p : N) (r : List Nat) (links : List G) :=
  Rows p r ∧
  (∃ i : W, (∃ x ∈ r, bits x i = true) ∧ (∃ x ∈ r, bits x i = false)) ∧
  ∀ a b : W, a.val < b.val → 10 ≤ p.length ∨ (a,b) ∈ links ∨ Both p r (a,b)

theorem close (p : N) (r : List Nat) (links : List G) (h : Valid p r links)
    (kids : ∀ g ∈ links, Dead (p ++ [g])) : Dead p := by
  obtain ⟨rows,⟨i,⟨u,hu,yes⟩,⟨v,hv,no⟩⟩,pairs⟩ := h
  have asc (a b : W) (hab : a.val < b.val) : Dead (p ++ [(a,b)]) := by
    rcases pairs a b hab with done | link | cut
    · intro q cap
      simp only [List.length_append,List.length_cons,List.length_nil] at cap
      omega
    · exact kids _ link
    · exact prune rows _ cut
  intro q budget ok best
  cases q with
  | nil =>
    rw [List.append_nil] at ok
    obtain ⟨x,hx,ex⟩ := (imageRows rows _).mpr ⟨u,hu,rfl⟩
    obtain ⟨y,hy,ey⟩ := (imageRows rows _).mpr ⟨v,hv,rfl⟩
    have e := congrFun (ok x hx y hy) i
    rw [ex,ey,yes,no] at e
    contradiction
  | cons g q =>
    rw [show p ++ g :: q = (p ++ [g]) ++ q by simp] at ok best budget
    by_cases hlt : g.1.val < g.2.val
    · exact asc _ _ hlt q budget ok best
    by_cases he : g.1 = g.2
    · obtain ⟨z,_,a,b⟩ := usefulInShortest _ _ _ _ ok best true
      rw [he, b] at a
      contradiction
    obtain ⟨q',len,ok'⟩ := reverseGate _ _ _ _ ok
    have same : ((p ++ [(g.2,g.1)]) ++ q').length = ((p ++ [g]) ++ q).length := by simp [len]
    have neq : g.1.val ≠ g.2.val := fun e => he (Fin.ext e)
    exact asc _ _ (by omega : g.2.val < g.1.val) q' (by rw [same]; exact budget) (ok')
      (by rw [same]; exact best)

/-- A decimal digit at position i specifies the new index for old wire i. -/
def index (v : Nat) (i : W) : W := Fin.ofNat 7 (v / 10^i.val % 10)

private def part (v z : Nat) (i : W) := if bits z (index v i) then 2^i.val else 0

def permute (v z : Nat) :=
  part v z 0 ||| part v z 1 ||| part v z 2 ||| part v z 3 |||
  part v z 4 ||| part v z 5 ||| part v z 6

private theorem partBit (v z : Nat) (i j : W) :
    (part v z i).testBit j.val = (bits z (index v i) && decide (i = j)) := by
  unfold part
  split
  · rename_i h
    rw [Nat.testBit_two_pow, h, Bool.true_and]
    by_cases eq : i = j
    · simp [eq]
    · simp [eq, show i.val ≠ j.val from fun e => eq (Fin.ext e)]
  · rename_i h
    simp [h]

private theorem reindex (v z : Nat) : bits (permute v z) = bits z ∘ index v := by
  have cases7 : ∀ j : W, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
  funext j
  change (permute v z).testBit j.val = bits z (index v j)
  simp only [permute, Nat.testBit_or, partBit]
  rcases cases7 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

abbrev Link (p q : N) (v : Nat) :=
  p.length = q.length ∧ (∀ i j : W, index v i = index v j → i = j) ∧
  (∀ j : W, ∃ i, index v i = j) ∧
  ∀ z ∈ words q, permute v z ∈ words p

theorem transfer {p q : N} (d : Dead q) (v : Nat) (link : Link p q v) : Dead p := by
  obtain ⟨len,inj,surj,incl⟩ := link
  let f : Label W := ⟨index v, fun {i j} => inj i j, surj⟩
  have same (y : Row W) (hy : Image q X y) : Image p X (y ∘ f.idx) := by
    obtain ⟨z,hz,rfl⟩ := (imageRows (p:=q) (r:=words q) ⟨fun _ h => h,fun _ h => h⟩ y).mp hy
    exact (imageRows (p:=p) (r:=words p) ⟨fun _ h => h,fun _ h => h⟩ _).mpr
      ⟨_,incl z hz,reindex _ _⟩
  intro tail budget ok best
  have h := reuse f _ _ same tail ((suffix _ _ _).mp ok)
  have eq : (q ++ tail.map f.rename).length = (p ++ tail).length := by simp [len]
  exact d _ (by rw [eq]; exact budget) ((suffix _ _ _).mpr h) (by rw [eq]; exact best)

/- Compressed base certificate. Lists in the calls to close give the
exact row sets and the complete lists of surviving pairs. -/

private def p0 : N := []
private def p1 : N := [(0,1)]
private def p2 : N := [(0,1),(2,3)]
private def p3 : N := [(0,1),(2,3),(0,2)]
private def p4 : N := [(0,1),(2,3),(4,5)]
private def p5 : N := [(0,1),(2,3),(0,2),(2,4)]
private def p6 : N := [(0,1),(2,3),(0,2),(4,5)]
private def p7 : N := [(0,1),(2,3),(0,2),(2,4),(2,5)]
private def p8 : N := [(0,1),(2,3),(0,2),(2,4),(5,6)]
private def p9 : N := [(0,1),(2,3),(0,2),(4,5),(2,4)]
private def p10 : N := [(0,1),(2,3),(0,2),(2,4),(5,6),(2,5)]
private def p11 : N := [(0,1),(2,3),(0,2),(2,4),(5,6),(4,6)]
private def p12 : N := [(0,1),(2,3),(0,2),(4,5),(2,4),(4,6)]
private def p13 : N := [(0,1),(2,3),(0,2),(2,4),(5,6),(2,5),(4,6)]
private def p14 : N := [(0,1),(2,3),(0,2),(2,4),(5,6),(4,6),(2,4)]
private def p15 : N := [(0,1),(2,3),(0,2),(2,4),(5,6),(2,5),(4,6),(4,5)]
private def p16 : N := [(0,1),(2,3),(0,2),(2,4),(5,6),(2,5),(4,6),(4,5),(1,5)]
private def p17 : N := [(0,1),(2,3),(0,2),(2,4),(5,6),(2,5),(4,6),(4,5),(1,5),(1,4)]

private theorem d17 : Dead p17 := by
  apply close p17 [104,112] [] (by decide +kernel)
  simp

private theorem d16 : Dead p16 := by
  apply close p16 [98,104,112] [(1,4)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst g
  exact d17

private theorem d15 : Dead p15 := by
  apply close p15 [74,98,104,112] [(1,5),(3,5)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact d16
  · exact transfer d16 6541230 (by decide +kernel)

private theorem d14 : Dead p14 := by
  apply close p14 [74,82,88,98,104,112] [] (by decide +kernel)
  simp

private theorem d13 : Dead p13 := by
  apply close p13 [74,82,88,98,104,112] [(4,5)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst g
  exact d15

private theorem d12 : Dead p12 := by
  apply close p12 [42,74,82,88,98,104,112] [(1,6),(3,6),(5,6)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact transfer d14 6351240 (by decide +kernel)
  · exact transfer d14 6354210 (by decide +kernel)
  · exact transfer d14 6453210 (by decide +kernel)

private theorem d11 : Dead p11 := by
  apply close p11 [70,74,76,82,88,98,104,112] [(2,4),(2,5)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact d14
  · exact transfer d13 6543210 (by decide +kernel)

private theorem d10 : Dead p10 := by
  apply close p10 [26,50,56,74,82,88,98,104,112] [(4,6)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst g
  exact d13

private theorem d9 : Dead p9 := by
  apply close p9 [26,42,50,56,74,82,88,98,104,112] [(4,6)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst g
  exact d12

private theorem d8 : Dead p8 := by
  apply close p8 [22,26,28,74,82,88,98,104,112] [(2,5),(4,6)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact d10
  · exact d11

private theorem d7 : Dead p7 := by
  apply close p7 [26,42,50,56,74,82,88,98,104,112] [] (by decide +kernel)
  simp

private theorem d6 : Dead p6 := by
  apply close p6 [14,38,42,44,50,56,70,74,76,98,104,112] [(2,4),(2,6)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact d9
  · exact transfer d8 4653210 (by decide +kernel)

private theorem d5 : Dead p5 := by
  apply close p5 [22,26,28,42,50,56,74,82,88,98,104,112] [(2,5),(2,6),(5,6)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact d7
  · exact transfer d7 5643210 (by decide +kernel)
  · exact d8

private theorem d4 : Dead p4 := by
  apply close p4 [11,14,35,42,44,50,56,67,74,76,98,104,112] [(0,2),(0,4),(2,4)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact transfer d6 6543210 (by decide +kernel)
  · exact transfer d6 6325410 (by decide +kernel)
  · exact transfer d6 6321054 (by decide +kernel)

private theorem d3 : Dead p3 := by
  apply close p3 [14,22,26,28,38,42,44,50,56,70,74,76,82,88,98,104,112] [(2,4),(2,5),(2,6),(4,5),(4,6),(5,6)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact d5
  · exact transfer d5 6453210 (by decide +kernel)
  · exact transfer d5 4653210 (by decide +kernel)
  · exact d6
  · exact transfer d6 5643210 (by decide +kernel)
  · exact transfer d6 5463210 (by decide +kernel)

private theorem d2 : Dead p2 := by
  apply close p2 [11,14,19,26,28,35,42,44,50,56,67,74,76,82,88,98,104,112] [(0,2),(4,5),(4,6),(5,6)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact d3
  · exact d4
  · exact transfer d4 5643210 (by decide +kernel)
  · exact transfer d4 5463210 (by decide +kernel)

private theorem d1 : Dead p1 := by
  apply close p1 [7,11,14,19,22,26,28,35,38,42,44,50,52,56,67,70,74,76,82,84,88,98,100,104,112] [(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d2
  · exact transfer d2 6534210 (by decide +kernel)
  · exact transfer d2 6354210 (by decide +kernel)
  · exact transfer d2 3654210 (by decide +kernel)
  · exact transfer d2 6532410 (by decide +kernel)
  · exact transfer d2 6352410 (by decide +kernel)
  · exact transfer d2 3652410 (by decide +kernel)
  · exact transfer d2 6325410 (by decide +kernel)
  · exact transfer d2 3625410 (by decide +kernel)
  · exact transfer d2 3265410 (by decide +kernel)

private theorem d0 : Dead p0 := by
  apply close p0 [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)] (by decide +kernel)
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d1
  · exact transfer d1 6543120 (by decide +kernel)
  · exact transfer d1 6541320 (by decide +kernel)
  · exact transfer d1 6514320 (by decide +kernel)
  · exact transfer d1 6154320 (by decide +kernel)
  · exact transfer d1 1654320 (by decide +kernel)
  · exact transfer d1 6543102 (by decide +kernel)
  · exact transfer d1 6541302 (by decide +kernel)
  · exact transfer d1 6514302 (by decide +kernel)
  · exact transfer d1 6154302 (by decide +kernel)
  · exact transfer d1 1654302 (by decide +kernel)
  · exact transfer d1 6541032 (by decide +kernel)
  · exact transfer d1 6514032 (by decide +kernel)
  · exact transfer d1 6154032 (by decide +kernel)
  · exact transfer d1 1654032 (by decide +kernel)
  · exact transfer d1 6510432 (by decide +kernel)
  · exact transfer d1 6150432 (by decide +kernel)
  · exact transfer d1 1650432 (by decide +kernel)
  · exact transfer d1 6105432 (by decide +kernel)
  · exact transfer d1 1605432 (by decide +kernel)
  · exact transfer d1 1065432 (by decide +kernel)

private theorem shortest (n : Nat) (q : N) (len : q.length ≤ n) (h : Collapses q X) :
    ∃ p : N, p.length ≤ n ∧ Collapses p X ∧
      ∀ r : N, Collapses r X → p.length ≤ r.length := by
  induction n generalizing q with
  | zero => exact ⟨q,len,h,fun _ _ => by omega⟩
  | succ n ih =>
    by_cases cond : ∃ p : N, p.length ≤ n ∧ Collapses p X
    · obtain ⟨p,hp,hc⟩ := cond
      obtain ⟨r,hr,s,t⟩ := ih p hp hc
      exact ⟨r,by omega,s,t⟩
    · refine ⟨q,len,h,?_⟩
      intro p hp
      have larger : ¬ p.length ≤ n := fun le => cond ⟨p,le,hp⟩
      omega

theorem lowerSeven (gs : N) (h : Collapses gs X) : 11 ≤ gs.length := by
  by_cases short : gs.length ≤ 10
  · obtain ⟨p,hp,s,t⟩ := shortest 10 gs short h
    exact (d0 p hp s t).elim
  · omega

#print axioms close
#print axioms transfer
#print axioms lowerSeven

end SevenAudit


/-! Transport the checked seven-wire base through duality and path deletion. -/
namespace LiftSeven

open LayerCuts PathBounds SevenAudit
variable {ι : Type} [DecidableEq ι]

def outside (dual : Bool) (b : Bool) := if dual then !b else b
def readRow (dual : Bool) (f : W → ι) (x : Row ι) : Row W :=
  fun i => outside dual (x (f i))

/-- Restrict an active network to the chosen labelling. Complementation
reverses each comparison without changing the number of gates. -/
theorem restrictRun (A : List ι) (gs : Net ι) (inside : Inside gs A)
    (f : W → ι) (inj : ∀ {i j}, f i = f j → i = j) (all : ∀ a ∈ A, ∃ i, f i = a)
    (dual : Bool) :
    ∃ p : N, p.length = gs.length ∧ ∀ x, run p (readRow dual f x) = readRow dual f (run gs x) := by
  induction gs with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨p,len,hp⟩ := ih (fun a ha v hv => inside a ha v (List.mem_cons_of_mem _ hv))
    have ha : g.1 ∈ A := Classical.byContradiction fun h =>
      (inside _ h g List.mem_cons_self).1 rfl
    have hb : g.2 ∈ A := Classical.byContradiction fun h =>
      (inside _ h g List.mem_cons_self).2 rfl
    obtain ⟨a,ea⟩ := all _ ha
    obtain ⟨b,eb⟩ := all _ hb
    let edge : G := if dual then (b,a) else (a,b)
    refine ⟨edge :: p, by simp [len], ?_⟩
    intro x
    have eq : step edge (readRow dual f x) = readRow dual f (step g x) := by
      funext i
      have h1 : f i = g.1 ↔ i = a := by rw [← ea]; exact ⟨inj, congrArg _⟩
      have h2 : f i = g.2 ↔ i = b := by rw [← eb]; exact ⟨inj, congrArg _⟩
      by_cases u : i = a <;> by_cases v : i = b <;> cases dual <;>
        simp [step, edge, readRow, outside, h1, h2, ea, eb, u, v,
          Bool.and_comm, Bool.or_comm] <;> simp_all
    rw [run, eq, hp, run]

theorem base (dual : Bool) : Bound ι 7 (if dual then 4 else 3) 11 := by
  intro A Y gs nd len rich inside ok
  let f : W → ι := fun i => A[i.val]'(by omega)
  have inj : ∀ {i j}, f i = f j → i = j := by
    intro i j hij
    have pw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
    apply Fin.ext
    by_cases lt : i.val < j.val
    · exact (pw _ _ (by omega) (by omega) lt hij).elim
    by_cases gt : j.val < i.val
    · exact (pw _ _ (by omega) (by omega) gt hij.symm).elim
    omega
  have all : ∀ a ∈ A, ∃ i, f i = a := by
    intro a ha
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨i,by omega⟩,eq⟩
  obtain ⟨p,pl,simulate⟩ := restrictRun A gs inside f inj all dual
  have supports : ∀ d : Bool, ∀ z ∈ inputs,
      ((List.finRange 7).filter (fun i => outside d (bits z i))).length =
      (if d then 4 else 3) := by decide +kernel
  have wires : ∀ i : W, i ∈ List.finRange 7 := by decide +kernel
  have nw : (List.finRange 7).Nodup := by decide +kernel
  have realize (x : Row W) (hx : X x) : ∃ u, Y u ∧ readRow dual f u = x := by
    obtain ⟨z,hz,rfl⟩ := hx
    let t := (List.finRange 7).filter (fun i => outside dual (bits z i))
    have nn : (t.map f).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne e => ne (inj e)) (nw.sublist List.filter_sublist)
    obtain ⟨u,hu,e⟩ := rich (t.map f) nn (by rw [List.length_map]; exact supports dual z hz)
      (by
        intro a ha
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        exact List.getElem_mem _)
    refine ⟨u,hu,?_⟩
    funext i
    have hit : u (f i) = true ↔ outside dual (bits z i) = true := by
      rw [e _ (List.getElem_mem _), List.mem_map]
      constructor
      · rintro ⟨j,hj,h⟩
        obtain rfl := inj h
        exact (List.mem_filter.mp hj).2
      · exact fun h => ⟨i,List.mem_filter.mpr ⟨wires i,h⟩,rfl⟩
    unfold readRow
    cases dual <;> cases a : u (f i) <;> cases b : bits z i <;> simp_all [outside]
  rw [← pl]
  apply lowerSeven
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := realize x hx
  obtain ⟨v,hv,rfl⟩ := realize y hy
  rw [simulate,simulate,ok _ hu _ hv]

theorem bound26 : Bound ι 13 6 26 := by
  have b8 : Bound ι 8 4 14 := three 8 4 11 (by decide) (base true) (base false)
  have l9 : Bound ι 9 4 16 := raiseBound 9 4 14 2 false (by decide) (by decide) b8
  have h9 : Bound ι 9 5 16 := raiseBound 9 5 14 2 true (by decide) (by decide) b8
  have b10 : Bound ι 10 5 19 := three 10 5 16 (by decide) h9 l9
  have l11 : Bound ι 11 5 21 := raiseBound 11 5 19 2 false (by decide) (by decide) b10
  have h11 : Bound ι 11 6 21 := raiseBound 11 6 19 2 true (by decide) (by decide) b10
  have b12 : Bound ι 12 6 24 := three 12 6 21 (by decide) h11 l11
  exact raiseBound 13 6 24 2 false (by decide) (by decide) b12

theorem lower26 (gs : Net (Fin 13)) (out : List (Fin 13))
    (nd : out.Nodup) (len : out.length = 6) (ok : Selects gs out) : 26 ≤ gs.length :=
  fromBound 26 bound26 gs out nd len ok

#print axioms restrictRun
#print axioms base
#print axioms lower26

end LiftSeven
