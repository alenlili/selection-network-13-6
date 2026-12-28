import PinEleven

/-!
Selection on ten and twelve wires. The deletion allowances differ by
polarity and by the two fixed values. All numbers are justified from
smaller layers. The charge for the suffix is PinCuts.feeLower.
-/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace GapBounds
open Packed LayerCuts PathBounds
open PinCuts (BoundOn filterRows initial Cut paid side index Marked constant feeLower)

structure Schedule where
  low : Nat
  high : Nat
  lowLow : Nat
  opposite : Nat
  highHigh : Nat

def Schedule.one (a : Schedule) (e : Bool) := if e then a.high else a.low
def Schedule.two (a : Schedule) (e f : Bool) :=
  if e then if f then a.highHigh else a.opposite
  else if f then a.opposite else a.lowLow

structure Valid (n k B : Nat) (a : Schedule) : Prop where
  basic : BoundOn (starts n k) B
  single : ∀ (i : W n) (e : Bool),
    BoundOn (Fixed (starts n k) i e) (B - a.one e)
  pair : ∀ (i j : W n) (e f : Bool), i ≠ j →
    BoundOn (Fixed (Fixed (starts n k) i e) j f) (B - a.two e f)

variable {n k B : Nat} {a : Schedule}

private theorem applyLayer {X : Family (W n)} {A : List (W n)} {r b : Nat}
    (low : Bound (W n) A.length r b) (nd : A.Nodup) (rich : Rich X A r)
    (pad : ∀ i, i ∉ A → ¬ Varies X i) : BoundOn X b := by
  intro p ok
  obtain ⟨q,len,h⟩ := TreeSound.shortest X p.length p (Nat.le_refl _) ok
  have inside : Inside q A := by
    intro i hi
    apply TreeSound.idle X [] q h i
    rintro ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,ne⟩
    exact pad i hi ⟨x,y,hx,hy,ne⟩
  exact Nat.le_trans (low A X q nd rfl rich inside h.1) len

theorem valid (a : Schedule) (en : EnumW n) (s : 2 ≤ k ∧ k < n)
    (base : Bound (W n) n k B)
    (l : Bound (W n) (n-1) k (B-a.low)) (h : Bound (W n) (n-1) (k-1) (B-a.high))
    (ll : Bound (W n) (n-2) k (B-a.lowLow))
    (lh : Bound (W n) (n-2) (k-1) (B-a.opposite))
    (hh : Bound (W n) (n-2) (k-2) (B-a.highHigh)) :
    Valid n k B a := by
  have one (i : W n) (e : Bool) : Rich (Fixed (starts n k) i e)
      ((List.finRange n).erase i) (k-e.toNat) :=
    restrict en.1 (richInputs en) i (en.2 i) e (by cases e <;> simp <;> omega)
  have len (i : W n) : ((List.finRange n).erase i).length = n-1 := by
    rw [List.length_erase_of_mem (en.2 i),List.length_finRange]
  refine ⟨?_,?_,?_⟩
  · intro p ok
    exact base _ _ p en.1 List.length_finRange (richInputs en)
      (fun _ no => (no (en.2 _)).elim) ok
  · intro i e
    refine applyLayer ?_ (en.1.erase i) (one i e) ?_
    · rw [len]
      cases e
      · exact l
      · exact h
    · intro w hw
      have eq : w = i := Classical.byContradiction fun ne =>
        hw (en.1.mem_erase_iff.mpr ⟨ne,en.2 _⟩)
      rintro ⟨x,y,hx,hy,ne⟩
      exact ne (by rw [eq,hx.2,hy.2])
  · intro i j e f ne
    have jmem := en.1.mem_erase_iff.mpr ⟨Ne.symm ne,en.2 j⟩
    have r := restrict (en.1.erase _) (one i e) j jmem f
      (by cases e <;> cases f <;> simp <;> omega)
    refine applyLayer ?_ ((en.1.erase i).erase j) r ?_
    · rw [List.length_erase_of_mem jmem,len]
      cases e <;> cases f
      · exact ll
      · exact lh
      · exact lh
      · exact hh
    · rintro w hw ⟨x,y,hx,hy,v⟩
      by_cases a : w = i
      · exact v (by rw [a,hx.1.2,hy.1.2])
      by_cases b : w = j
      · exact v (by rw [b,hx.2,hy.2])
      exact hw ((en.1.erase i).mem_erase_iff.mpr
        ⟨b,en.1.mem_erase_iff.mpr ⟨a,en.2 w⟩⟩)

private theorem filterView (M : Nat) (i : W n) (e : Bool) :
    View n (filterRows M i e) = Fixed (View n M) i e := by
  have spec (z : Nat) (hz : z < 2^n) :
      (filterRows M i e).testBit z = true ↔ M.testBit z = true ∧ bits n z i = e := by
    cases e <;> simp [filterRows,bits,stripeBit hz i] <;> cases M.testBit z <;> cases z.testBit i.val <;> decide
  funext x
  apply propext
  constructor
  · rintro ⟨z,hz,on,rfl⟩
    obtain ⟨m,v⟩ := (spec z hz).mp on
    exact ⟨⟨z,hz,m,rfl⟩,v⟩
  · rintro ⟨⟨z,hz,m,rfl⟩,v⟩
    exact ⟨z,hz,(spec z hz).mpr ⟨m,v⟩,rfl⟩

def price (a : Schedule) (i j : W n) (e f : Bool) :=
  if i = j then a.one e else a.two e f

private theorem pinLower (cost : Valid n k B a) (i j : W n) (e f : Bool) :
    BoundOn (View n (initial k i j e f)) (B-price a i j e f) ∧
      ∀ x, View n (initial k i j e f) x → starts n k x := by
  by_cases eq : i = j
  · simp only [initial,price,if_pos eq,filterView]
    exact ⟨cost.single i e,fun _ h => h.1⟩
  · simp only [initial,price,if_neg eq,filterView]
    exact ⟨cost.pair i j e f eq,fun _ h => h.1.1⟩

private theorem notEmpty {m : Nat} (h : m &&& allBits n ≠ 0) : ∃ x, View n m x := by
  obtain ⟨z,hz⟩ := Nat.exists_testBit_ne_of_ne h
  simp [allBits] at hz
  exact ⟨_,z,hz.1,hz.2,rfl⟩

private theorem fixedColumn {m : Nat} {i : W n} {e : Bool}
    (h : constant m i e = true) : ∀ x, View n m x → x i = e := by
  rintro _ ⟨z,hz,on,rfl⟩
  simp only [constant,beq_iff_eq] at h
  have a := congrArg (fun r => r.testBit z) h
  cases e <;> simpa [bits,on,stripeBit hz i] using a

variable [NeZero n]

def feeTest (a : Schedule) (k : Nat) (p : N n) (M : Nat) (c : Cut) : Bool :=
  let i := index n c.2.1
  let j := index n c.2.2.1
  let e := side c.2.1
  let f := side c.2.2.1
  let g := gate n c.1
  let s := initial k i j e f
  let u := paid s (p ++ [g])
  let ws := c.2.2.2.2.map (index n)
  (s &&& allBits n != 0) &&
    decide (price a i j e f < u.1 + ws.length) &&
    decide ws.Nodup &&
    ws.all (fun w => mixed (push M g) w && constant u.2 w c.2.2.2.1)

theorem feeSound (cost : Valid n k B a) {p q : N n} {M : Nat}
    (matchRow : View n M = Image p (starts n k))
    (c : Cut) (test : feeTest a k p M c = true)
    (ok : Collapses ((p ++ [gate n c.1]) ++ q) (starts n k))
    (cap : ((p ++ [gate n c.1]) ++ q).length ≤ B) : False := by
  rcases c with ⟨g,d,b,v,ws⟩
  let r := p ++ [gate n g]
  let i := index n d
  let j := index n b
  let s := initial k i j (side d) (side b)
  have eq : View n (push M (gate n g)) = Image r (starts n k) := by
    funext y
    apply propext
    rw [pushView,matchRow]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,hx,by unfold r; rw [runAppend];rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨_,hx,rfl⟩,by unfold r; rw [runAppend];rfl⟩
  simp only [feeTest,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,List.all_eq_true] at test
  obtain ⟨⟨⟨non,expensive⟩,nd⟩,all⟩ := test
  obtain ⟨lb,sub⟩ := pinLower cost i j (side d) (side b)
  have m : ∀ w ∈ ws.map (index n), Marked (Image r (starts n k)) (View n (paid s r).2) v w := by
    intro w hw
    obtain ⟨u,h⟩ := all w hw
    exact ⟨by rw [← eq]; exact witnessMixed u, fixedColumn h⟩
  have bad := feeLower r q _ s _ sub (notEmpty non) lb v _ nd m ok
  change price a i j (side d) (side b) < (paid s r).1 + (ws.map (index n)).length at expensive
  change (r ++ q).length ≤ B at cap
  omega

section
omit [NeZero n]

def passMask (p : N n) (e : Bool) (c : Nat) (ws : List (W n)) : Nat :=
  ws.foldr (fun w v => let r := path e w p
                       if c ≤ r.2 then v ||| 2^r.1.val else v) 0

private theorem routeWitness (p : N n) (e : Bool) (c : Nat) (ws : List (W n))
    (i : W n) (h : (passMask p e c ws).testBit i.val = true) :
    ∃ w : W n, c ≤ (path e w p).2 ∧ (path e w p).1 = i := by
  unfold passMask at h
  induction ws with
  | nil => simp at h
  | cons w ws ih =>
    simp only [List.foldr_cons] at h
    split at h
    · rename_i le
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
      exact h.elim ih (fun a => ⟨w,le,Fin.ext a⟩)
    · exact ih h

private theorem bothWitness {M : Nat} {g : G n} {e : Bool} (h : both M g e ≠ 0) :
    ∃ x, View n M x ∧ x g.1 = e ∧ x g.2 = e := by
  obtain ⟨z,hz⟩ := Nat.exists_testBit_ne_of_ne h
  have f : z < 2^n := by
    apply Nat.lt_of_not_ge
    intro le
    cases e <;> simp [both,allBits,Nat.not_lt.mpr le] at hz
  cases e <;> simp [both,allBits,f,stripeBit f] at hz <;>
    exact ⟨_,⟨z,f,hz.1,rfl⟩,hz.2⟩

theorem over (bounds : Valid n k B a)
    {p q : N n} {M : Nat} {g : G n} (e : Bool) (exactRows : View n M = Image p (starts n k))
    (use : Useful (View n M) g)
    (fee : expensive M g (passMask p e (a.one e - 1) (List.finRange n)) e = true)
    (ok : Collapses ((p ++ [g]) ++ q) (starts n k))
    (cap : ((p ++ [g]) ++ q).length ≤ B) : False := by
  simp only [expensive,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at fee
  have charged : ∃ w : W n,
      a.one e ≤ (path e w (p ++ [g])).2 ∧
      (path e w (p ++ [g])).1 = dest e g := by
    have h (i : W n) (hit : Hit i g)
        (hh : (passMask p e (a.one e - 1) (List.finRange n)).testBit i.val = true) :
        ∃ w, a.one e ≤ (path e w (p ++ [g])).2 ∧
          (path e w (p ++ [g])).1 = dest e g := by
      obtain ⟨w,c,eq⟩ := routeWitness _ _ _ _ _ hh
      refine ⟨w,?_⟩
      simp only [PathBounds.pathJoin,eq,path,if_pos hit]
      exact ⟨by omega,trivial⟩
    exact fee.1.elim (h _ (.inl rfl)) (h _ (.inr rfl))
  obtain ⟨w,c,eq⟩ := charged
  obtain ⟨x,hx,u,v⟩ := bothWitness fee.2
  obtain ⟨y,hy,ay,byy⟩ := use true
  have ne : g.2 ≠ g.1 := fun t => by rw [t,ay] at byy; contradiction
  have image (z : Row (W n)) (hz : View n M z) :
      Image (p ++ [g]) (starts n k) (step g z) := by
    rw [exactRows] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact ⟨_,ht,by rw [runAppend]; rfl⟩
  have mixed : Varies (Image (p ++ [g]) (starts n k)) (path e w (p ++ [g])).1 := by
    refine ⟨_,_,image _ hx,image _ hy,?_⟩
    rw [eq]
    cases e <;> simp_all [step,dest]
  have h := (costCut _ _ _ _ w (B-a.one e) ok (fun r _ => bounds.single w e r)).2 mixed
  omega

end

private theorem linked (lb : Valid n k B a) {p q : N n} {M : Nat}
    (matchRow : View n M = Image p (starts n k)) (s : Bool) (l : Link)
    (h : checkLink n k B (p.length+1) M s l = true)
    (prior : s = false → Excludes n k B l.2.2)
    (ok : Collapses ((p ++ [gate n l.1]) ++ q) (starts n k))
    (cap : ((p ++ [gate n l.1]) ++ q).length ≤ B) : False := by
  simp only [checkLink,Bool.and_eq_true,beq_iff_eq] at h
  have eq : View n (push M (gate n l.1)) = Image (p ++ [gate n l.1]) (starts n k) := by
    funext y
    apply propext
    rw [pushView,matchRow]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,hx,by rw [runAppend]; rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨_,hx,rfl⟩,by rw [runAppend]; rfl⟩
  have works := (suffix _ _ _).mp ok
  rw [← eq,← h.2] at works
  obtain ⟨q',len,good⟩ := send _ _ _ works
  rw [evalView] at good
  have yes := (suffix _ _ _).mpr good
  cases s
  · apply prior rfl q' _ yes
    simp only [List.length_append,List.length_cons,List.length_nil] at cap ⊢
    have le : (network n B l.2.2).length ≤ p.length+1 := by simpa using h.1
    omega
  · have bound := lb.basic _ yes
    have lt : (network n B l.2.2).length < p.length+1 := by simpa using h.1
    simp only [List.length_append,List.length_cons,List.length_nil] at cap bound
    omega

def checkNode (a : Schedule) (n k B : Nat) [NeZero n] (pairs : List Nat) (c i : Nat)
    (links short : List Link) (cuts : List PinCuts.Cut) : Bool :=
  let p := network n B c
  let M := eval (inputs n k) p
  let low := passMask p false (a.low-1) (List.finRange n)
  let high := passMask p true (a.high-1) (List.finRange n)
  mixed M (Fin.ofNat n i) &&
    (decide (B ≤ p.length) || pairs.all (fun z =>
      covered n M low high links short z || cuts.any (fun c => c.1 == z))) &&
    links.all (checkLink n k B (p.length+1) M false) &&
    short.all (checkLink n k B (p.length+1) M true) &&
    cuts.all (feeTest a k p M)

theorem node {pairs : List Nat} (cost : Valid n k B a) (full : Complete n pairs)
    (c i : Nat) (links short : List Link) (cuts : List PinCuts.Cut)
    (h : checkNode a n k B pairs c i links short cuts = true)
    (kids : Required n k B links) : Excludes n k B c := by
  have lb := cost
  let p := network n B c
  let M := eval (inputs n k) p
  have exactRows : View n M = Image p (starts n k) := evalView _ _
  simp only [checkNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨mix,all⟩,strong⟩,weak⟩,fees⟩ := h
  have asc (a b : W n) (lt : a.val < b.val) (t : N n)
      (ok : Collapses ((p ++ [(a,b)]) ++ t) (starts n k))
      (cap : ((p ++ [(a,b)]) ++ t).length ≤ B) : False := by
    have best : ∀ r, Collapses r (starts n k) → ((p ++ [(a,b)]) ++ t).length ≤ r.length :=
      fun r good => Nat.le_trans cap (lb.basic r good)
    have u := usefulInShortest _ _ _ _ ok best
    rw [← exactRows] at u
    obtain ⟨z,hz,eq⟩ := full a b lt
    rcases all with done | all
    · change B ≤ p.length at done
      simp only [List.length_append,List.length_cons,List.length_nil] at cap
      omega
    have kept := all z hz
    simp only [covered,eq,Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true,
      beq_iff_eq] at kept
    rcases kept with ((((low | high) | bad) | ⟨l,hl,rfl⟩) | ⟨l,hl,rfl⟩) | ⟨c,hc,rfl⟩
    · exact over lb false exactRows u low ok cap
    · exact over lb true exactRows u high ok cap
    · change active M (a,b) = false at bad
      rw [activeOfUseful u] at bad
      contradiction
    · rw [← eq] at ok cap
      exact linked lb exactRows false l (strong l hl) (fun _ => requiredAt kids l hl) ok cap
    · rw [← eq] at ok cap
      exact linked lb exactRows true l (weak l hl) (by simp) ok cap
    · rw [← eq] at ok cap
      exact feeSound cost exactRows c (fees c hc) ok cap
  intro q cap ok
  change Collapses (p ++ q) (starts n k) at ok
  change (p ++ q).length ≤ B at cap
  cases q with
  | nil =>
    have v := witnessMixed mix
    rw [exactRows] at v
    obtain ⟨x,y,⟨u,hu,rfl⟩,⟨w,hw,rfl⟩,ne⟩ := v
    rw [List.append_nil] at ok
    exact ne (congrFun (ok u hu w hw) _)
  | cons g q =>
    rw [show p ++ g :: q = (p ++ [g]) ++ q by simp] at ok cap
    by_cases lt : g.1.val < g.2.val
    · exact asc _ _ lt q ok cap
    have best : ∀ r, Collapses r (starts n k) → ((p ++ [g]) ++ q).length ≤ r.length :=
      fun r good => Nat.le_trans cap (lb.basic r good)
    obtain ⟨x,_,u,v⟩ := usefulInShortest _ _ _ _ ok best true
    have ne : g.1.val ≠ g.2.val := fun e => by rw [Fin.ext e,v] at u; contradiction
    obtain ⟨q',len,works⟩ := reverseGate _ _ _ _ ok
    exact asc _ _ (by omega : g.2.val < g.1.val) q' works (by simpa [len] using cap)

def ten : Schedule := ⟨2,4,5,6,7⟩
def twelve : Schedule := ⟨2,3,5,5,8⟩

variable {ι : Type} [DecidableEq ι]

private theorem two8 : Bound ι 8 2 12 := by
  have a : Bound ι 2 1 1 := by
    apply raiseBound 2 1 0 1 false (by decide) (by decide)
    intro _ _ _ _ _ _ _ _
    exact Nat.zero_le _
  have b : Bound ι 3 2 2 := raiseBound 3 2 1 1 true (by decide) (by decide) a
  have c : Bound ι 4 2 4 := raiseBound 4 2 2 2 false (by decide) (by decide) b
  have d : Bound ι 5 2 6 := raiseBound 5 2 4 2 false (by decide) (by decide) c
  have e : Bound ι 6 2 8 := raiseBound 6 2 6 2 false (by decide) (by decide) d
  have f : Bound ι 7 2 10 := raiseBound 7 2 8 2 false (by decide) (by decide) e
  exact raiseBound 8 2 10 2 false (by decide) (by decide) f

private theorem three8 : Bound ι 8 3 13 := threeStep 8 11 (by decide) (LiftSeven.base false)
private theorem three9 : Bound ι 9 3 15 := threeStep 9 13 (by decide) three8
private theorem three10 : Bound ι 10 3 17 := threeStep 10 15 (by decide) three9
private theorem four8 : Bound ι 8 4 14 :=
  three 8 4 11 (by decide) (LiftSeven.base true) (LiftSeven.base false)
private theorem four9 : Bound ι 9 4 17 := PinCuts.m9 Order9.certificate false
private theorem five10 : Bound ι 10 5 20 :=
  three 10 5 17 (by decide) (PinCuts.m9 Order9.certificate true) four9
private theorem five11 : Bound ι 11 5 23 :=
  PinCuts.m11 Order9.certificate Order11.certificate false

theorem validTen : Valid 10 4 19 ten :=
  valid ten (by decide +kernel) (by decide)
    (raiseBound 10 4 17 2 false (by decide) (by decide) four9)
    four9 three9 four8 three8 two8

theorem stepTen (h : Valid 10 4 19 ten → Excludes 10 4 19 0) :
    Bound ι 10 4 20 :=
  Packed.lift 20 (by decide +kernel : EnumW 10) (atRoot (h validTen)) false

theorem validTwelve (c : Valid 10 4 19 ten → Excludes 10 4 19 0) :
    Valid 12 5 25 twelve :=
  valid twelve (by decide +kernel) (by decide)
    (raiseBound 12 5 23 2 false (by decide) (by decide) five11)
    five11 (raiseBound 11 4 20 2 false (by decide) (by decide) (stepTen c))
    five10 (stepTen c) three10

theorem stepTwelve (c : Valid 10 4 19 ten → Excludes 10 4 19 0)
    (d : Valid 12 5 25 twelve → Excludes 12 5 25 0) :
    Bound ι 12 5 26 :=
  Packed.lift 26 (by decide +kernel : EnumW 12) (atRoot (d (validTwelve c))) false

#print axioms valid
#print axioms over
#print axioms feeSound
#print axioms node
#print axioms validTen
#print axioms validTwelve
#print axioms stepTwelve
end GapBounds
