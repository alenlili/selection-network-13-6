import GapBounds

/-!
A concrete subproblem can be embedded with a constant wire. There is no
profile test in the rule. The entire row image must be included after
one common permutation. The selected prefix may have arbitrarily many
other comparisons appended before testing the inclusion.
-/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace LastLayer
open LayerCuts Packed
open PinCuts (filterRows constant Marked index suffixCharge)

abbrev In12 := W 12
abbrev In13 := W 13
def width (e : Bool) : Nat := if e then 5 else 6

def extend (e b : Bool) (x : Row In12) : Row In13 :=
  fun i => Fin.lastCases (n := 12) (motive := fun _ => Bool) e (fun j => outside b (x j)) i

def up (b : Bool) (g : G 12) : G 13 :=
  if b then (g.2.castSucc,g.1.castSucc) else (g.1.castSucc,g.2.castSucc)

def seed (e : Bool) := filterRows (inputs 13 6) (Fin.last 12) e

private theorem weightSum {n : Nat} (p : List (W n)) (x : Row (W n)) :
    (p.filter (fun i => !(x i))).length + (p.filter x).length = p.length := by
  induction p with
  | nil => rfl
  | cons i p ih => cases h : x i <;> simp [h] <;> omega

private theorem weightStep {n : Nat} (x : Row (W (n+1))) :
    weight x = weight (fun i : W n => x i.castSucc) + (x (Fin.last n)).toNat := by
  simp [weight,List.finRange_succ_last,List.filter_map,Function.comp_def]
  cases last : x (Fin.last n) <;> simp [last]

private theorem weightUp (e b : Bool) (ok : b = true → e = false)
    (x : Row In12) (wt : weight x = width e) : weight (extend e b x) = 6 := by
  have sum := weightSum (List.finRange 12) x
  rw [List.length_finRange] at sum
  rw [weightStep (n := 12)]
  simp only [extend,Fin.lastCases_castSucc,Fin.lastCases_last]
  unfold weight at wt ⊢
  cases e <;> cases b <;> simp [outside,width] at wt ok ⊢ <;> omega

private theorem addFilter {n : Nat} {i : W n} {M : Nat} {x : Row (W n)} {e : Bool}
    (m : View n M x) (v : x i = e) : View n (filterRows M i e) x := by
  obtain ⟨z,hz,on,rfl⟩ := m
  refine ⟨z,hz,?_,rfl⟩
  change z.testBit i.val = e at v
  cases e <;> simp [filterRows,on,stripeBit hz i,v]

private theorem seedRow (e b : Bool) (ok : b = true → e = false)
    (x : Row In12) (hx : starts 12 (width e) x) :
    View 13 (seed e) (extend e b x) :=
  addFilter ((inputView _ _).mpr (weightUp e b ok x ((inputView _ _).mp hx)))
    (by simp only [extend,Fin.lastCases_last])

private theorem upStep (e b : Bool) (g : G 12) (x : Row In12) :
    step (up b g) (extend e b x) = extend e b (step g x) := by
  funext i
  by_cases last : i = Fin.last 12
  · subst i
    have ne (j : W 12) : Fin.last 12 ≠ j.castSucc :=
      Ne.symm (Fin.ne_of_lt j.castSucc_lt_last)
    have l : Fin.last 12 ≠ (up b g).1 := by
      cases b
      · exact ne g.1
      · exact ne g.2
    have r : Fin.last 12 ≠ (up b g).2 := by
      cases b
      · exact ne g.2
      · exact ne g.1
    rw [step,if_neg l,if_neg r]
    simp only [extend,Fin.lastCases_last]
  obtain ⟨j,rfl⟩ := (Fin.exists_castSucc_eq (n := 12)).mpr last
  by_cases u : j = g.1 <;> by_cases v : j = g.2 <;> cases b <;>
    simp [step,up,extend,outside,Fin.castSucc_inj,u,v,Bool.and_comm,Bool.or_comm] <;>
    simp_all

private theorem runUp (e b : Bool) (p : N 12) (x : Row In12) :
    run (p.map (up b)) (extend e b x) = extend e b (run p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons g p ih => rw [List.map_cons,run,upStep,ih,run]

/-- Explicit remaining instances are ordinary twelve-wire prefix exclusions. -/
def Needed (e : Bool) (c : Nat) := Excludes 12 (width e) 26 c

def lifted (b : Bool) (c : Nat) : N 13 := (network 12 26 c).map (up b)

theorem padding (e b : Bool) (ok : b = true → e = false) (c : Nat)
    (prior : Needed e c) (q : N 13)
    (cap : (lifted b c ++ q).length ≤ 26)
    (works : Collapses (lifted b c ++ q) (View 13 (seed e))) : False := by
  let p := network 12 26 c
  let X : Family In13 := fun z => ∃ x, starts 12 (width e) x ∧ extend e b (run p x) = z
  have yes : Collapses q X := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have t := works _ (seedRow _ _ ok x hx) _ (seedRow _ _ ok y hy)
    rw [runAppend,runAppend,lifted,runUp,runUp] at t
    exact t
  obtain ⟨q',len,best⟩ := TreeSound.shortest X q.length q (Nat.le_refl _) yes
  let A := (List.finRange 12).map (fun i => i.castSucc)
  have en : EnumW 12 := by decide +kernel
  have inside : Inside q' A := by
    intro i hi
    have absent : i = Fin.last 12 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨j,eq⟩ := (Fin.exists_castSucc_eq (n := 12)).mpr ne
      exact hi (List.mem_map.mpr ⟨j,en.2 _,eq⟩)
    subst i
    apply TreeSound.idle X [] q' best (Fin.last 12)
    rintro ⟨_,_,⟨_,⟨x,hx,rfl⟩,rfl⟩,⟨_,⟨y,hy,rfl⟩,rfl⟩,neq⟩
    exact neq (by simp only [run,extend,Fin.lastCases_last])
  obtain ⟨v,vl,sim⟩ := restrictRun A q' inside (fun i : In12 => i.castSucc)
    (by intro i j h; exact Fin.castSucc_inj.mp h)
    (by intro i hi; obtain ⟨j,_,eq⟩ := List.mem_map.mp hi; exact ⟨j,eq⟩) b
  have back (x : Row In12) :
      readRow b (fun i : In12 => i.castSucc) (extend e b x) = x := by
    funext i
    cases b <;> simp [readRow,outside,extend]
  apply prior v
  · simp only [lifted,List.length_append,List.length_map] at cap ⊢
    omega
  · intro x hx y hy
    rw [runAppend,runAppend]
    have eq := best.1 _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have a := sim (extend e b (run p x))
    have d := sim (extend e b (run p y))
    rw [back,eq] at a
    rw [back] at d
    exact a.trans d.symm

private theorem nonempty {n m : Nat} (h : m &&& allBits n ≠ 0) : ∃ x, View n m x := by
  obtain ⟨z,hz⟩ := Nat.exists_testBit_ne_of_ne h
  simp [allBits] at hz
  exact ⟨_,z,hz.1,hz.2,rfl⟩

private theorem fixedAt {n m : Nat} {j : W n} {e : Bool}
    (h : constant m j e = true) : ∀ x, View n m x → x j = e := by
  rintro _ ⟨z,hz,on,rfl⟩
  simp only [constant,beq_iff_eq] at h
  have a := congrArg (fun r => r.testBit z) h
  cases e <;> simpa [bits,on,stripeBit hz j] using a

/-- Once the real prefix is evaluated, a padded twelve-wire image may
be smaller than that image. Only inclusion in this direction is enough. -/
theorem contained {n X Y : Nat} (h : X &&& Y = X) : ∀ q, View n X q → View n Y q := by
  rintro _ ⟨z,hz,on,rfl⟩
  have t := congrArg (fun r => r.testBit z) h
  exact ⟨z,hz,by simpa [on] using t,rfl⟩

def test (p : N 13) (e b : Bool) (c u v : Nat) (f : Bool) (ws : List Nat) : Bool :=
  let g := lifted b c ++ network 13 26 u
  let R := rearrange (eval (seed e) g) (network 13 13 v)
  let M := eval (inputs 13 6) p
  let tags := ws.map (index 13)
  (!b || !e) && (R &&& M == R) && (R &&& allBits 13 != 0) &&
    decide (g.length + 3 ≤ p.length + tags.length) && decide tags.Nodup &&
    tags.all (fun i => mixed M i && constant R i f)

theorem shadow (code : Nat) (e b : Bool) (c u v : Nat) (f : Bool) (ws : List Nat)
    (prior : Needed e c)
    (checked : test (network 13 29 code) e b c u v f ws = true) :
    Excludes 13 6 29 code := by
  intro q cap good
  let p := network 13 29 code
  let g := lifted b c ++ network 13 26 u
  let M := eval (inputs 13 6) p
  let R := rearrange (eval (seed e) g) (network 13 13 v)
  let tags := ws.map (index 13)
  simp only [test,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨dual,sub⟩,pos⟩,len⟩,nd⟩,all⟩ := checked
  have shift : b = true → e = false := by
    intro h
    simpa [h] using dual
  have yes : Collapses q (View 13 M) := by
    rw [show View 13 M = Image p (starts 13 6) from evalView _ _]
    exact (suffix p q _).mp good
  have mark : ∀ i ∈ tags, Marked (View 13 M) (View 13 R) f i := by
    intro i hi
    have t := all i hi
    exact ⟨witnessMixed t.1, fixedAt t.2⟩
  obtain ⟨r,ok,h⟩ := suffixCharge q _ _ (contained sub) (nonempty pos) f tags nd mark yes
  obtain ⟨t,lt,corr⟩ := send _ _ _ ok
  rw [evalView] at corr
  have tgood := (suffix _ _ _).mpr corr
  change Collapses ((lifted b c ++ network 13 26 u) ++ t) (View 13 (seed e)) at tgood
  rw [List.append_assoc] at tgood
  apply padding e b shift c prior _ _ tgood
  change g.length + 3 ≤ p.length + tags.length at len
  change (p ++ q).length ≤ 29 at cap
  simp only [g,List.length_append] at len cap ⊢
  omega

#print axioms padding
#print axioms contained
#print axioms shadow

end LastLayer
