import ConcreteFrontier

/-! Two successive restrictions of a suffix can be charged in sequence.
The second column must still vary after imposing the first condition.
The witness can therefore use opposite fixed bits without counting any
single gate twice. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace StageCharges
open LayerCuts Packed
open PinCuts (Marked filterRows suffixCharge prefixCharge paid constant side index)
open GapBounds (Valid Schedule)

variable {n k B : Nat} {schedule : Schedule}

theorem firstThenSecond (q : N n) (X Y Z : Family (W n))
    (xy : ∀ x, Y x → X x) (yz : ∀ x, Z x → Y x)
    (someZ : ∃ x, Z x) (i j : W n) (e f : Bool)
    (a : Marked X Y e i) (b : Marked Y Z f j) (ok : Collapses q X) :
    ∃ t : N n, Collapses t Z ∧ t.length + 2 ≤ q.length := by
  obtain ⟨x,hx⟩ := someZ
  obtain ⟨r,good,step1⟩ := suffixCharge q X Y xy ⟨x,yz x hx⟩ e [i]
    (by simp) (by simpa using a) ok
  obtain ⟨t,done,step2⟩ := suffixCharge r Y Z yz ⟨x,hx⟩ f [j]
    (by simp) (by simpa using b) good
  simp only [List.length_cons,List.length_nil] at step1 step2
  exact ⟨t,done,by omega⟩

private theorem filtered (M : Nat) (i : W n) (e : Bool) :
    View n (filterRows M i e) = Fixed (View n M) i e := by
  have spec (z : Nat) (hz : z < 2^n) :
      (filterRows M i e).testBit z = true ↔ M.testBit z = true ∧ bits n z i = e := by
    cases e <;> simp [filterRows,bits,stripeBit hz i] <;>
      cases M.testBit z <;> cases z.testBit i.val <;> decide
  funext x
  apply propext
  constructor
  · rintro ⟨z,hz,on,rfl⟩
    obtain ⟨m,v⟩ := (spec z hz).mp on
    exact ⟨⟨z,hz,m,rfl⟩,v⟩
  · rintro ⟨⟨z,hz,m,rfl⟩,v⟩
    exact ⟨z,hz,(spec z hz).mpr ⟨m,v⟩,rfl⟩

private theorem someRow {m : Nat} (h : m &&& allBits n ≠ 0) : ∃ x, View n m x := by
  obtain ⟨z,hz⟩ := Nat.exists_testBit_ne_of_ne h
  simp [allBits] at hz
  exact ⟨_,z,hz.1,hz.2,rfl⟩

private theorem fixedAt {m : Nat} {w : W n} {e : Bool}
    (h : constant m w e = true) : ∀ x, View n m x → x w = e := by
  rintro _ ⟨z,hz,on,rfl⟩
  simp only [constant,beq_iff_eq] at h
  have a := congrArg (fun r => r.testBit z) h
  cases e <;> simpa [bits,on,stripeBit hz w] using a

variable [NeZero n]

def staged (a : Schedule) (k : Nat) (p : N n) (u v : Nat) (e : Bool)
    (s t : Nat) : Bool :=
  let S := PinCuts.initial k (index n u) (index n v) (side u) (side v)
  let M := eval (inputs n k) p
  let H := filterRows M (index n s) e
  let R := paid S p
  decide (GapBounds.price a (index n u) (index n v) (side u) (side v) < R.1 + 2) &&
    (R.2 &&& allBits n != 0) && (R.2 &&& H == R.2) &&
    mixed M (index n s) && mixed H (index n t) &&
    constant R.2 (index n t) (!e)

theorem charge (cost : Valid n k B schedule) (c u v : Nat) (e : Bool) (s t : Nat)
    (check : staged schedule k (network n B c) u v e s t = true) :
    Excludes n k B c := by
  let p := network n B c
  let S := PinCuts.initial k (index n u) (index n v) (side u) (side v)
  let M := eval (inputs n k) p
  let H := filterRows M (index n s) e
  let R := paid S p
  simp only [staged,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at check
  obtain ⟨⟨⟨⟨⟨costly,nz⟩,sub⟩,m1⟩,m2⟩,fixed⟩ := check
  have low : PinCuts.BoundOn (View n S) (B-GapBounds.price schedule (index n u) (index n v) (side u) (side v)) := by
    unfold S
    by_cases eq : index n u = index n v
    · simp only [PinCuts.initial,GapBounds.price,if_pos eq,filtered]
      exact cost.single _ _
    · simp only [PinCuts.initial,GapBounds.price,if_neg eq,filtered]
      exact cost.pair _ _ _ _ eq
  intro q cap ok
  have h : Collapses q (View n M) := by
    rw [show View n M = Image p (starts n k) from evalView _ _]
    exact (suffix p q _).mp ok
  have hh : View n H = Fixed (View n M) (index n s) e := filtered _ _ _
  have drop : ∀ x, View n H x → View n M x := by
    rw [hh]
    exact fun _ m => m.1
  have a : Marked (View n M) (View n H) e (index n s) := by
    rw [hh]
    exact ⟨witnessMixed m1,fun _ w => w.2⟩
  have b : Marked (View n H) (View n R.2) (!e) (index n t) :=
    ⟨witnessMixed m2,fixedAt fixed⟩
  obtain ⟨r,good,len⟩ := firstThenSecond q _ _ _ drop
    (LastLayer.contained sub) (someRow nz) _ _ _ _ a b h
  obtain ⟨z,yes,paidLen⟩ := prefixCharge p r S good
  have base := low z yes
  change GapBounds.price schedule (index n u) (index n v) (side u) (side v) < (paid S p).1 + 2 at costly
  change (p ++ q).length ≤ B at cap
  rw [List.length_append] at cap
  omega

theorem exclude91 : LastLayer.Needed true 0x698978462445022301 :=
  charge LastLayer.validFive 0x698978462445022301 0 23 false 0 9 (by decide +kernel)

theorem exclude107 : LastLayer.Needed true 0x577989672545022301 :=
  charge LastLayer.validFive 0x577989672545022301 0 20 false 0 7 (by decide +kernel)

#print axioms firstThenSecond
#print axioms charge
#print axioms exclude91
#print axioms exclude107
end StageCharges
