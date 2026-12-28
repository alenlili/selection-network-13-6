import StageSieve

/-! Replacing a whole branching step by a single inclusion proof.
A longer prefix can serve as the excluded target because it fixes an
additional mixed column. No claim is made about the next gate of the
original successful network. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace ChargeStep
open Packed LastLayer LayerCuts
open PinCuts (index side constant Marked suffixCharge)

private theorem inhabited {n m : Nat} (h : m &&& allBits n ≠ 0) : ∃ x, View n m x := by
  obtain ⟨z,hz⟩ := Nat.exists_testBit_ne_of_ne h
  simp [allBits] at hz
  exact ⟨_,z,hz.1,hz.2,rfl⟩

private theorem known {n m : Nat} {w : W n} {e : Bool}
    (h : constant m w e = true) : ∀ x, View n m x → x w = e := by
  rintro _ ⟨z,hz,on,rfl⟩
  simp only [constant,beq_iff_eq] at h
  have a := congrArg (fun r => r.testBit z) h
  cases e <;> simpa [bits,on,stripeBit hz w] using a

variable {n k B : Nat} [NeZero n] {a : GapBounds.Schedule}

def check (n k B : Nat) [NeZero n] (c d v tag : Nat) (strict : Bool) : Bool :=
  let p := network n B c
  let t := network n B d
  let M := eval (inputs n k) p
  let R := rearrange (eval (inputs n k) t) (network n n v)
  let w := index n tag
  decide (t.length + strict.toNat ≤ p.length + 1) &&
    (R &&& allBits n != 0) && (R &&& M == R) &&
    mixed M w && constant R w (side tag)

private theorem shorten (c d v tag : Nat) (strict : Bool)
    (h : check n k B c d v tag strict = true)
    (q : N n) (cap : (network n B c ++ q).length ≤ B)
    (ok : Collapses (network n B c ++ q) (starts n k)) :
    ∃ t : N n, (network n B d ++ t).length + strict.toNat ≤ B ∧
      Collapses (network n B d ++ t) (starts n k) := by
  let p := network n B c
  let g := network n B d
  let M := eval (inputs n k) p
  let R := rearrange (eval (inputs n k) g) (network n n v)
  let w := index n tag
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨len,nz⟩,sub⟩,mix⟩,fixed⟩ := h
  have yes : Collapses q (View n M) := by
    rw [show View n M = Image p (starts n k) from evalView _ _]
    exact (suffix p q _).mp ok
  have mark : Marked (View n M) (View n R) (side tag) w :=
    ⟨witnessMixed mix,known fixed⟩
  obtain ⟨r,good,save⟩ := suffixCharge q _ _ (contained sub) (inhabited nz)
    (side tag) [w] (by simp) (by simpa using mark) yes
  obtain ⟨t,lt,corr⟩ := send _ _ _ good
  rw [evalView] at corr
  refine ⟨t,?_,(suffix _ _ _).mpr corr⟩
  simp only [List.length_append,List.length_cons,List.length_nil] at cap save ⊢
  omega

theorem useChild (c d v tag : Nat)
    (h : check n k B c d v tag false = true) (prior : Excludes n k B d) :
    Excludes n k B c := by
  intro q cap ok
  obtain ⟨t,bound,done⟩ := shorten c d v tag false h q cap ok
  exact prior t bound done

theorem useBound (cost : GapBounds.Valid n k B a) (c d v tag : Nat)
    (h : check n k B c d v tag true = true) : Excludes n k B c := by
  intro q cap ok
  obtain ⟨t,bound,done⟩ := shorten c d v tag true h q cap ok
  have low := cost.basic _ done
  rw [show true.toNat = 1 by rfl] at bound
  omega

#print axioms useChild
#print axioms useBound
end ChargeStep
