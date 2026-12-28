import GapBounds

/-!
Concrete networks from paths of the reference trees u10_4, u12_5 and
u12_6, each completed by comparing its last two varying columns.
Correctness uses the full cube for each witness. Only the actual
comparator lists appear below. No tree labels are used in these proofs.
-/

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace TenFourExample
open Packed LayerCuts

def p : N 10 := [(0,1),(0,2),(1,2),(1,3),(2,3),(3,4),(3,5),(0,3),(6,7),
  (1,6),(8,9),(4,9),(4,5),(4,6),(6,7),(2,7),(2,8),(3,6),
  (5,6),(5,8)]
def winners : List (W 10) := [6,7,8,9]

theorem shape : p.length = 20 ∧ winners.Nodup ∧ winners.length = 4 ∧
    (∀ i : W 10, (path false i p).2 ≤ 3) ∧
    (∀ i : W 10, (path true i p).2 ≤ 5) := by decide +kernel

theorem correct : Selects p winners := by
  have good : ∀ i j : W 10, i ∉ winners → j ∈ winners →
      source (eval (allBits 10) p) i j = 0 := by decide +kernel
  intro x i j hi hj h
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,lt,eq⟩ := encode x
  have member : View 10 (eval (allBits 10) p) (run p x) := by
    rw [evalView]
    exact ⟨x,⟨z,lt,by simp only [allBits,Nat.testBit_two_pow_sub_one,lt,decide_true],eq⟩,rfl⟩
  obtain ⟨w,l,on,e⟩ := member
  have a := (sourceBit (eval (allBits 10) p) i j w).mpr
    ⟨l,on,by rw [e]; exact h,by rw [e]; exact Bool.eq_false_iff.mpr bad⟩
  simp [good i j hi hj] at a

#print axioms shape
#print axioms correct
end TenFourExample

namespace TwelveFiveExample
open Packed LayerCuts

def p : N 12 := [(0,1),(0,2),(1,2),(3,4),(1,4),(5,6),(7,8),(5,7),(3,5),
  (5,9),(0,5),(6,8),(6,7),(7,9),(1,7),(2,9),(2,7),(10,11),
  (2,10),(7,11),(7,10),(6,7),(4,7),(4,5),(5,8),(5,10)]
def winners : List (W 12) := [7,8,9,10,11]

theorem shape : p.length = 26 ∧ winners.Nodup ∧ winners.length = 5 ∧
    (∀ i : W 12, (path false i p).2 ≤ 3) ∧
    (∀ i : W 12, (path true i p).2 ≤ 3) := by decide +kernel

theorem correct : Selects p winners := by
  have good : ∀ i j : W 12, i ∉ winners → j ∈ winners →
      source (eval (allBits 12) p) i j = 0 := by decide +kernel
  intro x i j hi hj h
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,lt,eq⟩ := encode x
  have member : View 12 (eval (allBits 12) p) (run p x) := by
    rw [evalView]
    exact ⟨x,⟨z,lt,by simp only [allBits,Nat.testBit_two_pow_sub_one,lt,decide_true],eq⟩,rfl⟩
  obtain ⟨w,l,on,e⟩ := member
  have a := (sourceBit (eval (allBits 12) p) i j w).mpr
    ⟨l,on,by rw [e]; exact h,by rw [e]; exact Bool.eq_false_iff.mpr bad⟩
  simp [good i j hi hj] at a

#print axioms shape
#print axioms correct
end TwelveFiveExample

namespace TwelveSixExample
open Packed LayerCuts

def p : N 12 := [(0,1),(2,3),(0,2),(1,3),(1,2),(4,5),(6,7),(4,6),(1,4),
  (4,8),(5,7),(2,7),(2,9),(5,6),(0,5),(3,6),(3,10),(3,4),
  (4,5),(2,4),(4,11),(5,9),(4,5),(5,8),(5,10),(5,11)]
def winners : List (W 12) := [6,7,8,9,10,11]

theorem shape : p.length = 26 ∧ winners.Nodup ∧ winners.length = 6 ∧
    (∀ i : W 12, (path false i p).2 ≤ 3) ∧
    (∀ i : W 12, (path true i p).2 ≤ 3) := by decide +kernel

theorem correct : Selects p winners := by
  have good : ∀ i j : W 12, i ∉ winners → j ∈ winners →
      source (eval (allBits 12) p) i j = 0 := by decide +kernel
  intro x i j hi hj h
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,lt,eq⟩ := encode x
  have member : View 12 (eval (allBits 12) p) (run p x) := by
    rw [evalView]
    exact ⟨x,⟨z,lt,by simp only [allBits,Nat.testBit_two_pow_sub_one,lt,decide_true],eq⟩,rfl⟩
  obtain ⟨w,l,on,e⟩ := member
  have a := (sourceBit (eval (allBits 12) p) i j w).mpr
    ⟨l,on,by rw [e]; exact h,by rw [e]; exact Bool.eq_false_iff.mpr bad⟩
  simp [good i j hi hj] at a

#print axioms shape
#print axioms correct
end TwelveSixExample
