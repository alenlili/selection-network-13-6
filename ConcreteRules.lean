import ThreeLayers
import LayerEmbedding

/-! Rules used to check explicit prefix obligations, including the possibility
of rejecting a prefix at one of its earlier comparisons. -/

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace LastLayer
open LayerCuts Packed PathBounds GapBounds

def fiveCost : Schedule := ⟨3,4,6,6,9⟩
def sixCost : Schedule := ⟨3,3,6,6,6⟩

theorem validFive : Valid 12 5 26 fiveCost := by
  have v := validTwelve Order10.certificate
  refine ⟨?_,?_,?_⟩
  · intro p ok
    have en : EnumW 12 := by decide +kernel
    exact Order12.activeBound _ _ p en.1 List.length_finRange (richInputs en)
      (fun i hi => (hi (en.2 i)).elim) ok
  · intro i e
    cases e
    · exact v.single i false
    · exact v.single i true
  · intro i j e f h
    cases e <;> cases f
    · exact v.pair i j false false h
    · exact v.pair i j false true h
    · exact v.pair i j true false h
    · exact v.pair i j true true h

theorem validSix : Valid 12 6 26 sixCost :=
  valid sixCost (by decide +kernel) (by decide) ThreeLayers.six
    (PinCuts.m11 Order9.certificate Order11.certificate true)
    (PinCuts.m11 Order9.certificate Order11.certificate false)
    (lift 20 (by decide +kernel : EnumW 10) (atRoot (Order10.certificate validTen)) true)
    (three 10 5 17 (by decide) (PinCuts.m9 Order9.certificate true)
      (PinCuts.m9 Order9.certificate false))
    Order10.activeBound

variable {n k B : Nat} {a : Schedule} [NeZero n]

def earlyTest (a : Schedule) (n k B : Nat) [NeZero n] (code head tail : Nat)
    (cut : PinCuts.Cut) : Bool :=
  let p := network n B head
  decide (network n B code = (p ++ [gate n cut.1]) ++ network n B tail) &&
    feeTest a k p (eval (inputs n k) p) cut

theorem early (cost : Valid n k B a) (code head tail : Nat) (cut : PinCuts.Cut)
    (checked : earlyTest a n k B code head tail cut = true) :
    Excludes n k B code := by
  intro q cap ok
  simp only [earlyTest,Bool.and_eq_true,decide_eq_true_eq] at checked
  rw [checked.1,List.append_assoc (network n B head ++ [gate n cut.1])] at ok cap
  exact feeSound cost (evalView _ _) cut checked.2 ok cap

#print axioms validFive
#print axioms validSix
#print axioms early
end LastLayer
