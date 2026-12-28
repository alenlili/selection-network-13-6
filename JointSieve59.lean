import TwelveA5

/-! Remove the proved balanced cases from the sixty-entry list. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace JointLayer
open LayerCuts Packed LastLayer Frontier StageCharges

def removed59 : Cases := [(false,0x4668785624022301)]

theorem closed59 : Closed removed59 := by
  intro z hz
  simp only [removed59,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl
  · exact exclude75

def remaining59 := without remaining removed59

theorem distinct59 : remaining59.Nodup ∧ remaining59.length = 59 ∧
    (remaining59.filter (fun z => !z.1)).length = 23 ∧
    (remaining59.filter (fun z => z.1)).length = 36 := by decide +kernel

theorem necessary59 (gs : N 13) (out : List (W 13)) (nd : out.Nodup)
    (len : out.length = 6) (ok : Selects gs out) (cap : gs.length ≤ 29) :
    ∃ z ∈ remaining59, Completion z :=
  prune remaining removed59 closed59 (necessary60 gs out nd len ok cap)

theorem lower30_of_59 (h : Closed remaining59) (gs : N 13) (out : List (W 13))
    (nd : out.Nodup) (len : out.length = 6) (ok : Selects gs out) : 30 ≤ gs.length := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨z,hz,q,eq,good⟩ := necessary59 gs out nd len ok (by omega)
  exact h z hz q (Nat.le_of_eq eq) good

#print axioms closed59
#print axioms distinct59
#print axioms necessary59
#print axioms lower30_of_59
end JointLayer
