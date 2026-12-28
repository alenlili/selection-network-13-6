import TwelveB4

/-! Remove the proved balanced cases from the sixty-entry list. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace JointLayer
open LayerCuts Packed LastLayer Frontier StageCharges

def removed58 : Cases := [(false,0x4668785624022301),(false,0x4668785641132301)]

theorem closed58 : Closed removed58 := by
  intro z hz
  simp only [removed58,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · exact exclude75
  · exact exclude68

def remaining58 := without remaining removed58

theorem distinct58 : remaining58.Nodup ∧ remaining58.length = 58 ∧
    (remaining58.filter (fun z => !z.1)).length = 22 ∧
    (remaining58.filter (fun z => z.1)).length = 36 := by decide +kernel

theorem necessary58 (gs : N 13) (out : List (W 13)) (nd : out.Nodup)
    (len : out.length = 6) (ok : Selects gs out) (cap : gs.length ≤ 29) :
    ∃ z ∈ remaining58, Completion z :=
  prune remaining removed58 closed58 (necessary60 gs out nd len ok cap)

theorem lower30_of_58 (h : Closed remaining58) (gs : N 13) (out : List (W 13))
    (nd : out.Nodup) (len : out.length = 6) (ok : Selects gs out) : 30 ≤ gs.length := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨z,hz,q,eq,good⟩ := necessary58 gs out nd len ok (by omega)
  exact h z hz q (Nat.le_of_eq eq) good

#print axioms closed58
#print axioms distinct58
#print axioms necessary58
#print axioms lower30_of_58
end JointLayer
