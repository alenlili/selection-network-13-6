import StageEightySix

/-! Filtering the explicit 63-case list with three unconditional
exclusions. No assumptions on a profile table are used. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace StageCharges
open LayerCuts Packed LastLayer Frontier

abbrev Cases := List (Bool × Nat)

def Closed (l : Cases) := ∀ z ∈ l, Needed z.1 z.2

def without (l r : Cases) := l.filter (fun z => !(r.contains z))

theorem prune (l r : Cases) (h : Closed r) (w : ∃ z ∈ l, Completion z) :
    ∃ z ∈ without l r, Completion z := by
  obtain ⟨z,hz,s⟩ := w
  have no : z ∉ r := by
    intro H
    obtain ⟨q,eq,good⟩ := s
    exact h z H q (Nat.le_of_eq eq) good
  exact ⟨z,List.mem_filter.mpr ⟨hz,by simp [no]⟩,s⟩

def removed : Cases :=
  [(false,0x188915576745132301),(true,0x698978462445022301),(true,0x577989672545022301)]

theorem closed : Closed removed := by
  intro z hz
  simp only [removed,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact exclude86
  · exact exclude91
  · exact exclude107

def remaining := without cases12 removed

theorem distinct60 : remaining.Nodup ∧ remaining.length = 60 ∧
    (remaining.filter (fun z => !z.1)).length = 24 ∧
    (remaining.filter (fun z => z.1)).length = 36 := by decide +kernel

theorem necessary60 (gs : N 13) (out : List (W 13)) (nd : out.Nodup)
    (len : out.length = 6) (ok : Selects gs out) (cap : gs.length ≤ 29) :
    ∃ z ∈ remaining, Completion z :=
  prune cases12 removed closed (necessary gs out nd len ok cap)

theorem lower30_of_60 (h : Closed remaining) (gs : N 13)
    (out : List (W 13)) (nd : out.Nodup) (len : out.length = 6)
    (ok : Selects gs out) : 30 ≤ gs.length := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨z,hz,q,eq,good⟩ := necessary60 gs out nd len ok (by omega)
  exact h z hz q (Nat.le_of_eq eq) good

#print axioms closed
#print axioms distinct60
#print axioms necessary60
#print axioms lower30_of_60
end StageCharges
