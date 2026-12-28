import StageSieve

/-! On the balanced layer the bitwise complement preserves the input
condition. Reversing every comparator then preserves exclusion. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace MirrorLayer
open Packed LayerCuts

def invert (x : Row (W 12)) : Row (W 12) := fun i => !(x i)
def turn (g : G 12) : G 12 := (g.2,g.1)

private theorem weightSum (p : List (W 12)) (x : Row (W 12)) :
    (p.filter (invert x)).length + (p.filter x).length = p.length := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    unfold invert at ih ⊢
    cases h : x i <;> simp [h] <;> omega

private theorem inside {x : Row (W 12)} (hx : starts 12 6 x) : starts 12 6 (invert x) := by
  have a := (inputView _ _).mp hx
  apply (inputView _ _).mpr
  have both := weightSum (List.finRange 12) x
  rw [List.length_finRange] at both
  unfold weight at a ⊢
  omega

private theorem one (g : G 12) (x : Row (W 12)) :
    step (turn g) (invert x) = invert (step g x) := by
  funext i
  by_cases b : i = g.1 <;> by_cases c : i = g.2 <;>
    simp [step,turn,invert,b,c,Bool.and_comm,Bool.or_comm] <;> simp_all

private theorem many (p : N 12) (x : Row (W 12)) :
    run (p.map turn) (invert x) = invert (run p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons g p ih => rw [List.map_cons,run,one,ih,run]

private theorem both (p : N 12) (x : Row (W 12)) :
    run (p.map turn) x = invert (run p (invert x)) := by
  have h := many p (invert x)
  rwa [show invert (invert x) = x by funext i; simp [invert]] at h

theorem mirror (c d : Nat) (h : Excludes 12 6 26 c)
    (eq : network 12 26 d = (network 12 26 c).map turn) : Excludes 12 6 26 d := by
  intro q cap ok
  rw [eq] at cap ok
  apply h (q.map turn)
  · simpa only [List.length_append,List.length_map] using cap
  intro x hx y hy
  have a := ok _ (inside hx) _ (inside hy)
  rw [runAppend,runAppend,many,many] at a
  have same := congrArg invert a
  rw [runAppend,runAppend,both,both]
  exact same

#print axioms mirror
end MirrorLayer
