import TwelveFive
import TightExamples

/-! The three exact sizes and the costs of restricting thirteen wires.
The use of smaller lower bounds below does not depend on any profile table. -/

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace ThreeLayers
open LayerCuts Packed PathBounds GapBounds

variable {ι : Type} [DecidableEq ι]

theorem six : Bound ι 12 6 26 :=
  three 12 6 23 (by decide) (PinCuts.m11 Order9.certificate Order11.certificate true)
    (PinCuts.m11 Order9.certificate Order11.certificate false)

theorem lowerSix (gs : Net (Fin 12)) (out : List (Fin 12)) (nd : out.Nodup)
    (len : out.length = 6) (ok : Selects gs out) : 26 ≤ gs.length := by
  have h := singleton gs out nd ok
  rw [len] at h
  have rich : Rich (Layer 6) (List.finRange 12) 6 := by
    intro b hb l _
    exact ⟨fun i => decide (i ∈ b),⟨b,hb,l,by simp⟩,by simp⟩
  have en : EnumW 12 := by decide +kernel
  exact six _ _ gs en.1 List.length_finRange rich
    (fun i hi => (hi (en.2 i)).elim) h

def Exact (n k L : Nat) : Prop :=
  (∀ (gs : N n) (out : List (W n)), out.Nodup → out.length = k →
    Selects gs out → L ≤ gs.length) ∧
  ∃ (gs : N n) (out : List (W n)), out.Nodup ∧ out.length = k ∧
    Selects gs out ∧ gs.length = L

open TenFourExample in
theorem exactTenFour : Exact 10 4 20 :=
  ⟨Order10.lower20,p,winners,shape.2.1,shape.2.2.1,correct,shape.1⟩

open TwelveFiveExample in
theorem exactTwelveFive : Exact 12 5 26 :=
  ⟨Order12.lower26,p,winners,shape.2.1,shape.2.2.1,correct,shape.1⟩

open TwelveSixExample in
theorem exactTwelveSix : Exact 12 6 26 :=
  ⟨lowerSix,p,winners,shape.2.1,shape.2.2.1,correct,shape.1⟩

theorem thirteen : Bound ι 13 6 29 :=
  three 13 6 26 (by decide) six Order12.activeBound

def charges : Schedule := ⟨3,3,6,6,7⟩

theorem validThirteen : Valid 13 6 29 charges :=
  valid charges (by decide +kernel) (by decide) thirteen six Order12.activeBound
    (PinCuts.m11 Order9.certificate Order11.certificate true)
    (PinCuts.m11 Order9.certificate Order11.certificate false)
    (raiseBound 11 4 20 2 false (by decide) (by decide) Order10.activeBound)

private theorem onInputs (p : N 13) (out : List (W 13))
    (nd : out.Nodup) (len : out.length = 6) (ok : Selects p out) :
    Collapses p (starts 13 6) := by
  have all := singleton p out nd ok
  rw [len] at all
  have en : EnumW 13 := by decide +kernel
  have layer : ∀ x, starts 13 6 x → Layer 6 x := by
    intro x hx
    refine ⟨(List.finRange 13).filter x,en.1.sublist List.filter_sublist,(inputView _ _).mp hx,?_⟩
    intro i
    rw [List.mem_filter]
    exact ⟨fun h => ⟨en.2 i,h⟩,fun h => h.2⟩
  exact fun x hx y hy => all x (layer _ hx) y (layer _ hy)

private theorem remove (i : W 13) (e : Bool) : Smaller (starts 13 6) i e 26 := by
  intro r _
  cases e
  · exact validThirteen.single i false r
  · exact validThirteen.single i true r

/-- At either extreme, three comparisons exhaust the deletion allowance.
At any mixed exit of the prefix at most two have been spent. -/
theorem routeLimit (p q : N 13) (out : List (W 13)) (nd : out.Nodup)
    (len : out.length = 6) (ok : Selects (p ++ q) out) (budget : (p ++ q).length ≤ 29)
    (i : W 13) (e : Bool) :
    (path e i p).2 ≤ 3 ∧
      (Varies (Image p (starts 13 6)) (path e i p).1 → (path e i p).2 ≤ 2) := by
  obtain ⟨first,second⟩ := costCut p q _ e i 26 (onInputs _ _ nd len ok) (remove i e)
  refine ⟨by omega,?_⟩
  intro h
  have := second h
  omega

/-- Hitting the allowance forces the projected prefix to extend to a
26-comparator optimum. The removed input is the one unused wire. -/
theorem optimalProjection (p q : N 13) (out : List (W 13)) (nd : out.Nodup)
    (len : out.length = 6) (ok : Selects (p ++ q) out) (budget : (p ++ q).length ≤ 29)
    (i : W 13) (e : Bool)
    (atLimit : 3 ≤ (path e i p).2 ∨
      (3 ≤ (path e i p).2 + 1 ∧ Varies (Image p (starts 13 6)) (path e i p).1)) :
    (p ++ q).length = 29 ∧
    ∃ (a b : N 13) (t : Label (W 13)),
      (a ++ b).length = 26 ∧ a.length + (path e i p).2 = p.length ∧
      Avoids (a ++ b) i ∧ Collapses (a ++ b) (Fixed (starts 13 6) i e) ∧
      Projection p a (starts 13 6) i e t :=
  tightProjection p q _ e i 26 3 (onInputs _ _ nd len ok) (remove i e) budget atLimit

#print axioms routeLimit
#print axioms optimalProjection
#print axioms exactTenFour
#print axioms exactTwelveFive
#print axioms exactTwelveSix
#print axioms thirteen
#print axioms validThirteen
end ThreeLayers
