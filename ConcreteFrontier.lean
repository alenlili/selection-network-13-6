import ThirteenReduction
import SmallExclusions

/-! A branch may already be excluded because it contains the full image
of an excluded twelve-wire prefix with a few more gates appended. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace Frontier
open LayerCuts Packed LastLayer

def fits (e : Bool) (c u v target : Nat) : Bool :=
  let g := network 12 26 c ++ network 12 26 u
  let p := network 12 26 target
  let R := rearrange (eval (inputs 12 (width e)) g) (network 12 12 v)
  let M := eval (inputs 12 (width e)) p
  decide (g.length ≤ p.length) && (R &&& M == R)

theorem carry (e : Bool) (c u v target : Nat) (earlier : Needed e c)
    (check : fits e c u v target = true) : Needed e target := by
  intro q cap yes
  let p := network 12 26 target
  let g := network 12 26 c ++ network 12 26 u
  let R := rearrange (eval (inputs 12 (width e)) g) (network 12 12 v)
  let M := eval (inputs 12 (width e)) p
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at check
  obtain ⟨len,sub⟩ := check
  have ok : Collapses q (View 12 M) := by
    rw [show View 12 M = Image p (starts 12 (width e)) from evalView _ _]
    exact (suffix p q _).mp yes
  have less : Collapses q (View 12 R) :=
    fun x hx y hy => ok x (contained sub x hx) y (contained sub y hy)
  obtain ⟨t,lt,corr⟩ := send _ _ _ less
  rw [evalView] at corr
  have done := (suffix _ _ _).mpr corr
  change Collapses ((network 12 26 c ++ network 12 26 u) ++ t)
    (starts 12 (width e)) at done
  rw [List.append_assoc] at done
  apply earlier _ _ done
  change g.length ≤ p.length at len
  change (p ++ q).length ≤ 26 at cap
  simp only [g,List.length_append] at len cap ⊢
  omega

#print axioms carry

structure Remaining : Prop where
  p0 : Needed false 0x201
  p2 : Needed true 0x231201
  p3 : Needed true 0x13340201
  p8 : Needed true 0x24341201
  p9 : Needed true 0x4534120201
  p10 : Needed true 0x3656341201
  p11 : Needed false 0x4541132301
  p15 : Needed true 0x5114132301
  p19 : Needed true 0x161335452301
  p22 : Needed true 0x144656341201
  p24 : Needed false 0x66335452301
  p27 : Needed false 0x611545132301
  p30 : Needed true 0x786745341201
  p31 : Needed true 0x155614132301
  p35 : Needed true 0x244656341201
  p38 : Needed true 0x16671335452301
  p45 : Needed true 0x37671335452301
  p46 : Needed true 0x78671335452301
  p47 : Needed false 0x3376735452301
  p48 : Needed false 0x6376735452301
  p49 : Needed true 0x16376735452301
  p50 : Needed true 0x98784656341201
  p51 : Needed true 0x9a785624130201
  p53 : Needed false 0x37576745132301
  p58 : Needed true 0x5566745022301
  p59 : Needed true 0x624656341201
  p61 : Needed true 0x27474656341201
  p63 : Needed true 0x3545132301
  p65 : Needed false 0xab89670335452301
  p67 : Needed false 0xab89376735452301
  p68 : Needed false 0x4668785641132301
  p75 : Needed false 0x4668785624022301
  p78 : Needed false 0xaab79896735452301
  p80 : Needed false 0x37ab79896735452301
  p81 : Needed true 0x177989671335452301
  p82 : Needed false 0x699a68785641132301
  p83 : Needed false 0x6a9a68785641132301
  p84 : Needed true 0x488a9a784656340201
  p85 : Needed false 0x597989671545132301
  p86 : Needed false 0x188915576745132301
  p88 : Needed false 0x7a7989672445022301
  p90 : Needed true 0x568978462445022301
  p91 : Needed true 0x698978462445022301
  p92 : Needed false 0x477989672445022301
  p93 : Needed false 0xa77989672545022301
  p94 : Needed true 0x477989672445022301
  p95 : Needed false 0x597989672545022301
  p96 : Needed false 0x486889672445022301
  p103 : Needed true 0x9bab89466745022301
  p104 : Needed true 0x158925576745022301
  p107 : Needed true 0x577989672545022301
  p108 : Needed true 0x9bab89576745022301
  p109 : Needed true 0x9bab89576745132301
  p110 : Needed true 0x155889576745122301
  p111 : Needed true 0x577989671545132301
  p112 : Needed true 0x35576745132301
  p114 : Needed false 0x93344868785624022301
  p116 : Needed false 0xab944868785624022301
  p120 : Needed false 0x4a9a4868785624022301
  p121 : Needed true 0x77a7989672445022301
  p122 : Needed true 0x277a7989672445022301
  p125 : Needed true 0x35397989671545132301
  p128 : Needed true 0x9bab8946672445022301

theorem supply (h : Remaining) : Pending where
  p0 := h.p0
  p1 := carry false 0x201 0x13 0x12 0x32301 h.p0 (by decide +kernel)
  p2 := h.p2
  p3 := h.p3
  p6 := carry true 0x231201 1 0x1202 0x23131201 h.p2 (by decide +kernel)
  p8 := h.p8
  p9 := h.p9
  p10 := h.p10
  p11 := h.p11
  p13 := carry true 0x13340201 0x24 0x23 0x1404341201 h.p3 (by decide +kernel)
  p14 := carry true 0x231201 0x4504 0x45342514 0x4504341201 h.p2 (by decide +kernel)
  p15 := h.p15
  p16 := carry true 0x231201 0x1504 0x341202 0x2445131201 h.p2 (by decide +kernel)
  p19 := h.p19
  p21 := carry true 0x244656341201 0 0x56452312 0x361335452301 h.p35 (by decide +kernel)
  p22 := h.p22
  p24 := h.p24
  p25 := carry false 0x4541132301 0x56 0 0x465641132301 h.p11 (by decide +kernel)
  p27 := h.p27
  p30 := h.p30
  p31 := h.p31
  p32 := carry true 0x5114132301 0x16 0x15 0x165614132301 h.p15 (by decide +kernel)
  p35 := h.p35
  p36 := carry true 0x24341201 0x56 0x5645231201 0x3645132301 h.p8 (by decide +kernel)
  p38 := h.p38
  p40 := carry true 0x144656341201 4 0 0x14465634120201 h.p22 (by decide +kernel)
  p41 := carry true 0x161335452301 0x67 0 0x17671335452301 h.p19 (by decide +kernel)
  p43 := carry true 0x244656341201 7 0x5645231201 0x36671335452301 h.p35 (by decide +kernel)
  p45 := h.p45
  p46 := h.p46
  p47 := h.p47
  p48 := h.p48
  p49 := h.p49
  p50 := h.p50
  p51 := h.p51
  p52 := carry false 0x611545132301 0x17 0x16 0x17671545132301 h.p27 (by decide +kernel)
  p53 := h.p53
  p58 := h.p58
  p59 := h.p59
  p61 := h.p61
  p62 := carry true 0x3545132301 0x13 0 0x351545132301 h.p63 (by decide +kernel)
  p63 := h.p63
  p64 := carry true 0x78671335452301 0x69 0x8979 0x6989671335452301 h.p46 (by decide +kernel)
  p65 := h.p65
  p66 := carry true 0x78671335452301 0x67 0x67574738281706 0x4878465634120201 h.p46 (by decide +kernel)
  p67 := h.p67
  p68 := h.p68
  p72 := f72
  p75 := h.p75
  p78 := h.p78
  p80 := h.p80
  p81 := h.p81
  p82 := h.p82
  p83 := h.p83
  p84 := h.p84
  p85 := h.p85
  p86 := h.p86
  p87 := carry false 0x4668785624022301 0x68 0 0x464868785624022301 h.p75 (by decide +kernel)
  p88 := h.p88
  p90 := h.p90
  p91 := h.p91
  p92 := h.p92
  p93 := h.p93
  p94 := h.p94
  p95 := h.p95
  p96 := h.p96
  p103 := h.p103
  p104 := h.p104
  p107 := h.p107
  p108 := h.p108
  p109 := h.p109
  p110 := h.p110
  p111 := h.p111
  p112 := h.p112
  p114 := h.p114
  p116 := h.p116
  p119 := f119
  p120 := h.p120
  p121 := h.p121
  p122 := h.p122
  p123 := carry false 0x477989672445022301 0x79 0 0x47497989672445022301 h.p92 (by decide +kernel)
  p125 := h.p125
  p126 := carry true 0x577989671545132301 0x37 0x7939281506 0x57597989671545132301 h.p111 (by decide +kernel)
  p127 := carry true 0x35576745132301 0x57 0x35261304 0x1337576745132301 h.p112 (by decide +kernel)
  p128 := h.p128

theorem reduced (h : Remaining) (gs : Net (Fin 13))
    (out : List (Fin 13)) (nd : out.Nodup) (len : out.length = 6)
    (ok : Selects gs out) : 30 ≤ gs.length :=
  lower30_if (supply h) gs out nd len ok

#print axioms supply
#print axioms reduced

/-- Pairs of a weight flag and a prefix code. True denotes weight five. -/
def cases12 : List (Bool × Nat) := [(false,0x201),(true,0x231201),(true,0x13340201),(true,0x24341201),(true,0x4534120201),(true,0x3656341201),(false,0x4541132301),(true,0x5114132301),(true,0x161335452301),(true,0x144656341201),(false,0x66335452301),(false,0x611545132301),(true,0x786745341201),(true,0x155614132301),(true,0x244656341201),(true,0x16671335452301),(true,0x37671335452301),(true,0x78671335452301),(false,0x3376735452301),(false,0x6376735452301),(true,0x16376735452301),(true,0x98784656341201),(true,0x9a785624130201),(false,0x37576745132301),(true,0x5566745022301),(true,0x624656341201),(true,0x27474656341201),(true,0x3545132301),(false,0xab89670335452301),(false,0xab89376735452301),(false,0x4668785641132301),(false,0x4668785624022301),(false,0xaab79896735452301),(false,0x37ab79896735452301),(true,0x177989671335452301),(false,0x699a68785641132301),(false,0x6a9a68785641132301),(true,0x488a9a784656340201),(false,0x597989671545132301),(false,0x188915576745132301),(false,0x7a7989672445022301),(true,0x568978462445022301),(true,0x698978462445022301),(false,0x477989672445022301),(false,0xa77989672545022301),(true,0x477989672445022301),(false,0x597989672545022301),(false,0x486889672445022301),(true,0x9bab89466745022301),(true,0x158925576745022301),(true,0x577989672545022301),(true,0x9bab89576745022301),(true,0x9bab89576745132301),(true,0x155889576745122301),(true,0x577989671545132301),(true,0x35576745132301),(false,0x93344868785624022301),(false,0xab944868785624022301),(false,0x4a9a4868785624022301),(true,0x77a7989672445022301),(true,0x277a7989672445022301),(true,0x35397989671545132301),(true,0x9bab8946672445022301)]

theorem distinct : cases12.Nodup ∧ cases12.length = 63 := by decide +kernel

def Completion (z : Bool × Nat) :=
  ∃ q : N 12, (network 12 26 z.2 ++ q).length = 26 ∧
    Collapses (network 12 26 z.2 ++ q) (starts 12 (width z.1))

private theorem noCompletion
    (h : ¬ ∃ z ∈ cases12, Completion z) : Remaining := by
  have atCase (e : Bool) (c : Nat) (mem : (e,c) ∈ cases12) : Needed e c := by
    intro q cap ok
    have lower : 26 ≤ (network 12 26 c ++ q).length := by
      cases e
      · exact validSix.basic _ ok
      · exact validFive.basic _ ok
    exact h ⟨(e,c),mem,q,Nat.le_antisymm cap lower,ok⟩
  exact {
    p0 := atCase false 0x201 (by decide +kernel)
    p2 := atCase true 0x231201 (by decide +kernel)
    p3 := atCase true 0x13340201 (by decide +kernel)
    p8 := atCase true 0x24341201 (by decide +kernel)
    p9 := atCase true 0x4534120201 (by decide +kernel)
    p10 := atCase true 0x3656341201 (by decide +kernel)
    p11 := atCase false 0x4541132301 (by decide +kernel)
    p15 := atCase true 0x5114132301 (by decide +kernel)
    p19 := atCase true 0x161335452301 (by decide +kernel)
    p22 := atCase true 0x144656341201 (by decide +kernel)
    p24 := atCase false 0x66335452301 (by decide +kernel)
    p27 := atCase false 0x611545132301 (by decide +kernel)
    p30 := atCase true 0x786745341201 (by decide +kernel)
    p31 := atCase true 0x155614132301 (by decide +kernel)
    p35 := atCase true 0x244656341201 (by decide +kernel)
    p38 := atCase true 0x16671335452301 (by decide +kernel)
    p45 := atCase true 0x37671335452301 (by decide +kernel)
    p46 := atCase true 0x78671335452301 (by decide +kernel)
    p47 := atCase false 0x3376735452301 (by decide +kernel)
    p48 := atCase false 0x6376735452301 (by decide +kernel)
    p49 := atCase true 0x16376735452301 (by decide +kernel)
    p50 := atCase true 0x98784656341201 (by decide +kernel)
    p51 := atCase true 0x9a785624130201 (by decide +kernel)
    p53 := atCase false 0x37576745132301 (by decide +kernel)
    p58 := atCase true 0x5566745022301 (by decide +kernel)
    p59 := atCase true 0x624656341201 (by decide +kernel)
    p61 := atCase true 0x27474656341201 (by decide +kernel)
    p63 := atCase true 0x3545132301 (by decide +kernel)
    p65 := atCase false 0xab89670335452301 (by decide +kernel)
    p67 := atCase false 0xab89376735452301 (by decide +kernel)
    p68 := atCase false 0x4668785641132301 (by decide +kernel)
    p75 := atCase false 0x4668785624022301 (by decide +kernel)
    p78 := atCase false 0xaab79896735452301 (by decide +kernel)
    p80 := atCase false 0x37ab79896735452301 (by decide +kernel)
    p81 := atCase true 0x177989671335452301 (by decide +kernel)
    p82 := atCase false 0x699a68785641132301 (by decide +kernel)
    p83 := atCase false 0x6a9a68785641132301 (by decide +kernel)
    p84 := atCase true 0x488a9a784656340201 (by decide +kernel)
    p85 := atCase false 0x597989671545132301 (by decide +kernel)
    p86 := atCase false 0x188915576745132301 (by decide +kernel)
    p88 := atCase false 0x7a7989672445022301 (by decide +kernel)
    p90 := atCase true 0x568978462445022301 (by decide +kernel)
    p91 := atCase true 0x698978462445022301 (by decide +kernel)
    p92 := atCase false 0x477989672445022301 (by decide +kernel)
    p93 := atCase false 0xa77989672545022301 (by decide +kernel)
    p94 := atCase true 0x477989672445022301 (by decide +kernel)
    p95 := atCase false 0x597989672545022301 (by decide +kernel)
    p96 := atCase false 0x486889672445022301 (by decide +kernel)
    p103 := atCase true 0x9bab89466745022301 (by decide +kernel)
    p104 := atCase true 0x158925576745022301 (by decide +kernel)
    p107 := atCase true 0x577989672545022301 (by decide +kernel)
    p108 := atCase true 0x9bab89576745022301 (by decide +kernel)
    p109 := atCase true 0x9bab89576745132301 (by decide +kernel)
    p110 := atCase true 0x155889576745122301 (by decide +kernel)
    p111 := atCase true 0x577989671545132301 (by decide +kernel)
    p112 := atCase true 0x35576745132301 (by decide +kernel)
    p114 := atCase false 0x93344868785624022301 (by decide +kernel)
    p116 := atCase false 0xab944868785624022301 (by decide +kernel)
    p120 := atCase false 0x4a9a4868785624022301 (by decide +kernel)
    p121 := atCase true 0x77a7989672445022301 (by decide +kernel)
    p122 := atCase true 0x277a7989672445022301 (by decide +kernel)
    p125 := atCase true 0x35397989671545132301 (by decide +kernel)
    p128 := atCase true 0x9bab8946672445022301 (by decide +kernel)
  }

/-- Unconditional necessary condition on every thirteen-wire solution
of length at most 29. The smaller completion has exactly 26 comparisons. -/
theorem necessary (gs : N 13) (out : List (W 13)) (nd : out.Nodup)
    (len : out.length = 6) (ok : Selects gs out) (cap : gs.length ≤ 29) :
    ∃ z ∈ cases12, Completion z := by
  apply Classical.byContradiction
  intro h
  have bad := reduced (noCompletion h) gs out nd len ok
  omega

#print axioms distinct
#print axioms necessary
end Frontier
