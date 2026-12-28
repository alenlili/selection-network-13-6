import ConcreteRules

/-! Explicit twelve-wire cases used in the thirteen-wire implication.
The premise of each conditional theorem is written out in its statement. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace Frontier
open LastLayer Packed LayerCuts

/-- Each field excludes exactly one fixed prefix at budget 26. -/
structure Pending : Prop where
  p0 : Needed false 0x201
  p1 : Needed false 0x32301
  p2 : Needed true 0x231201
  p3 : Needed true 0x13340201
  p6 : Needed true 0x23131201
  p8 : Needed true 0x24341201
  p9 : Needed true 0x4534120201
  p10 : Needed true 0x3656341201
  p11 : Needed false 0x4541132301
  p13 : Needed true 0x1404341201
  p14 : Needed true 0x4504341201
  p15 : Needed true 0x5114132301
  p16 : Needed true 0x2445131201
  p19 : Needed true 0x161335452301
  p21 : Needed true 0x361335452301
  p22 : Needed true 0x144656341201
  p24 : Needed false 0x66335452301
  p25 : Needed false 0x465641132301
  p27 : Needed false 0x611545132301
  p30 : Needed true 0x786745341201
  p31 : Needed true 0x155614132301
  p32 : Needed true 0x165614132301
  p35 : Needed true 0x244656341201
  p36 : Needed true 0x3645132301
  p38 : Needed true 0x16671335452301
  p40 : Needed true 0x14465634120201
  p41 : Needed true 0x17671335452301
  p43 : Needed true 0x36671335452301
  p45 : Needed true 0x37671335452301
  p46 : Needed true 0x78671335452301
  p47 : Needed false 0x3376735452301
  p48 : Needed false 0x6376735452301
  p49 : Needed true 0x16376735452301
  p50 : Needed true 0x98784656341201
  p51 : Needed true 0x9a785624130201
  p52 : Needed false 0x17671545132301
  p53 : Needed false 0x37576745132301
  p58 : Needed true 0x5566745022301
  p59 : Needed true 0x624656341201
  p61 : Needed true 0x27474656341201
  p62 : Needed true 0x351545132301
  p63 : Needed true 0x3545132301
  p64 : Needed true 0x6989671335452301
  p65 : Needed false 0xab89670335452301
  p66 : Needed true 0x4878465634120201
  p67 : Needed false 0xab89376735452301
  p68 : Needed false 0x4668785641132301
  p72 : Needed false 0x8115576745132301
  p75 : Needed false 0x4668785624022301
  p78 : Needed false 0xaab79896735452301
  p80 : Needed false 0x37ab79896735452301
  p81 : Needed true 0x177989671335452301
  p82 : Needed false 0x699a68785641132301
  p83 : Needed false 0x6a9a68785641132301
  p84 : Needed true 0x488a9a784656340201
  p85 : Needed false 0x597989671545132301
  p86 : Needed false 0x188915576745132301
  p87 : Needed false 0x464868785624022301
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
  p119 : Needed false 0x46694868785624022301
  p120 : Needed false 0x4a9a4868785624022301
  p121 : Needed true 0x77a7989672445022301
  p122 : Needed true 0x277a7989672445022301
  p123 : Needed false 0x47497989672445022301
  p125 : Needed true 0x35397989671545132301
  p126 : Needed true 0x57597989671545132301
  p127 : Needed true 0x1337576745132301
  p128 : Needed true 0x9bab8946672445022301

theorem f12 : Needed false 0x5414132301 :=
  early validSix 0x5414132301 0x14132301 0 (0x54,16,18,true,[3,4]) (by decide +kernel)

theorem f20 : Needed false 0x360335452301 :=
  early validSix 0x360335452301 0x335452301 0 (0x36,18,20,true,[5,6]) (by decide +kernel)

theorem f26 : Needed false 0x455614132301 :=
  early validSix 0x455614132301 0x5614132301 0 (0x45,16,18,true,[3,5]) (by decide +kernel)

theorem f29 : Needed false 0x141545132301 :=
  early validSix 0x141545132301 0x1545132301 0 (0x14,16,18,true,[3,5]) (by decide +kernel)

theorem f42 : Needed false 0x36670335452301 :=
  early validSix 0x36670335452301 0x670335452301 0 (0x36,18,20,true,[5,6]) (by decide +kernel)

theorem f44 : Needed false 0x37670335452301 :=
  early validSix 0x37670335452301 0x670335452301 0 (0x37,18,20,true,[5,7]) (by decide +kernel)

theorem f71 : Needed false 0x4668785614132301 :=
  early validSix 0x4668785614132301 0x68785614132301 0 (0x46,16,18,true,[3,6]) (by decide +kernel)

theorem f73 : Needed false 0x8515576745132301 :=
  early validSix 0x8515576745132301 0x15576745132301 0 (0x85,16,18,true,[3,5]) (by decide +kernel)

theorem f76 : Needed false 0x8225576745022301 :=
  early validSix 0x8225576745022301 0x25576745022301 0 (0x82,0,2,false,[0,8]) (by decide +kernel)

theorem f77 : Needed false 0x2858576745022301 :=
  early validSix 0x2858576745022301 0x58576745022301 0 (0x28,20,22,true,[7,8]) (by decide +kernel)

theorem f97 : Needed false 0x288925576745022301 :=
  early validSix 0x288925576745022301 0x8925576745022301 0 (0x28,0,2,false,[0,2]) (by decide +kernel)

theorem f98 : Needed false 0x588925576745022301 :=
  early validSix 0x588925576745022301 0x8925576745022301 0 (0x58,20,22,true,[7,8]) (by decide +kernel)

theorem f106 : Needed false 0x377989670335452301 :=
  early validSix 0x377989670335452301 0x7989670335452301 0 (0x37,18,20,true,[5,7]) (by decide +kernel)

theorem f113 : Needed false 0x54497989672445022301 :=
  early validSix 0x54497989672445022301 0x497989672445022301 0 (0x54,0,2,false,[0,2]) (by decide +kernel)

theorem f115 : Needed false 0x36344868785624022301 :=
  early validSix 0x36344868785624022301 0x344868785624022301 0 (0x36,18,19,true,[4]) (by decide +kernel)

theorem f117 : Needed false 0xa9494868785624022301 :=
  early validSix 0xa9494868785624022301 0x494868785624022301 0 (0xa9,20,21,true,[9]) (by decide +kernel)

theorem f118 : Needed false 0x69494868785624022301 :=
  early validSix 0x69494868785624022301 0x494868785624022301 0 (0x69,20,21,true,[9]) (by decide +kernel)

theorem f124 : Needed false 0x37397989670335452301 :=
  early validSix 0x37397989670335452301 0x397989670335452301 0 (0x37,18,20,true,[5]) (by decide +kernel)

theorem end0 (h : Pending) : Excludes 13 6 29 0x6c8aab8926466745022301 :=
  shadow 0x6c8aab8926466745022301 false true 0x8115576745132301 0x9a 0xab9b8c67574735251303 false [8]
    h.p72 (by decide +kernel)

theorem end1 (h : Pending) : Excludes 13 6 29 0x9bbc9a78462445022301 :=
  shadow 0x9bbc9a78462445022301 false true 0x611545132301 0x9a78 0xbcab9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end2 (h : Pending) : Excludes 13 6 29 0x1c8aab6889672445022301 :=
  shadow 0x1c8aab6889672445022301 false true 0xab89376735452301 0x19 0xac8b7b6858493c2b1b0c false [0]
    h.p67 (by decide +kernel)

theorem end3 (h : Pending) : Excludes 13 6 29 0x5c8aab6889672445022301 :=
  shadow 0x5c8aab6889672445022301 false true 0xab89376735452301 0x19 0xac8c7c6b5b49382c01 false [2]
    h.p67 (by decide +kernel)

theorem end4 (h : Pending) : Excludes 13 6 29 0x8cab6889672445022301 :=
  shadow 0x8cab6889672445022301 false false 0x201 0x9a5778355634 0xab9b8c7b6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end7 (h : Pending) : Excludes 13 6 29 0xac8aab8926466745022301 :=
  shadow 0xac8aab8926466745022301 false true 0x6a9a68785641132301 0 0xab9c8948392a1b0c false [0]
    h.p83 (by decide +kernel)

theorem end9 : Excludes 13 6 29 0x67699b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67699b4b464939344a6a3a36166aacbc9a3868785614132301 0x699b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x67,4,4,false,[6]) (by decide +kernel)

theorem end10 : Excludes 13 6 29 0x26699b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26699b4b464939344a6a3a36166aacbc9a3868785614132301 0x699b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end11 : Excludes 13 6 29 0x26696b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26696b4b464939344a6a3a36166aacbc9a3868785614132301 0x696b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end12 : Excludes 13 6 29 0x67696b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67696b4b464939344a6a3a36166aacbc9a3868785614132301 0x696b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x67,4,4,false,[6]) (by decide +kernel)

theorem end13 : Excludes 13 6 29 0x676b694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676b694b493934464a6a36166aacbc9a3868785614132301 0x6b694b493934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end14 : Excludes 13 6 29 0x799b4b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x799b4b493934464a6a36166aacbc9a3868785614132301 0x9b4b493934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,true,[6]) (by decide +kernel)

theorem end15 : Excludes 13 6 29 0x799b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x799b4b464939344a6a3a36166aacbc9a3868785614132301 0x9b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end16 : Excludes 13 6 29 0x299b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x299b4b464939344a6a3a36166aacbc9a3868785614132301 0x9b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end17 : Excludes 13 6 29 0x266b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266b4b464939344a6a3a36166aacbc9a3868785614132301 0x6b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end18 : Excludes 13 6 29 0x676b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676b4b464939344a6a3a36166aacbc9a3868785614132301 0x6b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end19 : Excludes 13 6 29 0x676b4b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676b4b493934464a6a36166aacbc9a3868785614132301 0x6b4b493934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end20 (h : Pending) : Excludes 13 6 29 0x2c8aab89466745022301 :=
  shadow 0x2c8aab89466745022301 false false 0x201 0x799a78355634 0xab9b8b7b6b5b4b3b2c1b0c false [0]
    h.p0 (by decide +kernel)

theorem end21 (h : Pending) : Excludes 13 6 29 0x498aab6889672445022301 :=
  shadow 0x498aab6889672445022301 false true 0x3376735452301 0x1889 0xbc9c8a7a6c5634271205 false [6]
    h.p47 (by decide +kernel)

theorem end22 (h : Pending) : Excludes 13 6 29 0x4b8aab6889672445022301 :=
  shadow 0x4b8aab6889672445022301 false true 0x3376735452301 0x8189 0xbc7a6c5634271205 false [6]
    h.p47 (by decide +kernel)

theorem end23 : Excludes 13 6 29 0xab8aab6889672445022301 :=
  early ThreeLayers.validThirteen 0xab8aab6889672445022301 0x8aab6889672445022301 0 (0xab,6,8,false,[6,8]) (by decide +kernel)

theorem end25 : Excludes 13 6 29 0x2b8aab8926466745022301 :=
  early ThreeLayers.validThirteen 0x2b8aab8926466745022301 0x8aab8926466745022301 0 (0x2b,0,2,false,[0,2]) (by decide +kernel)

theorem end26 (h : Pending) : Excludes 13 6 29 0x5b8aab6889672445022301 :=
  shadow 0x5b8aab6889672445022301 false true 0x6376735452301 0x8189 0xbc9a78564a39281a0c false [0]
    h.p48 (by decide +kernel)

theorem end28 (h : Pending) : Excludes 13 6 29 0xacab6889672445022301 :=
  shadow 0xacab6889672445022301 false false 0x201 0x799a78355634 0xac9a897867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end29 (h : Pending) : Excludes 13 6 29 0x138aab6889672445022301 :=
  shadow 0x138aab6889672445022301 true false 0x13340201 0x799a577856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end33 : Excludes 13 6 29 0x57466939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x57466939344a6a3a36166aacbc9a3868785614132301 0x466939344a6a3a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end34 : Excludes 13 6 29 0x27464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27464939344a6a3a36166aacbc9a3868785614132301 0x464939344a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end35 : Excludes 13 6 29 0x27466939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27466939344a6a3a36166aacbc9a3868785614132301 0x466939344a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end36 : Excludes 13 6 29 0x57493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x57493934464a6a36166aacbc9a3868785614132301 0x493934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,true,[6]) (by decide +kernel)

theorem end37 : Excludes 13 6 29 0x7b69493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b69493934464a6a36166aacbc9a3868785614132301 0x69493934464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end38 : Excludes 13 6 29 0x7b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b46493936344a3a6a166aacbc9a3868785614132301 0x46493936344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end39 : Excludes 13 6 29 0x2b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b46493936344a3a6a166aacbc9a3868785614132301 0x46493936344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end41 (h : Pending) : Excludes 13 6 29 0x8c299bab89466745022301 :=
  shadow 0x8c299bab89466745022301 false false 0x201 0x311a9a57785634 0xab9b8c7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end42 (h : Pending) : Excludes 13 6 29 0x8aab892604466745022301 :=
  shadow 0x8aab892604466745022301 false true 0x37576745132301 0x8915 0xbcac9a8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end43 (h : Pending) : Excludes 13 6 29 0xac299bab8904466745022301 :=
  shadow 0xac299bab8904466745022301 false true 0x37576745132301 0x199a89 0xbcac67574737271707 false [10]
    h.p53 (by decide +kernel)

theorem end44 (h : Pending) : Excludes 13 6 29 0x88aab8926466745022301 :=
  shadow 0x88aab8926466745022301 false true 0x37576745132301 0x1889 0xbc9c8979685a4c37271707 false [4]
    h.p53 (by decide +kernel)

theorem end45 (h : Pending) : Excludes 13 6 29 0x288aab8926466745022301 :=
  shadow 0x288aab8926466745022301 false true 0x597989671545132301 0 0xbc9a8c796a5c34291a0c false [0]
    h.p85 (by decide +kernel)

theorem end48 (h : Pending) : Excludes 13 6 29 0x6c299bab89466745022301 :=
  shadow 0x6c299bab89466745022301 false true 0xa77989672545022301 0 0xbcab9b8b7867564934251b0c false [0]
    h.p93 (by decide +kernel)

theorem end49 (h : Pending) : Excludes 13 6 29 0x3aab8946672445022301 :=
  shadow 0x3aab8946672445022301 false true 0x32301 0x8946671445 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end50 : Excludes 13 6 29 0x896b9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x896b9bab892604466745022301 0x6b9bab892604466745022301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end51 : Excludes 13 6 29 0x896c6b9bab8926466745022301 :=
  early ThreeLayers.validThirteen 0x896c6b9bab8926466745022301 0x6c6b9bab8926466745022301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end52 : Excludes 13 6 29 0x899bab8926466745022301 :=
  early ThreeLayers.validThirteen 0x899bab8926466745022301 0x9bab8926466745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end53 : Excludes 13 6 29 0x896c6b9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x896c6b9bab892604466745022301 0x6c6b9bab892604466745022301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end54 : Excludes 13 6 29 0x899bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x899bab892604466745022301 0x9bab892604466745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end55 (h : Pending) : Excludes 13 6 29 0x5aab8946672445022301 :=
  shadow 0x5aab8946672445022301 false true 0x17671545132301 0x89 0xbcac7c6c5c4735251303 false [5]
    h.p52 (by decide +kernel)

theorem end56 : Excludes 13 6 29 0x896c6b9bab8946672445022301 :=
  early ThreeLayers.validThirteen 0x896c6b9bab8946672445022301 0x6c6b9bab8946672445022301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end57 : Excludes 13 6 29 0x899bab8946672445022301 :=
  early ThreeLayers.validThirteen 0x899bab8946672445022301 0x9bab8946672445022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end58 (h : Pending) : Excludes 13 6 29 0x696c6b9bab892604466745022301 :=
  shadow 0x696c6b9bab892604466745022301 false true 0x37576745132301 0x5b9bab8915 0x7c6c574737271707 false [6]
    h.p53 (by decide +kernel)

theorem end59 (h : Pending) : Excludes 13 6 29 0x8c9bab8926466745022301 :=
  shadow 0x8c9bab8926466745022301 false false 0x201 0x1a9a3757785634 0xab9b8c7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end60 (h : Pending) : Excludes 13 6 29 0xac9bab892604466745022301 :=
  shadow 0xac9bab892604466745022301 false true 0x37576745132301 0x9a8915 0xbcac67574737271707 false [10]
    h.p53 (by decide +kernel)

theorem end61 (h : Pending) : Excludes 13 6 29 0x696c6b9bab8926466745022301 :=
  shadow 0x696c6b9bab8926466745022301 false true 0x37ab79896735452301 0x3a0a 0xab9c786c564934271205 false [6]
    h.p80 (by decide +kernel)

theorem end62 (h : Pending) : Excludes 13 6 29 0x6a8aab8926466745022301 :=
  shadow 0x6a8aab8926466745022301 false false 0x486889672445022301 0 0xbcac9a8c7a6c5a4c351a0c false [0]
    h.p96 (by decide +kernel)

theorem end63 (h : Pending) : Excludes 13 6 29 0x6aab892604466745022301 :=
  shadow 0x6aab892604466745022301 false true 0x17671545132301 0x89 0xbc7c675c34251a0c false []
    h.p52 (by decide +kernel)

theorem end64 (h : Pending) : Excludes 13 6 29 0x6c299bab8904466745022301 :=
  shadow 0x6c299bab8904466745022301 false true 0xa77989672545022301 0 0xbcab9b8b7867564934251b0c false []
    h.p93 (by decide +kernel)

theorem end65 (h : Pending) : Excludes 13 6 29 0x23bc9a78144656340201 :=
  shadow 0x23bc9a78144656340201 true false 0x13340201 0x9a785624 0xac9b8c7b6c5b12 true [6]
    h.p3 (by decide +kernel)

theorem end66 : Excludes 13 6 29 0x896b9bab8926466745022301 :=
  early ThreeLayers.validThirteen 0x896b9bab8926466745022301 0x6b9bab8926466745022301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end67 : Excludes 13 6 29 0x896b9bab8946672445022301 :=
  early ThreeLayers.validThirteen 0x896b9bab8946672445022301 0x6b9bab8946672445022301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end68 (h : Pending) : Excludes 13 6 29 0xac6b9bab8946672445022301 :=
  shadow 0xac6b9bab8946672445022301 false true 0x17671545132301 0x1a9a89 0xbcac67574735251303 false [10]
    h.p52 (by decide +kernel)

theorem end69 (h : Pending) : Excludes 13 6 29 0x388946672445022301 :=
  shadow 0x388946672445022301 false true 0x32301 0x46671445 0xbcac9c8c28180c false [0]
    h.p1 (by decide +kernel)

theorem end70 (h : Pending) : Excludes 13 6 29 0x588946672445022301 :=
  shadow 0x588946672445022301 false true 0x17671545132301 0 0xbcac9c8c7c6c5c4735251303 false [5]
    h.p52 (by decide +kernel)

theorem end71 (h : Pending) : Excludes 13 6 29 0x788946672445022301 :=
  shadow 0x788946672445022301 false true 0x17671545132301 0 0xbcac9c8c7c67574735251303 false [7]
    h.p52 (by decide +kernel)

theorem end73 : Excludes 13 6 29 0x57696b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x57696b4b464939344a6a3a36166aacbc9a3868785614132301 0x696b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end74 : Excludes 13 6 29 0x27699b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27699b4b464939344a6a3a36166aacbc9a3868785614132301 0x699b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end75 : Excludes 13 6 29 0x27696b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27696b4b464939344a6a3a36166aacbc9a3868785614132301 0x696b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end76 : Excludes 13 6 29 0x576b694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x576b694b493934464a6a36166aacbc9a3868785614132301 0x6b694b493934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end80 : Excludes 13 6 29 0x27699b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27699b4b46493936344a3a6a166aacbc9a3868785614132301 0x699b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x27,16,16,true,[11]) (by decide +kernel)

theorem end83 : Excludes 13 6 29 0x276b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x276b4b46493936344a3a6a166aacbc9a3868785614132301 0x6b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end84 : Excludes 13 6 29 0x26699b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26699b4b46493936344a3a6a166aacbc9a3868785614132301 0x699b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x26,16,16,true,[11]) (by decide +kernel)

theorem end85 : Excludes 13 6 29 0x67699b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67699b4b46493936344a3a6a166aacbc9a3868785614132301 0x699b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x67,16,16,true,[11]) (by decide +kernel)

theorem end87 : Excludes 13 6 29 0x579b4b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x579b4b493934464a6a36166aacbc9a3868785614132301 0x9b4b493934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,true,[6]) (by decide +kernel)

theorem end90 : Excludes 13 6 29 0x274b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274b46493936344a3a6a166aacbc9a3868785614132301 0x4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end93 : Excludes 13 6 29 0x276b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x276b4b464939344a6a3a36166aacbc9a3868785614132301 0x6b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end95 : Excludes 13 6 29 0x574b466939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x574b466939344a6a3a36166aacbc9a3868785614132301 0x4b466939344a6a3a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end96 : Excludes 13 6 29 0x574b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x574b493934464a6a36166aacbc9a3868785614132301 0x4b493934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,true,[6]) (by decide +kernel)

theorem end97 : Excludes 13 6 29 0x7b694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b694b493934464a6a36166aacbc9a3868785614132301 0x694b493934464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end98 : Excludes 13 6 29 0x2b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4b46493936344a3a6a166aacbc9a3868785614132301 0x4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end99 : Excludes 13 6 29 0x7b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4b46493936344a3a6a166aacbc9a3868785614132301 0x4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end100 : Excludes 13 6 29 0x5769493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5769493934464a6a36166aacbc9a3868785614132301 0x69493934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end102 : Excludes 13 6 29 0x2746493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2746493936344a3a6a166aacbc9a3868785614132301 0x46493936344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end103 : Excludes 13 6 29 0x7b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b464939344a6a3a36166aacbc9a3868785614132301 0x464939344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end104 : Excludes 13 6 29 0x2b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b464939344a6a3a36166aacbc9a3868785614132301 0x464939344a6a3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end105 : Excludes 13 6 29 0x7b466939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b466939344a6a3a36166aacbc9a3868785614132301 0x466939344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end106 : Excludes 13 6 29 0x7b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b493934464a6a36166aacbc9a3868785614132301 0x493934464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[6]) (by decide +kernel)

theorem end108 : Excludes 13 6 29 0x7b693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b693936344a3a6a166aacbc9a3868785614132301 0x693936344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,true,[4]) (by decide +kernel)

theorem end109 : Excludes 13 6 29 0x2b693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b693936344a3a6a166aacbc9a3868785614132301 0x693936344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end110 (h : Pending) : Excludes 13 6 29 0x3aab6889672445022301 :=
  shadow 0x3aab6889672445022301 false true 0x32301 0x6889671445 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end111 (h : Pending) : Excludes 13 6 29 0x5aab6889672445022301 :=
  shadow 0x5aab6889672445022301 false true 0x32301 0x6889674145 0xbcac4a35241a0c false [0]
    h.p1 (by decide +kernel)

theorem end115 : Excludes 13 6 29 0x274b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274b464939344a6a3a36166aacbc9a3868785614132301 0x4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end116 : Excludes 13 6 29 0x274b466939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274b466939344a6a3a36166aacbc9a3868785614132301 0x4b466939344a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end117 (h : Pending) : Excludes 13 6 29 0x899c9bab89466745022301 :=
  shadow 0x899c9bab89466745022301 false true 0xaab79896735452301 0 0xbcab8c7867564934231205 false [8]
    h.p78 (by decide +kernel)

theorem end118 (h : Pending) : Excludes 13 6 29 0x899c9bab8904466745022301 :=
  shadow 0x899c9bab8904466745022301 false true 0xaab79896735452301 0x59 0xbcab8c7867564934231205 false [8]
    h.p78 (by decide +kernel)

theorem end119 (h : Pending) : Excludes 13 6 29 0x68aab6889672445022301 :=
  shadow 0x68aab6889672445022301 false true 0x37576745132301 0x5889 0xbc9c8a6c5a473c2c1707 false [2]
    h.p53 (by decide +kernel)

theorem end120 : Excludes 13 6 29 0x579b694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x579b694b493934464a6a36166aacbc9a3868785614132301 0x9b694b493934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end122 : Excludes 13 6 29 0x57694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x57694b493934464a6a36166aacbc9a3868785614132301 0x694b493934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end124 : Excludes 13 6 29 0x279b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x279b4b46493936344a3a6a166aacbc9a3868785614132301 0x9b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x27,16,16,true,[11]) (by decide +kernel)

theorem end125 : Excludes 13 6 29 0x576b4b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x576b4b493934464a6a36166aacbc9a3868785614132301 0x6b4b493934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end126 (h : Pending) : Excludes 13 6 29 0x89099c9bab89466745022301 :=
  shadow 0x89099c9bab89466745022301 false true 0x201 0x322b799a78355634 0xbc9c8c7a69584736251403 false [8]
    h.p0 (by decide +kernel)

theorem end127 (h : Pending) : Excludes 13 6 29 0x8a9c9bab8904466745022301 :=
  shadow 0x8a9c9bab8904466745022301 false true 0x37576745132301 0xaba989 0xbcac9a8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end128 (h : Pending) : Excludes 13 6 29 0x8a499c9bab8904466745022301 :=
  shadow 0x8a499c9bab8904466745022301 false true 0x37576745132301 0x3aaba989 0xbcac9a8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end129 (h : Pending) : Excludes 13 6 29 0x9a499c9bab8904466745022301 :=
  shadow 0x9a499c9bab8904466745022301 false true 0x37576745132301 0x399b9a89 0xbcac9c67574737271707 false [9]
    h.p53 (by decide +kernel)

theorem end130 (h : Pending) : Excludes 13 6 29 0x8a099c9bab89466745022301 :=
  shadow 0x8a099c9bab89466745022301 false true 0x201 0x322b799a78355634 0xbc9c8c7a69584736251403 false [8]
    h.p0 (by decide +kernel)

theorem end131 (h : Pending) : Excludes 13 6 29 0x8a9c9bab89466745022301 :=
  shadow 0x8a9c9bab89466745022301 false true 0x201 0x2b799a78355634 0xbc9c8c7a69584736251403 false [8]
    h.p0 (by decide +kernel)

theorem end133 (h : Pending) : Excludes 13 6 29 0x8aab8904466745022301 :=
  shadow 0x8aab8904466745022301 false true 0x37576745132301 0x89 0xbcac9a8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end134 : Excludes 13 6 29 0x799b694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x799b694b493934464a6a36166aacbc9a3868785614132301 0x9b694b493934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end135 : Excludes 13 6 29 0x299b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x299b4b46493936344a3a6a166aacbc9a3868785614132301 0x9b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x29,16,16,true,[11]) (by decide +kernel)

theorem end136 : Excludes 13 6 29 0x799b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x799b4b46493936344a3a6a166aacbc9a3868785614132301 0x9b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x79,16,16,true,[11]) (by decide +kernel)

theorem end137 (h : Pending) : Excludes 13 6 29 0x8a299bab8904466745022301 :=
  shadow 0x8a299bab8904466745022301 false true 0x37576745132301 0x1aa989 0xbcac9a8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end138 (h : Pending) : Excludes 13 6 29 0x138aab8926466745022301 :=
  shadow 0x138aab8926466745022301 false true 0x201 0x799a7815355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end139 (h : Pending) : Excludes 13 6 29 0x1c8aab8926466745022301 :=
  shadow 0x1c8aab8926466745022301 false true 0xab89376735452301 0x19 0xac9c8b574536271b0c false [0]
    h.p67 (by decide +kernel)

theorem end140 : Excludes 13 6 29 0x258aab8926466745022301 :=
  early ThreeLayers.validThirteen 0x258aab8926466745022301 0x8aab8926466745022301 0 (0x25,6,6,false,[4]) (by decide +kernel)

theorem end143 : Excludes 13 6 29 0x7a8aab6889672445022301 :=
  early ThreeLayers.validThirteen 0x7a8aab6889672445022301 0x8aab6889672445022301 0 (0x7a,8,10,false,[6,8]) (by decide +kernel)

theorem end145 (h : Pending) : Excludes 13 6 29 0x6ab6889672445022301 :=
  shadow 0x6ab6889672445022301 false true 0x37576745132301 0x89 0xbc9c8a6c5a473c2c1707 false [2]
    h.p53 (by decide +kernel)

theorem end146 (h : Pending) : Excludes 13 6 29 0x26ab6889672445022301 :=
  shadow 0x26ab6889672445022301 false true 0x37576745132301 0x89 0xbc9c8a7a6c574a3c271a0c false [0]
    h.p53 (by decide +kernel)

theorem end147 (h : Pending) : Excludes 13 6 29 0x7bbc7a7989672445022301 :=
  shadow 0x7bbc7a7989672445022301 false false 0x7a7989672445022301 0 0xbc7c false [7]
    h.p88 (by decide +kernel)

theorem end148 (h : Pending) : Excludes 13 6 29 0xbcab6889672445022301 :=
  shadow 0xbcab6889672445022301 false true 0x201 0x799a78355634 0xab9a897867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end149 (h : Pending) : Excludes 13 6 29 0x67bc7a7989672445022301 :=
  shadow 0x67bc7a7989672445022301 false true 0xab89376735452301 8 0xac896c5634271205 false [6]
    h.p67 (by decide +kernel)

theorem end150 : Excludes 13 6 29 0x674b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x674b464939344a6a3a36166aacbc9a3868785614132301 0x4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end151 (h : Pending) : Excludes 13 6 29 0x4aab6889672445022301 :=
  shadow 0x4aab6889672445022301 false true 0x17671545132301 0x89 0xbc7a6c574735251303 false [6]
    h.p52 (by decide +kernel)

theorem end152 (h : Pending) : Excludes 13 6 29 0x88aab6889672445022301 :=
  shadow 0x88aab6889672445022301 false true 0x597989671545132301 0 0xbc9c8a79685a47382c1609 false [2]
    h.p85 (by decide +kernel)

theorem end153 (h : Pending) : Excludes 13 6 29 0x288aab6889672445022301 :=
  shadow 0x288aab6889672445022301 false true 0x597989671545132301 0 0xbc7c584736291a0c false [0]
    h.p85 (by decide +kernel)

theorem end154 : Excludes 13 6 29 0x264b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264b464939344a6a3a36166aacbc9a3868785614132301 0x4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end155 : Excludes 13 6 29 0x79699b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x79699b4b46493936344a3a6a166aacbc9a3868785614132301 0x699b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x79,16,16,true,[11]) (by decide +kernel)

theorem end156 : Excludes 13 6 29 0x29699b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x29699b4b46493936344a3a6a166aacbc9a3868785614132301 0x699b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x29,16,16,true,[11]) (by decide +kernel)

theorem end157 : Excludes 13 6 29 0x679b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x679b4b464939344a6a3a36166aacbc9a3868785614132301 0x9b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end158 : Excludes 13 6 29 0x79699b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x79699b4b464939344a6a3a36166aacbc9a3868785614132301 0x699b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end159 : Excludes 13 6 29 0x29699b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x29699b4b464939344a6a3a36166aacbc9a3868785614132301 0x699b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end160 : Excludes 13 6 29 0x269b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x269b4b464939344a6a3a36166aacbc9a3868785614132301 0x9b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end161 : Excludes 13 6 29 0x7b6b694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6b694b493934464a6a36166aacbc9a3868785614132301 0x6b694b493934464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end162 : Excludes 13 6 29 0x67694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67694b493934464a6a36166aacbc9a3868785614132301 0x694b493934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end163 : Excludes 13 6 29 0x264b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264b46493936344a3a6a166aacbc9a3868785614132301 0x4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end164 : Excludes 13 6 29 0x674b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x674b46493936344a3a6a166aacbc9a3868785614132301 0x4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end166 : Excludes 13 6 29 0x7b696b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b696b4b464939344a6a3a36166aacbc9a3868785614132301 0x696b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end167 : Excludes 13 6 29 0x296b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x296b4b464939344a6a3a36166aacbc9a3868785614132301 0x6b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end168 : Excludes 13 6 29 0x679b694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x679b694b493934464a6a36166aacbc9a3868785614132301 0x9b694b493934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end169 : Excludes 13 6 29 0x679b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x679b4b46493936344a3a6a166aacbc9a3868785614132301 0x9b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x67,16,16,true,[11]) (by decide +kernel)

theorem end170 : Excludes 13 6 29 0x269b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x269b4b46493936344a3a6a166aacbc9a3868785614132301 0x9b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x26,16,16,true,[11]) (by decide +kernel)

theorem end171 : Excludes 13 6 29 0x796b4b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x796b4b493934464a6a36166aacbc9a3868785614132301 0x6b4b493934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end172 : Excludes 13 6 29 0x7b699b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b699b4b464939344a6a3a36166aacbc9a3868785614132301 0x699b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end173 : Excludes 13 6 29 0x79696b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x79696b4b464939344a6a3a36166aacbc9a3868785614132301 0x696b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end174 : Excludes 13 6 29 0x796b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x796b4b464939344a6a3a36166aacbc9a3868785614132301 0x6b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end176 : Excludes 13 6 29 0x7b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4b464939344a6a3a36166aacbc9a3868785614132301 0x4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end177 : Excludes 13 6 29 0x2b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4b464939344a6a3a36166aacbc9a3868785614132301 0x4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end178 : Excludes 13 6 29 0x7b4b466939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4b466939344a6a3a36166aacbc9a3868785614132301 0x4b466939344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end179 : Excludes 13 6 29 0x7b4b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4b493934464a6a36166aacbc9a3868785614132301 0x4b493934464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[6]) (by decide +kernel)

theorem end180 : Excludes 13 6 29 0x9b233603344a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b233603344a6a3a36166a3cacbc9a3868785614132301 0x233603344a6a3a36166a3cacbc9a3868785614132301 0 (0x9b,0,0,false,[]) (by decide +kernel)

theorem end182 : Excludes 13 6 29 0x796b694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x796b694b493934464a6a36166aacbc9a3868785614132301 0x6b694b493934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end183 : Excludes 13 6 29 0x796b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x796b4b46493936344a3a6a166aacbc9a3868785614132301 0x6b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end184 : Excludes 13 6 29 0x296b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x296b4b46493936344a3a6a166aacbc9a3868785614132301 0x6b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end185 : Excludes 13 6 29 0x679b4b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x679b4b493934464a6a36166aacbc9a3868785614132301 0x9b4b493934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end188 : Excludes 13 6 29 0x2446493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2446493936344a3a6a166aacbc9a3868785614132301 0x46493936344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end189 : Excludes 13 6 29 0x4769493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4769493934464a6a36166aacbc9a3868785614132301 0x69493934464a6a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end190 : Excludes 13 6 29 0x4746493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4746493936344a3a6a166aacbc9a3868785614132301 0x46493936344a3a6a166aacbc9a3868785614132301 0 (0x47,4,4,false,[4]) (by decide +kernel)

theorem end192 : Excludes 13 6 29 0x7b6b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6b4b46493936344a3a6a166aacbc9a3868785614132301 0x6b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end193 : Excludes 13 6 29 0x24464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24464939344a6a3a36166aacbc9a3868785614132301 0x464939344a6a3a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end194 : Excludes 13 6 29 0x47464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47464939344a6a3a36166aacbc9a3868785614132301 0x464939344a6a3a36166aacbc9a3868785614132301 0 (0x47,4,4,false,[4]) (by decide +kernel)

theorem end195 : Excludes 13 6 29 0x2b6b4b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6b4b46493936344a3a6a166aacbc9a3868785614132301 0x6b4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end197 : Excludes 13 6 29 0x479c69493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x479c69493934464a6a36166aacbc9a3868785614132301 0x9c69493934464a6a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end198 : Excludes 13 6 29 0x7b9b4b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b9b4b493934464a6a36166aacbc9a3868785614132301 0x9b4b493934464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[6]) (by decide +kernel)

theorem end199 : Excludes 13 6 29 0x794b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x794b493934464a6a36166aacbc9a3868785614132301 0x4b493934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,true,[6]) (by decide +kernel)

theorem end202 : Excludes 13 6 29 0x294b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x294b464939344a6a3a36166aacbc9a3868785614132301 0x4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end203 : Excludes 13 6 29 0x24466939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24466939344a6a3a36166aacbc9a3868785614132301 0x466939344a6a3a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end204 : Excludes 13 6 29 0x47466939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47466939344a6a3a36166aacbc9a3868785614132301 0x466939344a6a3a36166aacbc9a3868785614132301 0 (0x47,4,4,false,[4]) (by decide +kernel)

theorem end205 : Excludes 13 6 29 0x47493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47493934464a6a36166aacbc9a3868785614132301 0x493934464a6a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[6]) (by decide +kernel)

theorem end206 : Excludes 13 6 29 0x7b6b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6b4b464939344a6a3a36166aacbc9a3868785614132301 0x6b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end208 : Excludes 13 6 29 0x794b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x794b464939344a6a3a36166aacbc9a3868785614132301 0x4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end209 : Excludes 13 6 29 0x674b466939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x674b466939344a6a3a36166aacbc9a3868785614132301 0x4b466939344a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end210 : Excludes 13 6 29 0x794b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x794b46493936344a3a6a166aacbc9a3868785614132301 0x4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end211 : Excludes 13 6 29 0x294b46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x294b46493936344a3a6a166aacbc9a3868785614132301 0x4b46493936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end212 : Excludes 13 6 29 0x674b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x674b493934464a6a36166aacbc9a3868785614132301 0x4b493934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end213 : Excludes 13 6 29 0x7b9b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b9b4b464939344a6a3a36166aacbc9a3868785614132301 0x9b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end214 : Excludes 13 6 29 0x2b6b4b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6b4b464939344a6a3a36166aacbc9a3868785614132301 0x6b4b464939344a6a3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end217 : Excludes 13 6 29 0x79694b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x79694b493934464a6a36166aacbc9a3868785614132301 0x694b493934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end220 : Excludes 13 6 29 0x7b6b4b493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6b4b493934464a6a36166aacbc9a3868785614132301 0x6b4b493934464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end224 : Excludes 13 6 29 0x249c46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x249c46493936344a3a6a166aacbc9a3868785614132301 0x9c46493936344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end226 : Excludes 13 6 29 0x67693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67693936344a3a6a166aacbc9a3868785614132301 0x693936344a3a6a166aacbc9a3868785614132301 0 (0x67,20,20,true,[4]) (by decide +kernel)

theorem end227 : Excludes 13 6 29 0x6b693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b693936344a3a6a166aacbc9a3868785614132301 0x693936344a3a6a166aacbc9a3868785614132301 0 (0x6b,16,16,false,[6]) (by decide +kernel)

theorem end229 (h : Pending) : Excludes 13 6 29 0x138aab89466745022301 :=
  shadow 0x138aab89466745022301 false true 0x201 0x799a78355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end230 (h : Pending) : Excludes 13 6 29 0x8c89466745022301 :=
  shadow 0x8c89466745022301 false false 0x201 0x57785634 0x8c786756453423190c false [0]
    h.p0 (by decide +kernel)

theorem end231 (h : Pending) : Excludes 13 6 29 0x8a8904466745022301 :=
  shadow 0x8a8904466745022301 false true 0x37576745132301 0 0xbcac9c8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end232 (h : Pending) : Excludes 13 6 29 0x8a9bab8904466745022301 :=
  shadow 0x8a9bab8904466745022301 false true 0x37576745132301 0xa989 0xbcac9a8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end234 : Excludes 13 6 29 0x14ab6889672445022301 :=
  early ThreeLayers.validThirteen 0x14ab6889672445022301 0xab6889672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end235 (h : Pending) : Excludes 13 6 29 0x67bc077a7989672445022301 :=
  shadow 0x67bc077a7989672445022301 false true 0x32301 0xab436889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end236 : Excludes 13 6 29 0x9a8aab89466745022301 :=
  early ThreeLayers.validThirteen 0x9a8aab89466745022301 0x8aab89466745022301 0 (0x9a,10,10,false,[8]) (by decide +kernel)

theorem end237 (h : Pending) : Excludes 13 6 29 0x1c8aab89466745022301 :=
  shadow 0x1c8aab89466745022301 false true 0x201 0x799a78355634 0xab9b8b7b6b5b4b3b120c false [0]
    h.p0 (by decide +kernel)

theorem end238 (h : Pending) : Excludes 13 6 29 0x8cab89466745022301 :=
  shadow 0x8cab89466745022301 false false 0x201 0x9a57785634 0xab9b8c7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end239 (h : Pending) : Excludes 13 6 29 0xacab8904466745022301 :=
  shadow 0xacab8904466745022301 false true 0x37576745132301 0x89 0xbcac67574737271707 false [10]
    h.p53 (by decide +kernel)

theorem end240 (h : Pending) : Excludes 13 6 29 0x7bbc277a7989672445022301 :=
  shadow 0x7bbc277a7989672445022301 false false 0x7a7989672445022301 0x27 0xbc7c false [7]
    h.p88 (by decide +kernel)

theorem end241 (h : Pending) : Excludes 13 6 29 0x699c9bab89466745022301 :=
  shadow 0x699c9bab89466745022301 false true 0x4668785624022301 0x9a 0xbc9b8b483a291b0c false [0]
    h.p75 (by decide +kernel)

theorem end242 (h : Pending) : Excludes 13 6 29 0x6bbc077a7989672445022301 :=
  shadow 0x6bbc077a7989672445022301 false false 0x7a7989672445022301 7 0xbc6c false [6]
    h.p88 (by decide +kernel)

theorem end243 (h : Pending) : Excludes 13 6 29 0x7bbc077a7989672445022301 :=
  shadow 0x7bbc077a7989672445022301 false false 0x7a7989672445022301 7 0xbc7c false [7]
    h.p88 (by decide +kernel)

theorem end244 (h : Pending) : Excludes 13 6 29 0x29099c9bab89466745022301 :=
  shadow 0x29099c9bab89466745022301 false true 0x464868785624022301 0x9a 0x9c8b7a695b4c37261508 false [4]
    h.p87 (by decide +kernel)

theorem end245 (h : Pending) : Excludes 13 6 29 0x67bc277a7989672445022301 :=
  shadow 0x67bc277a7989672445022301 false true 0x32301 0xab636889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end246 (h : Pending) : Excludes 13 6 29 0x6bbc277a7989672445022301 :=
  shadow 0x6bbc277a7989672445022301 false false 0x7a7989672445022301 0x27 0xbc6c false [6]
    h.p88 (by decide +kernel)

theorem end247 (h : Pending) : Excludes 13 6 29 0x68bc7a7989672445022301 :=
  shadow 0x68bc7a7989672445022301 false true 0x32301 0xab6889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end248 (h : Pending) : Excludes 13 6 29 0x68bc277a7989672445022301 :=
  shadow 0x68bc277a7989672445022301 false true 0x32301 0xab636889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end249 (h : Pending) : Excludes 13 6 29 0x68bc077a7989672445022301 :=
  shadow 0x68bc077a7989672445022301 false true 0x32301 0xab436889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end251 (h : Pending) : Excludes 13 6 29 0x699c9bab8904466745022301 :=
  shadow 0x699c9bab8904466745022301 false true 0x4668785624022301 0x9a 0xbc9b8b483a291b0c false []
    h.p75 (by decide +kernel)

theorem end253 (h : Pending) : Excludes 13 6 29 0x6aab5889576745022301 :=
  shadow 0x6aab5889576745022301 false true 0x201 0x9a2778355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end254 : Excludes 13 6 29 0x2a299bab89466745022301 :=
  early ThreeLayers.validThirteen 0x2a299bab89466745022301 0x299bab89466745022301 0 (0x2a,0,2,false,[0,2]) (by decide +kernel)

theorem end255 : Excludes 13 6 29 0x2a299bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x2a299bab8904466745022301 0x299bab8904466745022301 0 (0x2a,0,2,false,[2]) (by decide +kernel)

theorem end256 (h : Pending) : Excludes 13 6 29 0x68277a7989672445022301 :=
  shadow 0x68277a7989672445022301 false true 0x32301 0x636889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end257 : Excludes 13 6 29 0xab7aab7989672445022301 :=
  shadow 0xab7aab7989672445022301 false false 0x141545132301 0x688967 0xbcac9a8c7a6c594837261a0c false [0]
    f29 (by decide +kernel)

theorem end258 (h : Pending) : Excludes 13 6 29 0x677bab7989672445022301 :=
  shadow 0x677bab7989672445022301 true false 0x23131201 0x6889466745 0xbc9c8a7969594837261504 true [9]
    h.p6 (by decide +kernel)

theorem end259 (h : Pending) : Excludes 13 6 29 0x2a9c9bab8904466745022301 :=
  shadow 0x2a9c9bab8904466745022301 false true 0x6376735452301 0x6a89 0xbcab8979685b453427120c false []
    h.p48 (by decide +kernel)

theorem end260 (h : Pending) : Excludes 13 6 29 0x68277bab7989672445022301 :=
  shadow 0x68277bab7989672445022301 false true 0x201 0x522a9a5778355634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end261 (h : Pending) : Excludes 13 6 29 0x6a277bab7989672445022301 :=
  shadow 0x6a277bab7989672445022301 false false 0x7a7989672445022301 0x27 0xbcac6c false [6]
    h.p88 (by decide +kernel)

theorem end262 (h : Pending) : Excludes 13 6 29 0x67277bab7989672445022301 :=
  shadow 0x67277bab7989672445022301 false true 0x201 0x522a9a5778355634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end263 : Excludes 13 6 29 0x7a277bab7989672445022301 :=
  shadow 0x7a277bab7989672445022301 false true 0x54497989672445022301 0 0xbc9c8a6a584736291a0c false [0]
    f113 (by decide +kernel)

theorem end264 (h : Pending) : Excludes 13 6 29 0x687bab7989672445022301 :=
  shadow 0x687bab7989672445022301 false true 0x201 0x2a9a5778355634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end265 (h : Pending) : Excludes 13 6 29 0x68077bab7989672445022301 :=
  shadow 0x68077bab7989672445022301 false true 0x201 0x322a9a5778355634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end266 (h : Pending) : Excludes 13 6 29 0x7c7bab7989672445022301 :=
  shadow 0x7c7bab7989672445022301 false false 0x611545132301 0x799a78 0xbcac9c8c7c6c5a4938271b0c false [0]
    h.p27 (by decide +kernel)

theorem end267 (h : Pending) : Excludes 13 6 29 0x67077bab7989672445022301 :=
  shadow 0x67077bab7989672445022301 false true 0x201 0x322a9a5778355634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end268 : Excludes 13 6 29 0x7a077bab7989672445022301 :=
  shadow 0x7a077bab7989672445022301 false true 0x54497989672445022301 0 0xbc5a47382c1609 false [2]
    f113 (by decide +kernel)

theorem end269 : Excludes 13 6 29 0x67ab7989672445022301 :=
  early ThreeLayers.validThirteen 0x67ab7989672445022301 0xab7989672445022301 0 (0x67,24,24,true,[9]) (by decide +kernel)

theorem end270 : Excludes 13 6 29 0x7b9c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b9c49693936344a3a6a166aacbc9a3868785614132301 0x9c49693936344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end271 : Excludes 13 6 29 0x27693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27693936344a3a6a166aacbc9a3868785614132301 0x693936344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end272 : Excludes 13 6 29 0x244939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x244939344a6a3a36166aacbc9a3868785614132301 0x4939344a6a3a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end273 : Excludes 13 6 29 0x9b4604464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b4604464a8a688c6a166aacbc9a68785614132301 0x4604464a8a688c6a166aacbc9a68785614132301 0 (0x9b,0,0,false,[]) (by decide +kernel)

theorem end275 : Excludes 13 6 29 0x2b4604464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b4604464a8a688c6a166aacbc9a68785614132301 0x4604464a8a688c6a166aacbc9a68785614132301 0 (0x2b,0,0,false,[]) (by decide +kernel)

theorem end276 : Excludes 13 6 29 0x2b6939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6939344a6a3a36166aacbc9a3868785614132301 0x6939344a6a3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end277 : Excludes 13 6 29 0x2b4939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4939344a6a3a36166aacbc9a3868785614132301 0x4939344a6a3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end278 : Excludes 13 6 29 0x474939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x474939344a6a3a36166aacbc9a3868785614132301 0x4939344a6a3a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end281 : Excludes 13 6 29 0x266939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266939344a6a3a36166aacbc9a3868785614132301 0x6939344a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end282 : Excludes 13 6 29 0x676939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676939344a6a3a36166aacbc9a3868785614132301 0x6939344a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,true,[4]) (by decide +kernel)

theorem end283 : Excludes 13 6 29 0x4b4804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b4804464a8a688c6a166aacbc9a68785614132301 0x4804464a8a688c6a166aacbc9a68785614132301 0 (0x4b,0,0,false,[]) (by decide +kernel)

theorem end286 (h : Pending) : Excludes 13 6 29 0x79ab6889672445022301 :=
  shadow 0x79ab6889672445022301 false true 0x201 0x9a5778355634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end287 (h : Pending) : Excludes 13 6 29 0x358aab89466745022301 :=
  shadow 0x358aab89466745022301 false true 0x201 0x799a78155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end288 (h : Pending) : Excludes 13 6 29 0x13ab6889672445022301 :=
  shadow 0x13ab6889672445022301 true false 0x13340201 0x9a577856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end289 (h : Pending) : Excludes 13 6 29 0x68077a7989672445022301 :=
  shadow 0x68077a7989672445022301 false true 0x32301 0x436889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end290 (h : Pending) : Excludes 13 6 29 0x687a7989672445022301 :=
  shadow 0x687a7989672445022301 false true 0x32301 0x6889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end291 : Excludes 13 6 29 0x899bab89466745022301 :=
  early ThreeLayers.validThirteen 0x899bab89466745022301 0x9bab89466745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end292 : Excludes 13 6 29 0x899bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x899bab8904466745022301 0x9bab8904466745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end293 (h : Pending) : Excludes 13 6 29 0x8c9bab89466745022301 :=
  shadow 0x8c9bab89466745022301 false false 0x201 0x1a9a57785634 0xab9b8c7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end294 (h : Pending) : Excludes 13 6 29 0xac9bab8904466745022301 :=
  shadow 0xac9bab8904466745022301 false true 0x37576745132301 0x9a89 0xbcac67574737271707 false [10]
    h.p53 (by decide +kernel)

theorem end295 (h : Pending) : Excludes 13 6 29 0x3cab6889672445022301 :=
  shadow 0x3cab6889672445022301 true false 0x13340201 0x9a577856 0xab9b8b7b6b5b4b3b12 true [12]
    h.p3 (by decide +kernel)

theorem end296 (h : Pending) : Excludes 13 6 29 0x38ab6889672445022301 :=
  shadow 0x38ab6889672445022301 true false 0x13340201 0x9a577856 0xbcac9c8c6757473712 true [8]
    h.p3 (by decide +kernel)

theorem end297 (h : Pending) : Excludes 13 6 29 0x6a7bab7989672445022301 :=
  shadow 0x6a7bab7989672445022301 false false 0x7a7989672445022301 0 0xbcac6c false [6]
    h.p88 (by decide +kernel)

theorem end298 (h : Pending) : Excludes 13 6 29 0x6a077bab7989672445022301 :=
  shadow 0x6a077bab7989672445022301 false false 0x7a7989672445022301 7 0xbcac6c false [6]
    h.p88 (by decide +kernel)

theorem end299 (h : Pending) : Excludes 13 6 29 0x9bab6889672445022301 :=
  shadow 0x9bab6889672445022301 false true 0x201 0x9a5778355634 0xbc897a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end300 (h : Pending) : Excludes 13 6 29 0x69499c9bab8904466745022301 :=
  shadow 0x69499c9bab8904466745022301 false true 0x464868785624022301 0x9a 0xbc9b8b483a291b0c false []
    h.p87 (by decide +kernel)

theorem end301 (h : Pending) : Excludes 13 6 29 0x2a499c9bab8904466745022301 :=
  shadow 0x2a499c9bab8904466745022301 false true 0x6376735452301 0x566a89 0xbcab8979685b453427120c false []
    h.p48 (by decide +kernel)

theorem end302 (h : Pending) : Excludes 13 6 29 0x2a099c9bab89466745022301 :=
  shadow 0x2a099c9bab89466745022301 false true 0x6376735452301 0x566a89 0xac8979685b4c34271205 false [4]
    h.p48 (by decide +kernel)

theorem end303 (h : Pending) : Excludes 13 6 29 0x2cab89466745022301 :=
  shadow 0x2cab89466745022301 false false 0x201 0x9a78355634 0xab9b8b7b6b5b4b3b2c1b0c false [0]
    h.p0 (by decide +kernel)

theorem end304 (h : Pending) : Excludes 13 6 29 0x2cab8904466745022301 :=
  shadow 0x2cab8904466745022301 false false 0x201 0x9a78355634 0xab9b8b7b6b5b4b3b2c1b0c false []
    h.p0 (by decide +kernel)

theorem end305 (h : Pending) : Excludes 13 6 29 0x69099c9bab89466745022301 :=
  shadow 0x69099c9bab89466745022301 false true 0x4668785624022301 0x9a 0xbc9b8b483a291b0c false []
    h.p75 (by decide +kernel)

theorem end306 (h : Pending) : Excludes 13 6 29 0x68099c9bab89466745022301 :=
  shadow 0x68099c9bab89466745022301 false true 0x6376735452301 0x6a89 0xbcab897867584539281b0c false []
    h.p48 (by decide +kernel)

theorem end307 (h : Pending) : Excludes 13 6 29 0x2a9c9bab89466745022301 :=
  shadow 0x2a9c9bab89466745022301 false true 0x6376735452301 0x6a89 0xac8979685b4c34271205 false [4]
    h.p48 (by decide +kernel)

theorem end308 (h : Pending) : Excludes 13 6 29 0x5cab6889672445022301 :=
  shadow 0x5cab6889672445022301 false true 0x201 0x9a5778563134 0xab9b8b7b6b5b4b34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end309 (h : Pending) : Excludes 13 6 29 0x58ab6889672445022301 :=
  shadow 0x58ab6889672445022301 false true 0x32301 0x8961466745 0xbc9c8a7a6c574537261504 false [6]
    h.p1 (by decide +kernel)

theorem end311 (h : Pending) : Excludes 13 6 29 0x26499c9bab8904466745022301 :=
  shadow 0x26499c9bab8904466745022301 false false 0x7a7989672445022301 7 0xac9b8c7b6c5b4c351b0c false []
    h.p88 (by decide +kernel)

theorem end312 : Excludes 13 6 29 0x4aab892604466745022301 :=
  early ThreeLayers.validThirteen 0x4aab892604466745022301 0xab892604466745022301 0 (0x4a,0,4,false,[4]) (by decide +kernel)

theorem end313 (h : Pending) : Excludes 13 6 29 0x3aab8926466745022301 :=
  shadow 0x3aab8926466745022301 false true 0x32301 0x8916466745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end314 (h : Pending) : Excludes 13 6 29 0x2bc9a785614132301 :=
  shadow 0x2bc9a785614132301 false true 0x201 0xab89674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end315 (h : Pending) : Excludes 13 6 29 0x12bc9a785624130201 :=
  shadow 0x12bc9a785624130201 false false 0x201 0xab89674523 0xbcac9c8c7c6c5c4c3c1c false [1]
    h.p0 (by decide +kernel)

theorem end319 (h : Pending) : Excludes 13 6 29 0xacab5889576745022301 :=
  shadow 0xacab5889576745022301 false false 0x201 0x699a68785634 0xac9a897867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end320 (h : Pending) : Excludes 13 6 29 0x79288b8a9a78462445022301 :=
  shadow 0x79288b8a9a78462445022301 false true 0x611545132301 0x599a9878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end321 (h : Pending) : Excludes 13 6 29 0x79288c6b6a8a9a78462445022301 :=
  shadow 0x79288c6b6a8a9a78462445022301 false true 0x611545132301 0x599b6a689878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end322 (h : Pending) : Excludes 13 6 29 0x89288b6a8a9a78462445022301 :=
  shadow 0x89288b6a8a9a78462445022301 false true 0x611545132301 0x588a698978 0xbcac9c8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end323 (h : Pending) : Excludes 13 6 29 0x89288b8a9a78462445022301 :=
  shadow 0x89288b8a9a78462445022301 false true 0x611545132301 0x588a8978 0xbcac9c8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end324 (h : Pending) : Excludes 13 6 29 0x67288c6b6a8a9a78462445022301 :=
  shadow 0x67288c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x27b94b 0xac9c8c7c6c false [6]
    h.p88 (by decide +kernel)

theorem end325 (h : Pending) : Excludes 13 6 29 0x46288c6b6a8a9a78462445022301 :=
  shadow 0x46288c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x274b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end326 (h : Pending) : Excludes 13 6 29 0x47288c6b6a8a9a78462445022301 :=
  shadow 0x47288c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x274b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end327 (h : Pending) : Excludes 13 6 29 0x67277a7989672445022301 :=
  shadow 0x67277a7989672445022301 false true 0x32301 0x636889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end328 (h : Pending) : Excludes 13 6 29 0x3bbc9a78462445022301 :=
  shadow 0x3bbc9a78462445022301 false true 0x32301 0x9a78461445 0xbc2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end329 (h : Pending) : Excludes 13 6 29 0x89288c6b6a8a9a78462445022301 :=
  shadow 0x89288c6b6a8a9a78462445022301 false true 0x611545132301 0x588b6a698978 0xbcac9c8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end330 : Excludes 13 6 29 0x9a8aab8926466745022301 :=
  early ThreeLayers.validThirteen 0x9a8aab8926466745022301 0x8aab8926466745022301 0 (0x9a,10,10,false,[8]) (by decide +kernel)

theorem end331 (h : Pending) : Excludes 13 6 29 0x8a6c6b9bab8926466745022301 :=
  shadow 0x8a6c6b9bab8926466745022301 false true 0x201 0x9b9059799a78355634 0xbc9c8c7a69584736251403 false [8]
    h.p0 (by decide +kernel)

theorem end332 (h : Pending) : Excludes 13 6 29 0x8cab8926466745022301 :=
  shadow 0x8cab8926466745022301 false false 0x201 0x9a3757785634 0xab9b8c7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end333 (h : Pending) : Excludes 13 6 29 0x9b8aab8926466745022301 :=
  shadow 0x9b8aab8926466745022301 false true 0x201 0x59799a78355634 0xbc9c8c7a69584736251403 false [8]
    h.p0 (by decide +kernel)

theorem end334 (h : Pending) : Excludes 13 6 29 0xbc8aab8926466745022301 :=
  shadow 0xbc8aab8926466745022301 false true 0x37ab79896735452301 0 0xac8c7869564934271205 false [8]
    h.p80 (by decide +kernel)

theorem end335 (h : Pending) : Excludes 13 6 29 0x79288b6a8a9a78462445022301 :=
  shadow 0x79288b6a8a9a78462445022301 false true 0x611545132301 0x599a689878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end336 (h : Pending) : Excludes 13 6 29 0x1a8aab8926466745022301 :=
  shadow 0x1a8aab8926466745022301 false true 0x6a9a68785641132301 0 0xbcac9c8948392a0c false [0]
    h.p83 (by decide +kernel)

theorem end337 (h : Pending) : Excludes 13 6 29 0x686c6b9bab8926466745022301 :=
  shadow 0x686c6b9bab8926466745022301 false true 0x37ab79896735452301 0x3a0a 0xab9c786c564934271205 false [6]
    h.p80 (by decide +kernel)

theorem end338 (h : Pending) : Excludes 13 6 29 0x6aab8926466745022301 :=
  shadow 0x6aab8926466745022301 false true 0x17671545132301 0x89 0xbc7c675c34251a0c false [0]
    h.p52 (by decide +kernel)

theorem end339 (h : Pending) : Excludes 13 6 29 0x6cab89672445022301 :=
  shadow 0x6cab89672445022301 false false 0x201 0x9a78355634 0xab9b8b7b6c564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end340 (h : Pending) : Excludes 13 6 29 0xacab8946672445022301 :=
  shadow 0xacab8946672445022301 false true 0x17671545132301 0x89 0xbcac67574735251303 false [10]
    h.p52 (by decide +kernel)

theorem end341 (h : Pending) : Excludes 13 6 29 0x8c6889672445022301 :=
  shadow 0x8c6889672445022301 false false 0x201 0x5778355634 0x8c796c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end342 (h : Pending) : Excludes 13 6 29 0x4c8aab6889672445022301 :=
  shadow 0x4c8aab6889672445022301 false true 0x6a9a68785641132301 0 0xbc9c8a7c685c4b3c231b0c false [0]
    h.p83 (by decide +kernel)

theorem end343 (h : Pending) : Excludes 13 6 29 0x48ab6889672445022301 :=
  shadow 0x48ab6889672445022301 false true 0x17671545132301 0x89 0xbc9c8a7a6c574735251303 false [6]
    h.p52 (by decide +kernel)

theorem end344 : Excludes 13 6 29 0x48bc8a9a78462445022301 :=
  shadow 0x48bc8a9a78462445022301 false true 0x2858576745022301 0x9a 0xac9b8b7b564834271b0c false [0]
    f77 (by decide +kernel)

theorem end345 (h : Pending) : Excludes 13 6 29 0x47bc7a7989672445022301 :=
  shadow 0x47bc7a7989672445022301 false true 0xab89376735452301 8 0xac897c67564c34271205 false [4]
    h.p67 (by decide +kernel)

theorem end346 : Excludes 13 6 29 0x48bc6a8a9a78462445022301 :=
  shadow 0x48bc6a8a9a78462445022301 false true 0x2858576745022301 0x9a50 0xac9b8b7b564834271b0c false [0]
    f77 (by decide +kernel)

theorem end347 (h : Pending) : Excludes 13 6 29 0x8bab6889672445022301 :=
  shadow 0x8bab6889672445022301 false true 0x32301 0x6889466745 0xbcac9c8a7a6c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end348 (h : Pending) : Excludes 13 6 29 0x358aab6889672445022301 :=
  shadow 0x358aab6889672445022301 true false 0x13340201 0x799a577856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end350 (h : Pending) : Excludes 13 6 29 0x599c9bab8904466745022301 :=
  shadow 0x599c9bab8904466745022301 false false 0x465641132301 0x599a78 0xbc8c7a694538271b0c false []
    h.p25 (by decide +kernel)

theorem end351 (h : Pending) : Excludes 13 6 29 0x8a892604466745022301 :=
  shadow 0x8a892604466745022301 false true 0x37576745132301 0x15 0xbcac9c8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end352 : Excludes 13 6 29 0x147aab7989672445022301 :=
  early ThreeLayers.validThirteen 0x147aab7989672445022301 0x7aab7989672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end353 (h : Pending) : Excludes 13 6 29 0x13299bab8904466745022301 :=
  shadow 0x13299bab8904466745022301 false true 0x201 0x188a9a78355634 0xbcac9c8c7c6c5c4c3c120c false []
    h.p0 (by decide +kernel)

theorem end354 (h : Pending) : Excludes 13 6 29 0x5bbc9a78462445022301 :=
  shadow 0x5bbc9a78462445022301 false true 0x611545132301 0x9a78 0xbc5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end355 (h : Pending) : Excludes 13 6 29 0x6cab8947672445022301 :=
  shadow 0x6cab8947672445022301 false true 0x611545132301 0x9a78 0xbcac9c8c7c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end356 (h : Pending) : Excludes 13 6 29 0x6bbc9a78462445022301 :=
  shadow 0x6bbc9a78462445022301 false true 0x465641132301 0x9a78 0x5c4b3c231b0c false [0]
    h.p25 (by decide +kernel)

theorem end357 (h : Pending) : Excludes 13 6 29 0x9c8b8a9a78462445022301 :=
  shadow 0x9c8b8a9a78462445022301 false true 0x611545132301 0x8a8978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end358 (h : Pending) : Excludes 13 6 29 0x8bbc9a78462445022301 :=
  shadow 0x8bbc9a78462445022301 false true 0x611545132301 0x9a78 0xbc8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end359 : Excludes 13 6 29 0x78bc8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x78bc8a9a78462445022301 0xbc8a9a78462445022301 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end360 : Excludes 13 6 29 0x78bc6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x78bc6a8a9a78462445022301 0xbc6a8a9a78462445022301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end361 (h : Pending) : Excludes 13 6 29 0x6cab477989672445022301 :=
  shadow 0x6cab477989672445022301 false false 0x201 0x9a511878355634 0xab9b8b7b6c564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end362 (h : Pending) : Excludes 13 6 29 0x7aab8946672445022301 :=
  shadow 0x7aab8946672445022301 false true 0x17671545132301 0x89 0xbcac7c67574735251303 false [7]
    h.p52 (by decide +kernel)

theorem end363 : Excludes 13 6 29 0x67ab8946672445022301 :=
  shadow 0x67ab8946672445022301 false true 0x141545132301 0x8967 0xbcac9a8c7a6c5c453c231a0c false [0]
    f29 (by decide +kernel)

theorem end364 : Excludes 13 6 29 0x25ab892604466745022301 :=
  early ThreeLayers.validThirteen 0x25ab892604466745022301 0xab892604466745022301 0 (0x25,6,6,false,[]) (by decide +kernel)

theorem end365 : Excludes 13 6 29 0x27299bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x27299bab8904466745022301 0x299bab8904466745022301 0 (0x27,0,2,false,[2]) (by decide +kernel)

theorem end368 : Excludes 13 6 29 0x2b344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end369 (h : Pending) : Excludes 13 6 29 0x137aab7989672445022301 :=
  shadow 0x137aab7989672445022301 true false 0x13340201 0x699a687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end370 (h : Pending) : Excludes 13 6 29 0x3c7aab7989672445022301 :=
  shadow 0x3c7aab7989672445022301 false false 0xab89670335452301 0x68 0xbc7c59483a26170c false [0]
    h.p65 (by decide +kernel)

theorem end371 (h : Pending) : Excludes 13 6 29 0x5cab8946672445022301 :=
  shadow 0x5cab8946672445022301 false true 0xab89376735452301 0 0xbcab9b8c675b47342c1205 false [2]
    h.p67 (by decide +kernel)

theorem end372 (h : Pending) : Excludes 13 6 29 0x8c088b8a9a78462445022301 :=
  shadow 0x8c088b8a9a78462445022301 false false 0x4541132301 0x8a688967 0xac9a7c6a594837261b0c false []
    h.p11 (by decide +kernel)

theorem end373 (h : Pending) : Excludes 13 6 29 0x8c088b6a8a9a78462445022301 :=
  shadow 0x8c088b6a8a9a78462445022301 false false 0x4541132301 0xa38a688967 0xac9a7c6a594837261b0c false []
    h.p11 (by decide +kernel)

theorem end374 (h : Pending) : Excludes 13 6 29 0x5c7aab7989672445022301 :=
  shadow 0x5c7aab7989672445022301 false false 0xab89670335452301 0x68 0xbc9a7c6c5a48392c1706 false [2]
    h.p65 (by decide +kernel)

theorem end375 (h : Pending) : Excludes 13 6 29 0x4a8aab6889672445022301 :=
  shadow 0x4a8aab6889672445022301 false false 0x486889672445022301 0 0xbcac9a8c7a6c5937261a0c false [0]
    h.p96 (by decide +kernel)

theorem end376 (h : Pending) : Excludes 13 6 29 0x68299bab89466745022301 :=
  shadow 0x68299bab89466745022301 false true 0x6376735452301 0x8689 0xbc897867584539281a0c false [0]
    h.p48 (by decide +kernel)

theorem end377 (h : Pending) : Excludes 13 6 29 0x26099c9bab89466745022301 :=
  shadow 0x26099c9bab89466745022301 false false 0x7a7989672445022301 0 0xac9b8c7b6c5b4c351b0c false []
    h.p88 (by decide +kernel)

theorem end378 : Excludes 13 6 29 0x34ab892604466745022301 :=
  early ThreeLayers.validThirteen 0x34ab892604466745022301 0xab892604466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end379 (h : Pending) : Excludes 13 6 29 0x9c9bab8926466745022301 :=
  shadow 0x9c9bab8926466745022301 false false 0x7a7989672445022301 0 0xac9b8c7b6c5b4c351b0c false [0]
    h.p88 (by decide +kernel)

theorem end380 (h : Pending) : Excludes 13 6 29 0x6cab8926466745022301 :=
  shadow 0x6cab8926466745022301 false true 0x611545132301 0x9a78 0xbcac9c8c7c6b5c34251b0c false [0]
    h.p27 (by decide +kernel)

theorem end382 (h : Pending) : Excludes 13 6 29 0x9cab8926466745022301 :=
  shadow 0x9cab8926466745022301 false true 0x201 0x9a3757785634 0xab9b8b7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end383 (h : Pending) : Excludes 13 6 29 0x8bab8926466745022301 :=
  shadow 0x8bab8926466745022301 false true 0x32301 0x4868896745 0xbc897968574635241a0c false [0]
    h.p1 (by decide +kernel)

theorem end384 : Excludes 13 6 29 0x2bab8926466745022301 :=
  early ThreeLayers.validThirteen 0x2bab8926466745022301 0xab8926466745022301 0 (0x2b,0,2,false,[0,2]) (by decide +kernel)

theorem end385 : Excludes 13 6 29 0x36ab8926466745022301 :=
  shadow 0x36ab8926466745022301 false true 0x141545132301 0x8967 0xbc9c8a7c6a5c34251a0c false [0]
    f29 (by decide +kernel)

theorem end386 (h : Pending) : Excludes 13 6 29 0x6cab892604466745022301 :=
  shadow 0x6cab892604466745022301 false true 0x611545132301 0x9a78 0xbcac9c8c7c6b5c34251b0c false []
    h.p27 (by decide +kernel)

theorem end388 (h : Pending) : Excludes 13 6 29 0x9cab892604466745022301 :=
  shadow 0x9cab892604466745022301 false true 0x201 0x9a3757785634 0xab9b8b7867564534231b0c false []
    h.p0 (by decide +kernel)

theorem end389 (h : Pending) : Excludes 13 6 29 0x9aab892604466745022301 :=
  shadow 0x9aab892604466745022301 false true 0x37576745132301 0x8915 0xbcac9c67574737271707 false [9]
    h.p53 (by decide +kernel)

theorem end390 : Excludes 13 6 29 0x4bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x4bab892604466745022301 0xab892604466745022301 0 (0x4b,0,4,false,[4]) (by decide +kernel)

theorem end391 (h : Pending) : Excludes 13 6 29 0x9c9bab892604466745022301 :=
  shadow 0x9c9bab892604466745022301 false false 0x7a7989672445022301 0 0xac9b8c7b6c5b4c351b0c false []
    h.p88 (by decide +kernel)

theorem end393 : Excludes 13 6 29 0x36ab892604466745022301 :=
  shadow 0x36ab892604466745022301 false true 0x141545132301 0x8967 0xbc9c8a7c6a5c34251a0c false []
    f29 (by decide +kernel)

theorem end394 : Excludes 13 6 29 0x2b4c36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4c36344a3a6a166aacbc9a3868785614132301 0x4c36344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end396 : Excludes 13 6 29 0x9b388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (0x9b,16,4,false,[]) (by decide +kernel)

theorem end398 (h : Pending) : Excludes 13 6 29 0x4c599bab89576745022301 :=
  shadow 0x4c599bab89576745022301 false false 0x201 0x188a9a78165634 0xab9b8b7b6b5b4c34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end399 : Excludes 13 6 29 0x12299bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x12299bab8904466745022301 0x299bab8904466745022301 0 (0x12,2,2,false,[]) (by decide +kernel)

theorem end400 (h : Pending) : Excludes 13 6 29 0x9aab5889576745022301 :=
  shadow 0x9aab5889576745022301 false false 0x201 0x8a9a78355634 0xbc7a695c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end401 (h : Pending) : Excludes 13 6 29 0x14bc9a785634120201 :=
  shadow 0x14bc9a785634120201 false true 0x32301 0xab896745 0xbcac9c8c7c6c5c4c130c false [0]
    h.p1 (by decide +kernel)

theorem end402 (h : Pending) : Excludes 13 6 29 0xbc9a7814465634120201 :=
  shadow 0xbc9a7814465634120201 false false 0xab89670335452301 0 0xbcac9c8c7c6c5c4c3c2c1c0c false [0]
    h.p65 (by decide +kernel)

theorem end403 (h : Pending) : Excludes 13 6 29 0x12bc9a78144656340201 :=
  shadow 0x12bc9a78144656340201 false false 0x4541132301 0xab8967 0xbcac9c8c7c6c3c25140c false [0]
    h.p11 (by decide +kernel)

theorem end404 : Excludes 13 6 29 0x4bc9a785614132301 :=
  early ThreeLayers.validThirteen 0x4bc9a785614132301 0xbc9a785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end405 (h : Pending) : Excludes 13 6 29 0x1c9a785634120201 :=
  shadow 0x1c9a785634120201 false false 0x201 0x9a785634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end406 : Excludes 13 6 29 0x26bc9a78161545132301 :=
  early ThreeLayers.validThirteen 0x26bc9a78161545132301 0xbc9a78161545132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end407 (h : Pending) : Excludes 13 6 29 0x1cbc9a785624130201 :=
  shadow 0x1cbc9a785624130201 true false 0x9a785624130201 0 0x4c2b01 true [4]
    h.p51 (by decide +kernel)

theorem end408 (h : Pending) : Excludes 13 6 29 0x46bc9a78161545132301 :=
  shadow 0x46bc9a78161545132301 false false 0x4541132301 0xab8967 0xbcac9c8c7c6c5c4c14 false [4]
    h.p11 (by decide +kernel)

theorem end409 (h : Pending) : Excludes 13 6 29 0xacab7989672445022301 :=
  shadow 0xacab7989672445022301 false false 0x201 0x8a9a78355634 0xac9a897867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end411 (h : Pending) : Excludes 13 6 29 0x8a6b9bab8926466745022301 :=
  shadow 0x8a6b9bab8926466745022301 false true 0x201 0x9059799a78355634 0xbc9c8c7a69584736251403 false [8]
    h.p0 (by decide +kernel)

theorem end414 (h : Pending) : Excludes 13 6 29 0x8c8926466745022301 :=
  shadow 0x8c8926466745022301 false false 0x201 0x3757785634 0x8c786756453423190c false [0]
    h.p0 (by decide +kernel)

theorem end415 (h : Pending) : Excludes 13 6 29 0x6c89672445022301 :=
  shadow 0x6c89672445022301 false false 0x201 0x78355634 0x89796c56453423190c false [0]
    h.p0 (by decide +kernel)

theorem end416 (h : Pending) : Excludes 13 6 29 0xacab477989672445022301 :=
  shadow 0xacab477989672445022301 false false 0x477989672445022301 0 0xbcac false [10]
    h.p92 (by decide +kernel)

theorem end417 (h : Pending) : Excludes 13 6 29 0x8a8946672445022301 :=
  shadow 0x8a8946672445022301 false true 0x17671545132301 0 0xbcac9c8c67574735251303 false [8]
    h.p52 (by decide +kernel)

theorem end418 (h : Pending) : Excludes 13 6 29 0x9c8b6a8a9a78462445022301 :=
  shadow 0x9c8b6a8a9a78462445022301 false true 0x611545132301 0x8a698978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end419 (h : Pending) : Excludes 13 6 29 0x6c672445022301 :=
  shadow 0x6c672445022301 false false 0x201 0x355634 0x6c56453423170c false [0]
    h.p0 (by decide +kernel)

theorem end420 (h : Pending) : Excludes 13 6 29 0x7978462445022301 :=
  shadow 0x7978462445022301 false true 0x611545132301 0 0xbcac9c8c7c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end421 (h : Pending) : Excludes 13 6 29 0x388926466745022301 :=
  shadow 0x388926466745022301 false true 0x32301 0x16466745 0xbcac9c8c28180c false [0]
    h.p1 (by decide +kernel)

theorem end422 (h : Pending) : Excludes 13 6 29 0x3bbc8a9a78462445022301 :=
  shadow 0x3bbc8a9a78462445022301 false true 0x32301 0x8a9a78461445 0xbc2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end423 (h : Pending) : Excludes 13 6 29 0x3bbc6a8a9a78462445022301 :=
  shadow 0x3bbc6a8a9a78462445022301 false true 0x32301 0x6a8a9a78461445 0xbc2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end424 (h : Pending) : Excludes 13 6 29 0x5bbc8a9a78462445022301 :=
  shadow 0x5bbc8a9a78462445022301 false true 0x611545132301 0x8a9a78 0xbc5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end425 (h : Pending) : Excludes 13 6 29 0x6c6b6a8a9a78462445022301 :=
  shadow 0x6c6b6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end426 (h : Pending) : Excludes 13 6 29 0x5bbc6a8a9a78462445022301 :=
  shadow 0x5bbc6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end427 (h : Pending) : Excludes 13 6 29 0x686b6a8a9a78462445022301 :=
  shadow 0x686b6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end428 (h : Pending) : Excludes 13 6 29 0x8c6b9bab8926466745022301 :=
  shadow 0x8c6b9bab8926466745022301 false false 0x201 0x7a1a9a3757785634 0xab9b8c7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end431 : Excludes 13 6 29 0x69bc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x69bc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x69,23,23,true,[12]) (by decide +kernel)

theorem end432 : Excludes 13 6 29 0x679bab8946672445022301 :=
  shadow 0x679bab8946672445022301 false true 0x141545132301 0x798967 0xbcac9a8c7a6c5c453c231a0c false [0]
    f29 (by decide +kernel)

theorem end433 (h : Pending) : Excludes 13 6 29 0x6c9bab8947672445022301 :=
  shadow 0x6c9bab8947672445022301 false true 0x611545132301 0x8a9a78 0xbcac9c8c7c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end434 (h : Pending) : Excludes 13 6 29 0x6bbc8a9a78462445022301 :=
  shadow 0x6bbc8a9a78462445022301 false true 0x465641132301 0x8a9a78 0x5c4b3c231b0c false [0]
    h.p25 (by decide +kernel)

theorem end435 : Excludes 13 6 29 0x691cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x691cbc8c6b6a8a9a78462445022301 0x1cbc8c6b6a8a9a78462445022301 0 (0x69,23,23,false,[]) (by decide +kernel)

theorem end436 (h : Pending) : Excludes 13 6 29 0x3aab8947672445022301 :=
  shadow 0x3aab8947672445022301 false true 0x32301 0x8947671445 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end437 (h : Pending) : Excludes 13 6 29 0xac9bab8947672445022301 :=
  shadow 0xac9bab8947672445022301 false true 0x3376735452301 0x9a89 0xbcac675634271205 false [10]
    h.p47 (by decide +kernel)

theorem end438 (h : Pending) : Excludes 13 6 29 0x5aab8947672445022301 :=
  shadow 0x5aab8947672445022301 false true 0x3376735452301 0x89 0xbcac7c675c34271205 false [5]
    h.p47 (by decide +kernel)

theorem end439 (h : Pending) : Excludes 13 6 29 0x9aab8947672445022301 :=
  shadow 0x9aab8947672445022301 false true 0x3376735452301 0x89 0xbcac9c675634271205 false [9]
    h.p47 (by decide +kernel)

theorem end440 : Excludes 13 6 29 0x899bab8947672445022301 :=
  early ThreeLayers.validThirteen 0x899bab8947672445022301 0x9bab8947672445022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end441 (h : Pending) : Excludes 13 6 29 0x399a78462445022301 :=
  shadow 0x399a78462445022301 false true 0x32301 0x78461445 0xbcac9c29190c false [0]
    h.p1 (by decide +kernel)

theorem end442 (h : Pending) : Excludes 13 6 29 0x1aab477989672445022301 :=
  shadow 0x1aab477989672445022301 false false 0x477989672445022301 0 0xbcac1c false [1]
    h.p92 (by decide +kernel)

theorem end443 (h : Pending) : Excludes 13 6 29 0x688926466745022301 :=
  shadow 0x688926466745022301 false true 0x17671545132301 0 0xbcac9c7c675c3425180c false [0]
    h.p52 (by decide +kernel)

theorem end444 (h : Pending) : Excludes 13 6 29 0x9c6b6a8a9a78462445022301 :=
  shadow 0x9c6b6a8a9a78462445022301 false true 0x611545132301 0x6a698978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end445 (h : Pending) : Excludes 13 6 29 0x9b8a9a78462445022301 :=
  shadow 0x9b8a9a78462445022301 false true 0x611545132301 0x8978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end446 (h : Pending) : Excludes 13 6 29 0x9b6a8a9a78462445022301 :=
  shadow 0x9b6a8a9a78462445022301 false true 0x611545132301 0x698978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end448 : Excludes 13 6 29 0x895c5b9bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x895c5b9bab8925576745022301 0x5c5b9bab8925576745022301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end449 (h : Pending) : Excludes 13 6 29 0x599a78462445022301 :=
  shadow 0x599a78462445022301 false true 0x611545132301 0x78 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end450 (h : Pending) : Excludes 13 6 29 0x5aab477989672445022301 :=
  shadow 0x5aab477989672445022301 false false 0x477989672445022301 0 0xbcac5c false [5]
    h.p92 (by decide +kernel)

theorem end451 : Excludes 13 6 29 0x899bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x899bab8925576745022301 0x9bab8925576745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end452 : Excludes 13 6 29 0x786b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x786b6a8a9a78462445022301 0x6b6a8a9a78462445022301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end453 (h : Pending) : Excludes 13 6 29 0x6a8947672445022301 :=
  shadow 0x6a8947672445022301 false true 0x611545132301 0x78 0xbcac9c8c7c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end454 (h : Pending) : Excludes 13 6 29 0x699a78462445022301 :=
  shadow 0x699a78462445022301 false true 0x465641132301 0x78 0xbcac5c493c23190c false [0]
    h.p25 (by decide +kernel)

theorem end455 : Excludes 13 6 29 0x7aab477989672445022301 :=
  shadow 0x7aab477989672445022301 false false 0x588925576745022301 0 0xbcac9a8c7a6c5a4c3a2c1a0c false [0]
    f98 (by decide +kernel)

theorem end456 (h : Pending) : Excludes 13 6 29 0x4a7aab7989672445022301 :=
  shadow 0x4a7aab7989672445022301 false false 0x477989672445022301 0 0xbcac7c false [7]
    h.p92 (by decide +kernel)

theorem end457 (h : Pending) : Excludes 13 6 29 0x899a78462445022301 :=
  shadow 0x899a78462445022301 false true 0x611545132301 0x78 0xbcac9c8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end458 (h : Pending) : Excludes 13 6 29 0x6c477989672445022301 :=
  shadow 0x6c477989672445022301 false false 0x201 0x511878355634 0x89796c56453423190c false [0]
    h.p0 (by decide +kernel)

theorem end459 : Excludes 13 6 29 0x788a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x788a9a78462445022301 0x8a9a78462445022301 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end460 : Excludes 13 6 29 0x786a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x786a8a9a78462445022301 0x6a8a9a78462445022301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end461 : Excludes 13 6 29 0x678946672445022301 :=
  shadow 0x678946672445022301 false true 0x141545132301 0x67 0xbcac9c8c786c5c453c23180c false [0]
    f29 (by decide +kernel)

theorem end462 (h : Pending) : Excludes 13 6 29 0x57166aacbc9a3868785614132301 :=
  shadow 0x57166aacbc9a3868785614132301 false true 0x201 0x42299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end463 : Excludes 13 6 29 0x6769493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6769493934464a6a36166aacbc9a3868785614132301 0x69493934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end464 : Excludes 13 6 29 0x6746493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6746493936344a3a6a166aacbc9a3868785614132301 0x46493936344a3a6a166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end465 : Excludes 13 6 29 0x2646493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2646493936344a3a6a166aacbc9a3868785614132301 0x46493936344a3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end467 : Excludes 13 6 29 0x1c499c9bab8904466745022301 :=
  shadow 0x1c499c9bab8904466745022301 false false 0x5414132301 0x818aab8967 0x8c7b6a59483726150c false []
    f12 (by decide +kernel)

theorem end468 (h : Pending) : Excludes 13 6 29 0x57bc9a78465634120201 :=
  shadow 0x57bc9a78465634120201 false false 0x201 0xab8967453412 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end469 : Excludes 13 6 29 0x279c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x279c49693936344a3a6a166aacbc9a3868785614132301 0x9c49693936344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end470 : Excludes 13 6 29 0x27699c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27699c49693936344a3a6a166aacbc9a3868785614132301 0x699c49693936344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end471 : Excludes 13 6 29 0x9b38684804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b38684804464a8a688c6a166aacbc9a68785614132301 0x38684804464a8a688c6a166aacbc9a68785614132301 0 (0x9b,0,0,false,[]) (by decide +kernel)

theorem end472 : Excludes 13 6 29 0x2b699c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b699c49693936344a3a6a166aacbc9a3868785614132301 0x699c49693936344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end473 : Excludes 13 6 29 0x264939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264939344a6a3a36166aacbc9a3868785614132301 0x4939344a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end474 : Excludes 13 6 29 0x9b3438684804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b3438684804464a8a688c6a166aacbc9a68785614132301 0x3438684804464a8a688c6a166aacbc9a68785614132301 0 (0x9b,0,0,false,[]) (by decide +kernel)

theorem end475 : Excludes 13 6 29 0x674939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x674939344a6a3a36166aacbc9a3868785614132301 0x4939344a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end476 : Excludes 13 6 29 0x2b0334464a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b0334464a6a36166a3cacbc9a3868785614132301 0x334464a6a36166a3cacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end477 (h : Pending) : Excludes 13 6 29 0x39ab89466745022301 :=
  shadow 0x39ab89466745022301 false true 0x201 0x9a57785634 0xbcac9c7867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end478 (h : Pending) : Excludes 13 6 29 0x39ab8904466745022301 :=
  shadow 0x39ab8904466745022301 false true 0x201 0x9a57785634 0xbcac9c7867564523140c false []
    h.p0 (by decide +kernel)

theorem end479 : Excludes 13 6 29 0x24bc9a78161545132301 :=
  early ThreeLayers.validThirteen 0x24bc9a78161545132301 0xbc9a78161545132301 0 (0x24,2,3,false,[1,2]) (by decide +kernel)

theorem end480 (h : Pending) : Excludes 13 6 29 0x35bc9a78144656340201 :=
  shadow 0x35bc9a78144656340201 false false 0x201 0xab8967155434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end481 : Excludes 13 6 29 0x14bc9a78462445022301 :=
  early ThreeLayers.validThirteen 0x14bc9a78462445022301 0xbc9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end483 : Excludes 13 6 29 0x67464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67464939344a6a3a36166aacbc9a3868785614132301 0x464939344a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end485 : Excludes 13 6 29 0x4749693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4749693936344a3a6a166aacbc9a3868785614132301 0x49693936344a3a6a166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end486 : Excludes 13 6 29 0x2b9c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b9c49693936344a3a6a166aacbc9a3868785614132301 0x9c49693936344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end489 : Excludes 13 6 29 0x7b49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b49693936344a3a6a166aacbc9a3868785614132301 0x49693936344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end490 : Excludes 13 6 29 0x2749693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2749693936344a3a6a166aacbc9a3868785614132301 0x49693936344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end491 : Excludes 13 6 29 0x2449693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2449693936344a3a6a166aacbc9a3868785614132301 0x49693936344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end492 : Excludes 13 6 29 0x26464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26464939344a6a3a36166aacbc9a3868785614132301 0x464939344a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end493 : Excludes 13 6 29 0x9b684804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b684804464a8a688c6a166aacbc9a68785614132301 0x684804464a8a688c6a166aacbc9a68785614132301 0 (0x9b,0,0,false,[]) (by decide +kernel)

theorem end494 : Excludes 13 6 29 0x6b684804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b684804464a8a688c6a166aacbc9a68785614132301 0x684804464a8a688c6a166aacbc9a68785614132301 0 (0x6b,0,0,false,[]) (by decide +kernel)

theorem end495 : Excludes 13 6 29 0x9b4804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b4804464a8a688c6a166aacbc9a68785614132301 0x4804464a8a688c6a166aacbc9a68785614132301 0 (0x9b,0,0,false,[]) (by decide +kernel)

theorem end496 : Excludes 13 6 29 0x7b699c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b699c49693936344a3a6a166aacbc9a3868785614132301 0x699c49693936344a3a6a166aacbc9a3868785614132301 0 (0x7b,4,4,false,[]) (by decide +kernel)

theorem end497 : Excludes 13 6 29 0x24699c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24699c49693936344a3a6a166aacbc9a3868785614132301 0x699c49693936344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end498 : Excludes 13 6 29 0x6b3438684804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b3438684804464a8a688c6a166aacbc9a68785614132301 0x3438684804464a8a688c6a166aacbc9a68785614132301 0 (0x6b,0,0,false,[]) (by decide +kernel)

theorem end499 : Excludes 13 6 29 0x2b49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b49693936344a3a6a166aacbc9a3868785614132301 0x49693936344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end502 : Excludes 13 6 29 0x7b3934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b3934464a6a36166aacbc9a3868785614132301 0x3934464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[6]) (by decide +kernel)

theorem end504 : Excludes 13 6 29 0x57693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x57693934464a6a36166aacbc9a3868785614132301 0x693934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end507 : Excludes 13 6 29 0x27493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27493936344a3a6a166aacbc9a3868785614132301 0x493936344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end508 : Excludes 13 6 29 0x79493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x79493934464a6a36166aacbc9a3868785614132301 0x493934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,true,[6]) (by decide +kernel)

theorem end509 : Excludes 13 6 29 0x47693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47693934464a6a36166aacbc9a3868785614132301 0x693934464a6a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end510 : Excludes 13 6 29 0x67493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67493936344a3a6a166aacbc9a3868785614132301 0x493936344a3a6a166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end511 : Excludes 13 6 29 0x26493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26493936344a3a6a166aacbc9a3868785614132301 0x493936344a3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end512 : Excludes 13 6 29 0x79464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x79464939344a6a3a36166aacbc9a3868785614132301 0x464939344a6a3a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end513 : Excludes 13 6 29 0x67466939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67466939344a6a3a36166aacbc9a3868785614132301 0x466939344a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end519 : Excludes 13 6 29 0x67693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67693934464a6a36166aacbc9a3868785614132301 0x693934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end520 : Excludes 13 6 29 0x24493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24493936344a3a6a166aacbc9a3868785614132301 0x493936344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end521 : Excludes 13 6 29 0x47493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47493936344a3a6a166aacbc9a3868785614132301 0x493936344a3a6a166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end523 : Excludes 13 6 29 0x573934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x573934464a6a36166aacbc9a3868785614132301 0x3934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,true,[6]) (by decide +kernel)

theorem end525 : Excludes 13 6 29 0x274939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274939344a6a3a36166aacbc9a3868785614132301 0x4939344a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end526 : Excludes 13 6 29 0x799c46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x799c46493936344a3a6a166aacbc9a3868785614132301 0x9c46493936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end527 : Excludes 13 6 29 0x299c46493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x299c46493936344a3a6a166aacbc9a3868785614132301 0x9c46493936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end528 : Excludes 13 6 29 0x579c693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x579c693934464a6a36166aacbc9a3868785614132301 0x9c693934464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end529 : Excludes 13 6 29 0x6b4804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b4804464a8a688c6a166aacbc9a68785614132301 0x4804464a8a688c6a166aacbc9a68785614132301 0 (0x6b,0,0,false,[]) (by decide +kernel)

theorem end533 : Excludes 13 6 29 0x29464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x29464939344a6a3a36166aacbc9a3868785614132301 0x464939344a6a3a36166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end534 : Excludes 13 6 29 0x793934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x793934464a6a36166aacbc9a3868785614132301 0x3934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,true,[6]) (by decide +kernel)

theorem end535 : Excludes 13 6 29 0x246939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x246939344a6a3a36166aacbc9a3868785614132301 0x6939344a6a3a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end536 : Excludes 13 6 29 0x476939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x476939344a6a3a36166aacbc9a3868785614132301 0x6939344a6a3a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end537 : Excludes 13 6 29 0x6b464939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b464939344a6a3a36166aacbc9a3868785614132301 0x464939344a6a3a36166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end538 : Excludes 13 6 29 0x7b4939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4939344a6a3a36166aacbc9a3868785614132301 0x4939344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end539 : Excludes 13 6 29 0x9b0334464a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b0334464a6a36166a3cacbc9a3868785614132301 0x334464a6a36166a3cacbc9a3868785614132301 0 (0x9b,20,20,true,[6]) (by decide +kernel)

theorem end540 : Excludes 13 6 29 0x7969493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7969493934464a6a36166aacbc9a3868785614132301 0x69493934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end542 : Excludes 13 6 29 0x7946493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7946493936344a3a6a166aacbc9a3868785614132301 0x46493936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end544 : Excludes 13 6 29 0x2946493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2946493936344a3a6a166aacbc9a3868785614132301 0x46493936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end546 : Excludes 13 6 29 0x67493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67493934464a6a36166aacbc9a3868785614132301 0x493934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end547 : Excludes 13 6 29 0x47693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47693936344a3a6a166aacbc9a3868785614132301 0x693936344a3a6a166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end548 : Excludes 13 6 29 0x24693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24693936344a3a6a166aacbc9a3868785614132301 0x693936344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end549 : Excludes 13 6 29 0x8b4604464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b4604464a8a688c6a166aacbc9a68785614132301 0x4604464a8a688c6a166aacbc9a68785614132301 0 (0x8b,0,0,false,[]) (by decide +kernel)

theorem end553 (h : Pending) : Excludes 13 6 29 0x9b0334464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x9b0334464a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x338858b5b5a35155bba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end556 : Excludes 13 6 29 0x473934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x473934464a6a36166aacbc9a3868785614132301 0x3934464a6a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[6]) (by decide +kernel)

theorem end557 : Excludes 13 6 29 0x263936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x263936344a3a6a166aacbc9a3868785614132301 0x3936344a3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end558 : Excludes 13 6 29 0x7b693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b693934464a6a36166aacbc9a3868785614132301 0x693934464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end559 : Excludes 13 6 29 0x7b493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b493936344a3a6a166aacbc9a3868785614132301 0x493936344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end560 : Excludes 13 6 29 0x2b493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b493936344a3a6a166aacbc9a3868785614132301 0x493936344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end561 : Excludes 13 6 29 0x2b4804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b4804464a8a688c6a166aacbc9a68785614132301 0x4804464a8a688c6a166aacbc9a68785614132301 0 (0x2b,0,0,false,[]) (by decide +kernel)

theorem end562 : Excludes 13 6 29 0x7b9c693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b9c693934464a6a36166aacbc9a3868785614132301 0x9c693934464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end567 : Excludes 13 6 29 0x679c693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x679c693934464a6a36166aacbc9a3868785614132301 0x9c693934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end568 : Excludes 13 6 29 0x249c493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x249c493936344a3a6a166aacbc9a3868785614132301 0x9c493936344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end578 : Excludes 13 6 29 0x4b0334464a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b0334464a6a36166a3cacbc9a3868785614132301 0x334464a6a36166a3cacbc9a3868785614132301 0 (0x4b,20,20,true,[6]) (by decide +kernel)

theorem end580 : Excludes 13 6 29 0x2aab8926466745022301 :=
  early ThreeLayers.validThirteen 0x2aab8926466745022301 0xab8926466745022301 0 (0x2a,0,2,false,[0,2]) (by decide +kernel)

theorem end582 : Excludes 13 6 29 0x2aab892604466745022301 :=
  early ThreeLayers.validThirteen 0x2aab892604466745022301 0xab892604466745022301 0 (0x2a,0,2,false,[2]) (by decide +kernel)

theorem end586 : Excludes 13 6 29 0x673936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x673936344a3a6a166aacbc9a3868785614132301 0x3936344a3a6a166aacbc9a3868785614132301 0 (0x67,20,20,true,[4]) (by decide +kernel)

theorem end587 : Excludes 13 6 29 0x7b3936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b3936344a3a6a166aacbc9a3868785614132301 0x3936344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,true,[4]) (by decide +kernel)

theorem end588 : Excludes 13 6 29 0x793936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x793936344a3a6a166aacbc9a3868785614132301 0x3936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,true,[4]) (by decide +kernel)

theorem end589 : Excludes 13 6 29 0x273936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x273936344a3a6a166aacbc9a3868785614132301 0x3936344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end590 : Excludes 13 6 29 0x293936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x293936344a3a6a166aacbc9a3868785614132301 0x3936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end591 : Excludes 13 6 29 0x2b3936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b3936344a3a6a166aacbc9a3868785614132301 0x3936344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end595 : Excludes 13 6 29 0x2b04464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b04464a8a688c6a166aacbc9a68785614132301 0x4464a8a688c6a166aacbc9a68785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end596 : Excludes 13 6 29 0x9b34464a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b34464a6a36166a3cacbc9a3868785614132301 0x34464a6a36166a3cacbc9a3868785614132301 0 (0x9b,20,20,true,[6]) (by decide +kernel)

theorem end598 (h : Pending) : Excludes 13 6 29 0x9b34464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x9b34464a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x38858b5b5a35155bba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end600 (h : Pending) : Excludes 13 6 29 0x3aab89466745022301 :=
  shadow 0x3aab89466745022301 false true 0x32301 0x89466745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end601 (h : Pending) : Excludes 13 6 29 0x136889672445022301 :=
  shadow 0x136889672445022301 true false 0x13340201 0x577856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end602 : Excludes 13 6 29 0x146889672445022301 :=
  early ThreeLayers.validThirteen 0x146889672445022301 0x6889672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end603 : Excludes 13 6 29 0x7b34464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b34464a6a36166aacbc9a3868785614132301 0x34464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[6]) (by decide +kernel)

theorem end604 (h : Pending) : Excludes 13 6 29 0x3aab8904466745022301 :=
  shadow 0x3aab8904466745022301 false true 0x32301 0x89466745 0xbcac2a1a0c false []
    h.p1 (by decide +kernel)

theorem end605 (h : Pending) : Excludes 13 6 29 0x4cab5889576745022301 :=
  shadow 0x4cab5889576745022301 false false 0x201 0x9a1778165634 0xab9b8b7b6b5b4c34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end606 : Excludes 13 6 29 0x5734464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5734464a6a36166aacbc9a3868785614132301 0x34464a6a36166aacbc9a3868785614132301 0 (0x57,20,20,true,[6]) (by decide +kernel)

theorem end607 (h : Pending) : Excludes 13 6 29 0x35bc9a78465634120201 :=
  shadow 0x35bc9a78465634120201 false false 0x201 0xab8967543412 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end608 : Excludes 13 6 29 0x79699c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x79699c49693936344a3a6a166aacbc9a3868785614132301 0x699c49693936344a3a6a166aacbc9a3868785614132301 0 (0x79,4,4,false,[]) (by decide +kernel)

theorem end609 (h : Pending) : Excludes 13 6 29 0x378aab6889672445022301 :=
  shadow 0x378aab6889672445022301 true false 0x13340201 0x799a577856 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end610 (h : Pending) : Excludes 13 6 29 0x68288c6b6a8a9a78462445022301 :=
  shadow 0x68288c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x27b94b 0xac9c8c7c6c false [6]
    h.p88 (by decide +kernel)

theorem end611 (h : Pending) : Excludes 13 6 29 0x47288b8a9a78462445022301 :=
  shadow 0x47288b8a9a78462445022301 false false 0x7a7989672445022301 0x27 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end612 (h : Pending) : Excludes 13 6 29 0x47288b6a8a9a78462445022301 :=
  shadow 0x47288b6a8a9a78462445022301 false false 0x7a7989672445022301 0x2749 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end613 : Excludes 13 6 29 0x7b36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b36344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,true,[4]) (by decide +kernel)

theorem end614 : Excludes 13 6 29 0x479c493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x479c493936344a3a6a166aacbc9a3868785614132301 0x9c493936344a3a6a166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end615 : Excludes 13 6 29 0x5c099c9bab89466745022301 :=
  shadow 0x5c099c9bab89466745022301 false false 0x5414132301 0x61ab688967 0x9b8a7b6a4c39281706 false [4]
    f12 (by decide +kernel)

theorem end616 : Excludes 13 6 29 0x24464a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x24464a8a8c6a166aacbc9a68785614132301 0x464a8a8c6a166aacbc9a68785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end617 : Excludes 13 6 29 0x1c9c9bab89466745022301 :=
  shadow 0x1c9c9bab89466745022301 false false 0x5414132301 0x8aab8967 0x8c7b6a59483726150c false [0]
    f12 (by decide +kernel)

theorem end618 : Excludes 13 6 29 0x1c9c9bab8904466745022301 :=
  shadow 0x1c9c9bab8904466745022301 false false 0x5414132301 0x8aab8967 0x8c7b6a59483726150c false []
    f12 (by decide +kernel)

theorem end621 (h : Pending) : Excludes 13 6 29 0x3bab6889672445022301 :=
  shadow 0x3bab6889672445022301 true false 0x13340201 0x9a577856 0xbc9a8a7a6a5a4a3a12 true [11]
    h.p3 (by decide +kernel)

theorem end622 : Excludes 13 6 29 0x9b464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b464a8a688c6a166aacbc9a68785614132301 0x464a8a688c6a166aacbc9a68785614132301 0 (0x9b,4,4,false,[]) (by decide +kernel)

theorem end625 : Excludes 13 6 29 0x2b36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b36344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end626 : Excludes 13 6 29 0x2736344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2736344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end627 (h : Pending) : Excludes 13 6 29 0x1bbc9a785634120201 :=
  shadow 0x1bbc9a785634120201 false false 0x201 0x9a78563412 0xbc1c false [1]
    h.p0 (by decide +kernel)

theorem end629 (h : Pending) : Excludes 13 6 29 0x48288c6b6a8a9a78462445022301 :=
  shadow 0x48288c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x274b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end630 (h : Pending) : Excludes 13 6 29 0x48288b8a9a78462445022301 :=
  shadow 0x48288b8a9a78462445022301 false false 0x7a7989672445022301 0x27 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end631 : Excludes 13 6 29 0x7b344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[4]) (by decide +kernel)

theorem end632 : Excludes 13 6 29 0x2b464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b464a8a688c6a166aacbc9a68785614132301 0x464a8a688c6a166aacbc9a68785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end633 (h : Pending) : Excludes 13 6 29 0x1bbc077a7989672445022301 :=
  shadow 0x1bbc077a7989672445022301 false false 0x7a7989672445022301 7 0xbc1c false [1]
    h.p88 (by decide +kernel)

theorem end634 (h : Pending) : Excludes 13 6 29 0x37ab6889672445022301 :=
  shadow 0x37ab6889672445022301 true false 0x13340201 0x9a577856 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end635 (h : Pending) : Excludes 13 6 29 0x66889672445022301 :=
  shadow 0x66889672445022301 false true 0x37576745132301 0 0xbcac9c6c58473c2c1707 false [2]
    h.p53 (by decide +kernel)

theorem end636 (h : Pending) : Excludes 13 6 29 0x3a6889672445022301 :=
  shadow 0x3a6889672445022301 true false 0x13340201 0x577856 0xbcac89796959493912 true [10]
    h.p3 (by decide +kernel)

theorem end637 (h : Pending) : Excludes 13 6 29 0x13ab8946672445022301 :=
  shadow 0x13ab8946672445022301 true false 0x13340201 0x9a783556 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end638 : Excludes 13 6 29 0x8aab5889576745022301 :=
  shadow 0x8aab5889576745022301 false false 0x36670335452301 0x89 0xbc9a897c685c4839281a0c false [0]
    f42 (by decide +kernel)

theorem end640 : Excludes 13 6 29 0x34bc9a78465634120201 :=
  early ThreeLayers.validThirteen 0x34bc9a78465634120201 0xbc9a78465634120201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end641 (h : Pending) : Excludes 13 6 29 0x4bbc9a785634120201 :=
  shadow 0x4bbc9a785634120201 false false 0x201 0x9a78563412 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end642 (h : Pending) : Excludes 13 6 29 0x13bc9a78462445022301 :=
  shadow 0x13bc9a78462445022301 true false 0x2445131201 0xab8967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end644 (h : Pending) : Excludes 13 6 29 0x2bbc9a7856340201 :=
  shadow 0x2bbc9a7856340201 false false 0x201 0x9a785634 0x2c1b0c false [0]
    h.p0 (by decide +kernel)

theorem end645 (h : Pending) : Excludes 13 6 29 0x1cab8946672445022301 :=
  shadow 0x1cab8946672445022301 false true 0xab89376735452301 0 0xac9c8b67574735251b0c false [0]
    h.p67 (by decide +kernel)

theorem end646 (h : Pending) : Excludes 13 6 29 0x15bc9a78144656340201 :=
  shadow 0x15bc9a78144656340201 false false 0x201 0xab8967144534 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end647 (h : Pending) : Excludes 13 6 29 0x3aab89672445022301 :=
  shadow 0x3aab89672445022301 false true 0x32301 0x89671445 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end648 (h : Pending) : Excludes 13 6 29 0x1bbc7a7989672445022301 :=
  shadow 0x1bbc7a7989672445022301 false false 0x7a7989672445022301 0 0xbc1c false [1]
    h.p88 (by decide +kernel)

theorem end649 (h : Pending) : Excludes 13 6 29 0x67aab7989671445132301 :=
  shadow 0x67aab7989671445132301 false true 0x201 0x699a6878562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end650 (h : Pending) : Excludes 13 6 29 0x2cab896745022301 :=
  shadow 0x2cab896745022301 false false 0x201 0x9a785634 0xab9b8b7b6b5b4b3b2c1b0c false [0]
    h.p0 (by decide +kernel)

theorem end651 (h : Pending) : Excludes 13 6 29 0x4cab8925576745022301 :=
  shadow 0x4cab8925576745022301 false false 0x201 0x9a7831165634 0xab9b8b7b6b5b4c34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end652 (h : Pending) : Excludes 13 6 29 0x68299bab8904466745022301 :=
  shadow 0x68299bab8904466745022301 false true 0x6376735452301 0x8689 0xbc897867584539281a0c false []
    h.p48 (by decide +kernel)

theorem end653 : Excludes 13 6 29 0x2bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x2bab892604466745022301 0xab892604466745022301 0 (0x2b,0,2,false,[2]) (by decide +kernel)

theorem end656 (h : Pending) : Excludes 13 6 29 0x9c088b8a9a78462445022301 :=
  shadow 0x9c088b8a9a78462445022301 false true 0x611545132301 0x388a8978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end657 (h : Pending) : Excludes 13 6 29 0x5aab89672445022301 :=
  shadow 0x5aab89672445022301 false true 0x32301 0x89674145 0xbcac4a35241a0c false [0]
    h.p1 (by decide +kernel)

theorem end658 (h : Pending) : Excludes 13 6 29 0x5bbc077a7989672445022301 :=
  shadow 0x5bbc077a7989672445022301 false false 0x7a7989672445022301 7 0xbc5c false [5]
    h.p88 (by decide +kernel)

theorem end659 (h : Pending) : Excludes 13 6 29 0x5bbc7a7989672445022301 :=
  shadow 0x5bbc7a7989672445022301 false false 0x7a7989672445022301 0 0xbc5c false [5]
    h.p88 (by decide +kernel)

theorem end660 (h : Pending) : Excludes 13 6 29 0x9c088b6a8a9a78462445022301 :=
  shadow 0x9c088b6a8a9a78462445022301 false true 0x611545132301 0x388a698978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end664 (h : Pending) : Excludes 13 6 29 0x9b6c36166aacbc9a3868785614132301 :=
  shadow 0x9b6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x5a35155bba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end665 (h : Pending) : Excludes 13 6 29 0x15bc9a78465634120201 :=
  shadow 0x15bc9a78465634120201 false false 0x201 0xab8967453412 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end666 : Excludes 13 6 29 0x677989672445022301 :=
  early ThreeLayers.validThirteen 0x677989672445022301 0x7989672445022301 0 (0x67,24,24,true,[9]) (by decide +kernel)

theorem end667 (h : Pending) : Excludes 13 6 29 0x35bc9a78462445022301 :=
  shadow 0x35bc9a78462445022301 true false 0x13340201 0xab896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end668 : Excludes 13 6 29 0x895b9bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x895b9bab8925576745022301 0x5b9bab8925576745022301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end670 (h : Pending) : Excludes 13 6 29 0x46bc9a58576745022301 :=
  shadow 0x46bc9a58576745022301 false true 0x201 0xab8927355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end671 (h : Pending) : Excludes 13 6 29 0x45bc9a0558576745022301 :=
  shadow 0x45bc9a0558576745022301 false true 0x201 0xab893227355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end672 : Excludes 13 6 29 0x9b04464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b04464a8a688c6a166aacbc9a68785614132301 0x4464a8a688c6a166aacbc9a68785614132301 0 (0x9b,4,4,false,[]) (by decide +kernel)

theorem end673 : Excludes 13 6 29 0x2739344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2739344a6a3a36166aacbc9a3868785614132301 0x39344a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end675 : Excludes 13 6 29 0x27344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end677 (h : Pending) : Excludes 13 6 29 0x19499c9bab8904466745022301 :=
  shadow 0x19499c9bab8904466745022301 false true 0xab944868785624022301 0 0xbc483a2b140c false []
    h.p116 (by decide +kernel)

theorem end678 : Excludes 13 6 29 0x8c499c9bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x8c499c9bab8904466745022301 0x499c9bab8904466745022301 0 (0x8c,26,26,true,[11]) (by decide +kernel)

theorem end681 : Excludes 13 6 29 0x25bc9a78155614132301 :=
  early ThreeLayers.validThirteen 0x25bc9a78155614132301 0xbc9a78155614132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end682 (h : Pending) : Excludes 13 6 29 0x46bc9a0558576745022301 :=
  shadow 0x46bc9a0558576745022301 false true 0x201 0xab893227355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end683 (h : Pending) : Excludes 13 6 29 0x9bbc9a785634120201 :=
  shadow 0x9bbc9a785634120201 false false 0x201 0x9a78563412 0xbcab9c false [9]
    h.p0 (by decide +kernel)

theorem end684 : Excludes 13 6 29 0x27bc9a1778155614132301 :=
  early ThreeLayers.validThirteen 0x27bc9a1778155614132301 0xbc9a1778155614132301 0 (0x27,2,3,false,[2]) (by decide +kernel)

theorem end685 (h : Pending) : Excludes 13 6 29 0x59099c9bab89466745022301 :=
  shadow 0x59099c9bab89466745022301 false true 0xab944868785624022301 0 0xbc8c7a6b5c4c37261508 false [4]
    h.p116 (by decide +kernel)

theorem end686 (h : Pending) : Excludes 13 6 29 0x5bbc9a0558576745022301 :=
  shadow 0x5bbc9a0558576745022301 false false 0x66335452301 0x9a78 0xbc7c675c4738271b0c false []
    h.p24 (by decide +kernel)

theorem end687 : Excludes 13 6 29 0x8c099c9bab89466745022301 :=
  early ThreeLayers.validThirteen 0x8c099c9bab89466745022301 0x99c9bab89466745022301 0 (0x8c,26,26,true,[11]) (by decide +kernel)

theorem end689 : Excludes 13 6 29 0x349c9bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x349c9bab8904466745022301 0x9c9bab8904466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end691 : Excludes 13 6 29 0x8c9c9bab89466745022301 :=
  early ThreeLayers.validThirteen 0x8c9c9bab89466745022301 0x9c9bab89466745022301 0 (0x8c,26,26,true,[11]) (by decide +kernel)

theorem end693 (h : Pending) : Excludes 13 6 29 0x9cab89466745022301 :=
  shadow 0x9cab89466745022301 false true 0x201 0x9a57785634 0xab9b8b7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end694 : Excludes 13 6 29 0x8c9c9bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x8c9c9bab8904466745022301 0x9c9bab8904466745022301 0 (0x8c,26,26,true,[11]) (by decide +kernel)

theorem end697 (h : Pending) : Excludes 13 6 29 0x9cab8904466745022301 :=
  shadow 0x9cab8904466745022301 false true 0x201 0x9a57785634 0xab9b8b7867564534231b0c false []
    h.p0 (by decide +kernel)

theorem end698 : Excludes 13 6 29 0x249c9bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x249c9bab8904466745022301 0x9c9bab8904466745022301 0 (0x24,4,4,false,[]) (by decide +kernel)

theorem end699 : Excludes 13 6 29 0x4aab8904466745022301 :=
  early ThreeLayers.validThirteen 0x4aab8904466745022301 0xab8904466745022301 0 (0x4a,0,4,false,[4]) (by decide +kernel)

theorem end700 : Excludes 13 6 29 0x4a9c9bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x4a9c9bab8904466745022301 0x9c9bab8904466745022301 0 (0x4a,0,4,false,[4]) (by decide +kernel)

theorem end702 : Excludes 13 6 29 0x34ab8904466745022301 :=
  early ThreeLayers.validThirteen 0x34ab8904466745022301 0xab8904466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end703 (h : Pending) : Excludes 13 6 29 0x8bab89466745022301 :=
  shadow 0x8bab89466745022301 false true 0x32301 0x68896745 0xbc897968574635241a0c false [0]
    h.p1 (by decide +kernel)

theorem end705 (h : Pending) : Excludes 13 6 29 0x9aab8904466745022301 :=
  shadow 0x9aab8904466745022301 false true 0x37576745132301 0x89 0xbcac9c67574737271707 false [9]
    h.p53 (by decide +kernel)

theorem end706 : Excludes 13 6 29 0x4bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x4bab8904466745022301 0xab8904466745022301 0 (0x4b,0,4,false,[4]) (by decide +kernel)

theorem end708 : Excludes 13 6 29 0x25bc9a1778155614132301 :=
  early ThreeLayers.validThirteen 0x25bc9a1778155614132301 0xbc9a1778155614132301 0 (0x25,2,3,false,[2]) (by decide +kernel)

theorem end709 : Excludes 13 6 29 0x368aab8926466745022301 :=
  shadow 0x368aab8926466745022301 false true 0x141545132301 0x688967 0xbc9c8a7c6a5c34251a0c false [0]
    f29 (by decide +kernel)

theorem end710 : Excludes 13 6 29 0x568aab8926466745022301 :=
  shadow 0x568aab8926466745022301 false true 0x141545132301 0x688967 0xbcac9a8c7a6c5c4c35251303 false [4]
    f29 (by decide +kernel)

theorem end711 : Excludes 13 6 29 0x24ab8904466745022301 :=
  early ThreeLayers.validThirteen 0x24ab8904466745022301 0xab8904466745022301 0 (0x24,4,4,false,[]) (by decide +kernel)

theorem end712 (h : Pending) : Excludes 13 6 29 0x8a6b9bab892604466745022301 :=
  shadow 0x8a6b9bab892604466745022301 false true 0x37576745132301 0x59a98915 0xbcac9a8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end713 (h : Pending) : Excludes 13 6 29 0x5bab6889672445022301 :=
  shadow 0x5bab6889672445022301 false true 0x6376735452301 0x89 0xbc7a6c5634271205 false [6]
    h.p48 (by decide +kernel)

theorem end714 (h : Pending) : Excludes 13 6 29 0x2a9bab8904466745022301 :=
  shadow 0x2a9bab8904466745022301 false true 0x6376735452301 0x89 0xbc8979685a453427120c false []
    h.p48 (by decide +kernel)

theorem end715 (h : Pending) : Excludes 13 6 29 0x1b8aab6889672445022301 :=
  shadow 0x1b8aab6889672445022301 false true 0x6376735452301 0x1889 0xbc89796959483a26160c false [0]
    h.p48 (by decide +kernel)

theorem end716 : Excludes 13 6 29 0x9b384804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b384804464a8a688c6a166aacbc9a68785614132301 0x384804464a8a688c6a166aacbc9a68785614132301 0 (0x9b,0,0,false,[]) (by decide +kernel)

theorem end718 : Excludes 13 6 29 0x279c493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x279c493936344a3a6a166aacbc9a3868785614132301 0x9c493936344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end719 : Excludes 13 6 29 0x7b9c493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b9c493936344a3a6a166aacbc9a3868785614132301 0x9c493936344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end720 (h : Pending) : Excludes 13 6 29 0x8a6c6b9bab892604466745022301 :=
  shadow 0x8a6c6b9bab892604466745022301 false true 0x37576745132301 0x5b59a98915 0xbcac9a8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end721 (h : Pending) : Excludes 13 6 29 0xacab892604466745022301 :=
  shadow 0xacab892604466745022301 false true 0x37576745132301 0x8915 0xbcac67574737271707 false [10]
    h.p53 (by decide +kernel)

theorem end722 (h : Pending) : Excludes 13 6 29 0x8a9bab892604466745022301 :=
  shadow 0x8a9bab892604466745022301 false true 0x37576745132301 0xa98915 0xbcac9a8c67574737271707 false [8]
    h.p53 (by decide +kernel)

theorem end723 : Excludes 13 6 29 0x799c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x799c49693936344a3a6a166aacbc9a3868785614132301 0x9c49693936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end724 (h : Pending) : Excludes 13 6 29 0x3aab892604466745022301 :=
  shadow 0x3aab892604466745022301 false true 0x32301 0x8916466745 0xbcac2a1a0c false []
    h.p1 (by decide +kernel)

theorem end725 (h : Pending) : Excludes 13 6 29 0x686c6b9bab892604466745022301 :=
  shadow 0x686c6b9bab892604466745022301 false true 0x37ab79896735452301 0x3a0a59 0xab9c786c564934271205 false [6]
    h.p80 (by decide +kernel)

theorem end726 (h : Pending) : Excludes 13 6 29 0x6c7aab7989672445022301 :=
  shadow 0x6c7aab7989672445022301 false false 0x201 0x199a1878355634 0xab9b8b7b6c564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end727 : Excludes 13 6 29 0x4b384804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b384804464a8a688c6a166aacbc9a68785614132301 0x384804464a8a688c6a166aacbc9a68785614132301 0 (0x4b,0,0,false,[]) (by decide +kernel)

theorem end728 : Excludes 13 6 29 0x78ab6889672445022301 :=
  early ThreeLayers.validThirteen 0x78ab6889672445022301 0xab6889672445022301 0 (0x78,8,8,false,[6]) (by decide +kernel)

theorem end729 (h : Pending) : Excludes 13 6 29 0x6bbc7a7989672445022301 :=
  shadow 0x6bbc7a7989672445022301 false false 0x7a7989672445022301 0 0xbc6c false [6]
    h.p88 (by decide +kernel)

theorem end730 (h : Pending) : Excludes 13 6 29 0x7cab6889672445022301 :=
  shadow 0x7cab6889672445022301 false true 0xab89376735452301 0 0xac9c8b7b6c5634271205 false [6]
    h.p67 (by decide +kernel)

theorem end731 (h : Pending) : Excludes 13 6 29 0x7aab6889672445022301 :=
  shadow 0x7aab6889672445022301 false true 0x32301 0x1889466745 0xbcac6a574635241a0c false [0]
    h.p1 (by decide +kernel)

theorem end732 (h : Pending) : Excludes 13 6 29 0x79bc8a9a78462445022301 :=
  shadow 0x79bc8a9a78462445022301 false true 0x611545132301 0xab9878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end733 (h : Pending) : Excludes 13 6 29 0x79bc6a8a9a78462445022301 :=
  shadow 0x79bc6a8a9a78462445022301 false true 0x611545132301 0xab689878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end734 (h : Pending) : Excludes 13 6 29 0x8a6c6b9bab8946672445022301 :=
  shadow 0x8a6c6b9bab8946672445022301 false true 0x17671545132301 0x1b19a989 0xbcac9a8c67574735251303 false [8]
    h.p52 (by decide +kernel)

theorem end735 (h : Pending) : Excludes 13 6 29 0x8a9bab8946672445022301 :=
  shadow 0x8a9bab8946672445022301 false true 0x17671545132301 0xa989 0xbcac9a8c67574735251303 false [8]
    h.p52 (by decide +kernel)

theorem end736 (h : Pending) : Excludes 13 6 29 0x4bbc9a78462445022301 :=
  shadow 0x4bbc9a78462445022301 false true 0x611545132301 0x9a78 0xbc5c4c35251303 false [4]
    h.p27 (by decide +kernel)

theorem end737 : Excludes 13 6 29 0x2c499c9bab8904466745022301 :=
  shadow 0x2c499c9bab8904466745022301 false false 0x2858576745022301 0x59a 0xab9b8c7a695b4c0c false []
    f77 (by decide +kernel)

theorem end738 : Excludes 13 6 29 0x4a299bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x4a299bab8904466745022301 0x299bab8904466745022301 0 (0x4a,0,4,false,[4]) (by decide +kernel)

theorem end740 (h : Pending) : Excludes 13 6 29 0x59ab6889672445022301 :=
  shadow 0x59ab6889672445022301 false true 0x6376735452301 0x89 0xbc9c8a7a6c5634271205 false [6]
    h.p48 (by decide +kernel)

theorem end743 (h : Pending) : Excludes 13 6 29 0x266889672445022301 :=
  shadow 0x266889672445022301 false true 0x37576745132301 0 0xbcac9c786c57483c27180c false [0]
    h.p53 (by decide +kernel)

theorem end744 (h : Pending) : Excludes 13 6 29 0x2c89466745022301 :=
  shadow 0x2c89466745022301 false false 0x201 0x78355634 0x8979695949392c190c false [0]
    h.p0 (by decide +kernel)

theorem end745 (h : Pending) : Excludes 13 6 29 0x5c6889672445022301 :=
  shadow 0x5c6889672445022301 false true 0x201 0x5778563134 0x89796959493423190c false [0]
    h.p0 (by decide +kernel)

theorem end746 (h : Pending) : Excludes 13 6 29 0x67077a7989672445022301 :=
  shadow 0x67077a7989672445022301 false true 0x32301 0x436889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end747 (h : Pending) : Excludes 13 6 29 0x677a7989672445022301 :=
  shadow 0x677a7989672445022301 false true 0x32301 0x6889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end748 : Excludes 13 6 29 0x4a9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x4a9bab892604466745022301 0x9bab892604466745022301 0 (0x4a,0,4,false,[4]) (by decide +kernel)

theorem end749 : Excludes 13 6 29 0x486b9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x486b9bab892604466745022301 0x6b9bab892604466745022301 0 (0x48,26,26,false,[4]) (by decide +kernel)

theorem end750 (h : Pending) : Excludes 13 6 29 0x2c8904466745022301 :=
  shadow 0x2c8904466745022301 false false 0x201 0x78355634 0x8979695949392c190c false []
    h.p0 (by decide +kernel)

theorem end751 : Excludes 13 6 29 0x79693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x79693936344a3a6a166aacbc9a3868785614132301 0x693936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,true,[4]) (by decide +kernel)

theorem end752 : Excludes 13 6 29 0x7949693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7949693936344a3a6a166aacbc9a3868785614132301 0x49693936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end754 (h : Pending) : Excludes 13 6 29 0x2c9bab89466745022301 :=
  shadow 0x2c9bab89466745022301 false false 0x201 0x8a9a78355634 0xab9b8b7b6b5b4b3b2c1b0c false [0]
    h.p0 (by decide +kernel)

theorem end757 (h : Pending) : Excludes 13 6 29 0x2c9bab8904466745022301 :=
  shadow 0x2c9bab8904466745022301 false false 0x201 0x8a9a78355634 0xab9b8b7b6b5b4b3b2c1b0c false []
    h.p0 (by decide +kernel)

theorem end758 (h : Pending) : Excludes 13 6 29 0x13ab8926466745022301 :=
  shadow 0x13ab8926466745022301 false true 0x201 0x9a7815355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end759 (h : Pending) : Excludes 13 6 29 0x57ab892604466745022301 :=
  shadow 0x57ab892604466745022301 false true 0x201 0x9a7851355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end760 (h : Pending) : Excludes 13 6 29 0x79088b8a9a78462445022301 :=
  shadow 0x79088b8a9a78462445022301 false true 0x611545132301 0x399a9878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end761 (h : Pending) : Excludes 13 6 29 0x798b8a9a78462445022301 :=
  shadow 0x798b8a9a78462445022301 false true 0x611545132301 0x9a9878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end762 (h : Pending) : Excludes 13 6 29 0x48ab477989672445022301 :=
  shadow 0x48ab477989672445022301 false true 0x201 0x9a725778355634 0xbcac9c786c584c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end763 (h : Pending) : Excludes 13 6 29 0x79088b6a8a9a78462445022301 :=
  shadow 0x79088b6a8a9a78462445022301 false true 0x611545132301 0x399a689878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end764 : Excludes 13 6 29 0x486c6b9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x486c6b9bab892604466745022301 0x6c6b9bab892604466745022301 0 (0x48,26,26,false,[4]) (by decide +kernel)

theorem end765 (h : Pending) : Excludes 13 6 29 0x89088b8a9a78462445022301 :=
  shadow 0x89088b8a9a78462445022301 false true 0x611545132301 0x388a8978 0xbcac9c8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end766 (h : Pending) : Excludes 13 6 29 0x89088b6a8a9a78462445022301 :=
  shadow 0x89088b6a8a9a78462445022301 false true 0x611545132301 0x388a698978 0xbcac9c8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end767 : Excludes 13 6 29 0x47299bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x47299bab8904466745022301 0x299bab8904466745022301 0 (0x47,0,0,false,[]) (by decide +kernel)

theorem end770 (h : Pending) : Excludes 13 6 29 0x24299bab89466745022301 :=
  shadow 0x24299bab89466745022301 false true 0x597989672545022301 0 0xbc8a7867564534291a0c false [0]
    h.p95 (by decide +kernel)

theorem end771 : Excludes 13 6 29 0x29699c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x29699c49693936344a3a6a166aacbc9a3868785614132301 0x699c49693936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end772 (h : Pending) : Excludes 13 6 29 0x2b8aab89466745022301 :=
  shadow 0x2b8aab89466745022301 false true 0x32301 0x8189466745 0xbc231a0c false [0]
    h.p1 (by decide +kernel)

theorem end773 (h : Pending) : Excludes 13 6 29 0x47bc8a9a78462445022301 :=
  shadow 0x47bc8a9a78462445022301 false true 0xab89376735452301 8 0xac8c6c564c34271205 false [4]
    h.p67 (by decide +kernel)

theorem end774 (h : Pending) : Excludes 13 6 29 0x47bc6a8a9a78462445022301 :=
  shadow 0x47bc6a8a9a78462445022301 false true 0xab89376735452301 0x3808 0xac8c6c564c34271205 false [4]
    h.p67 (by decide +kernel)

theorem end775 (h : Pending) : Excludes 13 6 29 0x478b8a9a78462445022301 :=
  shadow 0x478b8a9a78462445022301 false false 0x7a7989672445022301 0 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end776 (h : Pending) : Excludes 13 6 29 0x488b8a9a78462445022301 :=
  shadow 0x488b8a9a78462445022301 false false 0x7a7989672445022301 0 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end777 : Excludes 13 6 29 0x56ab8926466745022301 :=
  shadow 0x56ab8926466745022301 false true 0x141545132301 0x8967 0xbcac9a8c7a6c5c4c35251303 false [4]
    f29 (by decide +kernel)

theorem end782 (h : Pending) : Excludes 13 6 29 0x1cab8926466745022301 :=
  shadow 0x1cab8926466745022301 false true 0xab89376735452301 0 0xac9c8b574536271b0c false [0]
    h.p67 (by decide +kernel)

theorem end783 (h : Pending) : Excludes 13 6 29 0x1cab892604466745022301 :=
  shadow 0x1cab892604466745022301 false true 0xab89376735452301 0 0xac9c8b574536271b0c false []
    h.p67 (by decide +kernel)

theorem end784 (h : Pending) : Excludes 13 6 29 0x79088c6b6a8a9a78462445022301 :=
  shadow 0x79088c6b6a8a9a78462445022301 false true 0x611545132301 0x399b6a689878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end785 (h : Pending) : Excludes 13 6 29 0x67088c6b6a8a9a78462445022301 :=
  shadow 0x67088c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x7b94b 0xac9c8c7c6c false [6]
    h.p88 (by decide +kernel)

theorem end786 (h : Pending) : Excludes 13 6 29 0x46088c6b6a8a9a78462445022301 :=
  shadow 0x46088c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x74b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end787 (h : Pending) : Excludes 13 6 29 0x47088c6b6a8a9a78462445022301 :=
  shadow 0x47088c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x74b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end788 (h : Pending) : Excludes 13 6 29 0x47088b8a9a78462445022301 :=
  shadow 0x47088b8a9a78462445022301 false false 0x7a7989672445022301 7 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end789 (h : Pending) : Excludes 13 6 29 0x48088c6b6a8a9a78462445022301 :=
  shadow 0x48088c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x74b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end790 (h : Pending) : Excludes 13 6 29 0x48088b8a9a78462445022301 :=
  shadow 0x48088b8a9a78462445022301 false false 0x7a7989672445022301 7 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end791 : Excludes 13 6 29 0x25ab8926466745022301 :=
  early ThreeLayers.validThirteen 0x25ab8926466745022301 0xab8926466745022301 0 (0x25,6,6,false,[4]) (by decide +kernel)

theorem end792 (h : Pending) : Excludes 13 6 29 0x7c7a7989672445022301 :=
  shadow 0x7c7a7989672445022301 false false 0x4541132301 0x688967 0x9c8c786c594837261a0c false [0]
    h.p11 (by decide +kernel)

theorem end793 (h : Pending) : Excludes 13 6 29 0x798c6b6a8a9a78462445022301 :=
  shadow 0x798c6b6a8a9a78462445022301 false true 0x611545132301 0x9b6a689878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end794 (h : Pending) : Excludes 13 6 29 0x678c6b6a8a9a78462445022301 :=
  shadow 0x678c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0xb94b 0xac9c8c7c6c false [6]
    h.p88 (by decide +kernel)

theorem end795 (h : Pending) : Excludes 13 6 29 0x686c6b9bab8946672445022301 :=
  shadow 0x686c6b9bab8946672445022301 false true 0xab89376735452301 0x1a8a31 0xab897c6c5634271205 false [6]
    h.p67 (by decide +kernel)

theorem end796 (h : Pending) : Excludes 13 6 29 0x68ab477989672445022301 :=
  shadow 0x68ab477989672445022301 false true 0x201 0x9a725778355634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end797 (h : Pending) : Excludes 13 6 29 0x468c6b6a8a9a78462445022301 :=
  shadow 0x468c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x4b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end798 (h : Pending) : Excludes 13 6 29 0x478c6b6a8a9a78462445022301 :=
  shadow 0x478c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x4b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end799 : Excludes 13 6 29 0x4cab477989672445022301 :=
  shadow 0x4cab477989672445022301 false false 0x8225576745022301 0x9a 0xab9b7b685b483b2c1b0c false [0]
    f76 (by decide +kernel)

theorem end800 : Excludes 13 6 29 0x56ab892604466745022301 :=
  shadow 0x56ab892604466745022301 false true 0x141545132301 0x8967 0xbcac9a8c7a6c4535251c0c false []
    f29 (by decide +kernel)

theorem end801 (h : Pending) : Excludes 13 6 29 0x89088c6b6a8a9a78462445022301 :=
  shadow 0x89088c6b6a8a9a78462445022301 false true 0x611545132301 0x388b6a698978 0xbcac9c8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end802 (h : Pending) : Excludes 13 6 29 0x68088c6b6a8a9a78462445022301 :=
  shadow 0x68088c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x7b94b 0xac9c8c7c6c false [6]
    h.p88 (by decide +kernel)

theorem end803 (h : Pending) : Excludes 13 6 29 0x47088b6a8a9a78462445022301 :=
  shadow 0x47088b6a8a9a78462445022301 false false 0x7a7989672445022301 0x749 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end804 (h : Pending) : Excludes 13 6 29 0x48088b6a8a9a78462445022301 :=
  shadow 0x48088b6a8a9a78462445022301 false false 0x7a7989672445022301 0x749 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end805 (h : Pending) : Excludes 13 6 29 0x25099c9bab89466745022301 :=
  shadow 0x25099c9bab89466745022301 false false 0xa77989672545022301 0xa 0xbcac9a8c7b6c4c false [4]
    h.p93 (by decide +kernel)

theorem end806 : Excludes 13 6 29 0x2c099c9bab89466745022301 :=
  shadow 0x2c099c9bab89466745022301 false false 0x2858576745022301 0x59a 0xab9b8c7a695b4c false [4]
    f77 (by decide +kernel)

theorem end807 : Excludes 13 6 29 0x4c892604466745022301 :=
  early ThreeLayers.validThirteen 0x4c892604466745022301 0x892604466745022301 0 (0x4c,0,4,false,[4]) (by decide +kernel)

theorem end809 (h : Pending) : Excludes 13 6 29 0x2cab5889576745022301 :=
  shadow 0x2cab5889576745022301 false false 0x201 0x9a4778465634 0xab9b8b7b6b5b4b3b2c1b0c false [0]
    h.p0 (by decide +kernel)

theorem end810 (h : Pending) : Excludes 13 6 29 0x68ab8925576745022301 :=
  shadow 0x68ab8925576745022301 false true 0x201 0x9a7852355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end811 (h : Pending) : Excludes 13 6 29 0x5a299bab89466745022301 :=
  shadow 0x5a299bab89466745022301 false true 0x32301 0x499289166745 0xbcac4a35241a0c false [0]
    h.p1 (by decide +kernel)

theorem end812 : Excludes 13 6 29 0x27299bab89466745022301 :=
  early ThreeLayers.validThirteen 0x27299bab89466745022301 0x299bab89466745022301 0 (0x27,0,2,false,[0,2]) (by decide +kernel)

theorem end813 (h : Pending) : Excludes 13 6 29 0x5a299bab8904466745022301 :=
  shadow 0x5a299bab8904466745022301 false true 0x32301 0x499289166745 0xbcac4a35241a0c false []
    h.p1 (by decide +kernel)

theorem end814 (h : Pending) : Excludes 13 6 29 0x56bc9a78462445022301 :=
  shadow 0x56bc9a78462445022301 false true 0x4541132301 0xab8967 0xbcac9c8c7c6c4c3c2c1303 false [2]
    h.p11 (by decide +kernel)

theorem end815 (h : Pending) : Excludes 13 6 29 0x36bc9a78462445022301 :=
  shadow 0x36bc9a78462445022301 true false 0x2445131201 0xab8967 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end818 (h : Pending) : Excludes 13 6 29 0x5cbc277a7989672445022301 :=
  shadow 0x5cbc277a7989672445022301 true false 0x277a7989672445022301 0 0 true [12]
    h.p122 (by decide +kernel)

theorem end819 : Excludes 13 6 29 0x6739344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6739344a6a3a36166aacbc9a3868785614132301 0x39344a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,true,[4]) (by decide +kernel)

theorem end820 : Excludes 13 6 29 0x286c6b9bab8926466745022301 :=
  early ThreeLayers.validThirteen 0x286c6b9bab8926466745022301 0x6c6b9bab8926466745022301 0 (0x28,26,26,false,[2]) (by decide +kernel)

theorem end821 : Excludes 13 6 29 0x286c6b9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x286c6b9bab892604466745022301 0x6c6b9bab892604466745022301 0 (0x28,26,26,false,[2]) (by decide +kernel)

theorem end822 (h : Pending) : Excludes 13 6 29 0x45bc9a58576745022301 :=
  shadow 0x45bc9a58576745022301 false true 0x201 0xab8927355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end824 (h : Pending) : Excludes 13 6 29 0x696c6b9bab8946672445022301 :=
  shadow 0x696c6b9bab8946672445022301 false true 0x17671545132301 0x1b9bab89 0x7c6c574735251303 false [6]
    h.p52 (by decide +kernel)

theorem end825 (h : Pending) : Excludes 13 6 29 0x570334464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x570334464a6a6c36166aacbc9a3868785614132301 false true 0x201 0x36677279292b6242299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end826 (h : Pending) : Excludes 13 6 29 0x5b0334464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x5b0334464a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x338858a5a5b35155aab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end828 (h : Pending) : Excludes 13 6 29 0x5734464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x5734464a6a6c36166aacbc9a3868785614132301 false true 0x201 0x677279292b6242299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end829 (h : Pending) : Excludes 13 6 29 0x5b34464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x5b34464a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x38858a5a5b35155aab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end830 (h : Pending) : Excludes 13 6 29 0x9c288b8a9a78462445022301 :=
  shadow 0x9c288b8a9a78462445022301 false true 0x611545132301 0x588a8978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end831 (h : Pending) : Excludes 13 6 29 0x8c288b8a9a78462445022301 :=
  shadow 0x8c288b8a9a78462445022301 false false 0x4541132301 0x8a688967 0xbcac9c7a6a5b48392c1706 false []
    h.p11 (by decide +kernel)

theorem end832 (h : Pending) : Excludes 13 6 29 0x8c288b6a8a9a78462445022301 :=
  shadow 0x8c288b6a8a9a78462445022301 false false 0x4541132301 0xa38a688967 0xbcac9c7a6a5b48392c1706 false []
    h.p11 (by decide +kernel)

theorem end833 (h : Pending) : Excludes 13 6 29 0x9c288b6a8a9a78462445022301 :=
  shadow 0x9c288b6a8a9a78462445022301 false true 0x611545132301 0x588a698978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end835 : Excludes 13 6 29 0x9b0336344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b0336344a3a6a166a3cacbc9a3868785614132301 0x336344a3a6a166a3cacbc9a3868785614132301 0 (0x9b,20,20,true,[4]) (by decide +kernel)

theorem end837 : Excludes 13 6 29 0x9b36344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b36344a3a6a166a3cacbc9a3868785614132301 0x36344a3a6a166a3cacbc9a3868785614132301 0 (0x9b,20,20,true,[4]) (by decide +kernel)

theorem end838 : Excludes 13 6 29 0x299c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x299c49693936344a3a6a166aacbc9a3868785614132301 0x9c49693936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end839 (h : Pending) : Excludes 13 6 29 0xac9bab8946672445022301 :=
  shadow 0xac9bab8946672445022301 false true 0x17671545132301 0x9a89 0xbcac67574735251303 false [10]
    h.p52 (by decide +kernel)

theorem end840 (h : Pending) : Excludes 13 6 29 0x45acbc9a0558576745022301 :=
  shadow 0x45acbc9a0558576745022301 false true 0x201 0x9bab893227355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end841 (h : Pending) : Excludes 13 6 29 0x46bc077a7989672445022301 :=
  shadow 0x46bc077a7989672445022301 false true 0x6376735452301 0x9a68 0xbcab9c8b67574735251b0c false []
    h.p48 (by decide +kernel)

theorem end842 (h : Pending) : Excludes 13 6 29 0x46bc277a7989672445022301 :=
  shadow 0x46bc277a7989672445022301 false true 0x6376735452301 0x9a5668 0xbcab9c8b67574735251b0c false [0]
    h.p48 (by decide +kernel)

theorem end844 (h : Pending) : Excludes 13 6 29 0x46bc7a7989672445022301 :=
  shadow 0x46bc7a7989672445022301 false true 0x6376735452301 0x9a68 0xbcab9c8b67574735251b0c false [0]
    h.p48 (by decide +kernel)

theorem end845 : Excludes 13 6 29 0x4cbc9a78462445022301 :=
  shadow 0x4cbc9a78462445022301 false true 0x455614132301 0x9a78 0x6b5c453c231b0c false [0]
    f26 (by decide +kernel)

theorem end847 (h : Pending) : Excludes 13 6 29 0x470334464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x470334464a6a6c36166aacbc9a3868785614132301 false true 0x201 0x36677279292b6242299bab896047465634 0xbcac9c8c6c5c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end848 : Excludes 13 6 29 0x56ab8946672445022301 :=
  shadow 0x56ab8946672445022301 false true 0x141545132301 0x8967 0xbcac9a8c7a6c5c4c35251303 false [4]
    f29 (by decide +kernel)

theorem end849 (h : Pending) : Excludes 13 6 29 0x4bbc277a7989672445022301 :=
  shadow 0x4bbc277a7989672445022301 false false 0x7a7989672445022301 7 0xbc5b4c3b2c1b0c false [0]
    h.p88 (by decide +kernel)

theorem end850 : Excludes 13 6 29 0x4c288b8a9a78462445022301 :=
  shadow 0x4c288b8a9a78462445022301 false true 0x5414132301 0x377a798967 0xab9b8b7b6b5c3c231b0c false [0]
    f12 (by decide +kernel)

theorem end852 (h : Pending) : Excludes 13 6 29 0x47bc077a7989672445022301 :=
  shadow 0x47bc077a7989672445022301 false true 0x464868785624022301 0x9a 0xac9b8b7b6b5b46372c1508 false [2]
    h.p87 (by decide +kernel)

theorem end853 (h : Pending) : Excludes 13 6 29 0x4bbc077a7989672445022301 :=
  shadow 0x4bbc077a7989672445022301 false false 0x7a7989672445022301 0 0xbc5b4c3b2c1b0c false []
    h.p88 (by decide +kernel)

theorem end854 : Excludes 13 6 29 0x4c088b8a9a78462445022301 :=
  shadow 0x4c088b8a9a78462445022301 false true 0x5414132301 0x7a798967 0xab9b8b7b6b5c3c231b0c false []
    f12 (by decide +kernel)

theorem end855 (h : Pending) : Excludes 13 6 29 0x4bbc7a7989672445022301 :=
  shadow 0x4bbc7a7989672445022301 false false 0x7a7989672445022301 0 0xbc5b4c3b2c1b0c false [0]
    h.p88 (by decide +kernel)

theorem end856 (h : Pending) : Excludes 13 6 29 0x6cab8946672445022301 :=
  shadow 0x6cab8946672445022301 false true 0x611545132301 0x9a78 0xbcac9c8c7c6b5c453c231b0c false [0]
    h.p27 (by decide +kernel)

theorem end857 (h : Pending) : Excludes 13 6 29 0x6aab8946672445022301 :=
  shadow 0x6aab8946672445022301 false true 0x17671545132301 0x89 0xbc7c675c453c231a0c false [0]
    h.p52 (by decide +kernel)

theorem end859 (h : Pending) : Excludes 13 6 29 0x9cab8946672445022301 :=
  shadow 0x9cab8946672445022301 false true 0x201 0x9a5778355634 0xab9b8b7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end860 (h : Pending) : Excludes 13 6 29 0x9aab8946672445022301 :=
  shadow 0x9aab8946672445022301 false true 0x17671545132301 0x89 0xbcac9c67574735251303 false [9]
    h.p52 (by decide +kernel)

theorem end861 : Excludes 13 6 29 0x4c8b8a9a78462445022301 :=
  shadow 0x4c8b8a9a78462445022301 false true 0x5414132301 0x7a798967 0xab9b8b7b6b5c3c231b0c false [0]
    f12 (by decide +kernel)

theorem end862 : Excludes 13 6 29 0x4cab8947672445022301 :=
  shadow 0x4cab8947672445022301 false true 0x360335452301 0x9a78 0xbcac9c8c7c6b564635251b0c false [0]
    f20 (by decide +kernel)

theorem end863 (h : Pending) : Excludes 13 6 29 0x16ab8946672445022301 :=
  shadow 0x16ab8946672445022301 false true 0x611545132301 0x9a78 0xbcac9c8c7c5c453c230c false [0]
    h.p27 (by decide +kernel)

theorem end864 : Excludes 13 6 29 0x4c9a78462445022301 :=
  shadow 0x4c9a78462445022301 false true 0x5414132301 0x8967 0x9a8a7a6a5c3c231a0c false [0]
    f12 (by decide +kernel)

theorem end865 (h : Pending) : Excludes 13 6 29 0x47bc277a7989672445022301 :=
  shadow 0x47bc277a7989672445022301 false true 0x4668785624022301 0x9a 0xac9b8b7b6b5b46372c1508 false []
    h.p75 (by decide +kernel)

theorem end868 : Excludes 13 6 29 0x2949693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2949693936344a3a6a166aacbc9a3868785614132301 0x49693936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end871 : Excludes 13 6 29 0x29693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x29693936344a3a6a166aacbc9a3868785614132301 0x693936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end872 : Excludes 13 6 29 0x679c69493934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x679c69493934464a6a36166aacbc9a3868785614132301 0x9c69493934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end873 : Excludes 13 6 29 0x479c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x479c49693936344a3a6a166aacbc9a3868785614132301 0x9c49693936344a3a6a166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end874 : Excludes 13 6 29 0x249c49693936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x249c49693936344a3a6a166aacbc9a3868785614132301 0x9c49693936344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end875 : Excludes 13 6 29 0x6b38684804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b38684804464a8a688c6a166aacbc9a68785614132301 0x38684804464a8a688c6a166aacbc9a68785614132301 0 (0x6b,0,0,false,[]) (by decide +kernel)

theorem end876 : Excludes 13 6 29 0x479c693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x479c693934464a6a36166aacbc9a3868785614132301 0x9c693934464a6a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end877 : Excludes 13 6 29 0x2b0334464a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b0334464a6a6c36166aacbc9a3868785614132301 0x334464a6a6c36166aacbc9a3868785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end878 : Excludes 13 6 29 0x2b0336344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b0336344a3a6a166a3cacbc9a3868785614132301 0x336344a3a6a166a3cacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end879 : Excludes 13 6 29 0x2b34464a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b34464a6a6c36166aacbc9a3868785614132301 0x34464a6a6c36166aacbc9a3868785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end880 : Excludes 13 6 29 0x2b36344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b36344a3a6a166a3cacbc9a3868785614132301 0x36344a3a6a166a3cacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end882 : Excludes 13 6 29 0x3b38684804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3b38684804464a8a688c6a166aacbc9a68785614132301 0x38684804464a8a688c6a166aacbc9a68785614132301 0 (0x3b,0,0,false,[]) (by decide +kernel)

theorem end883 : Excludes 13 6 29 0x6b384804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b384804464a8a688c6a166aacbc9a68785614132301 0x384804464a8a688c6a166aacbc9a68785614132301 0 (0x6b,0,0,false,[]) (by decide +kernel)

theorem end884 : Excludes 13 6 29 0x679c493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x679c493936344a3a6a166aacbc9a3868785614132301 0x9c493936344a3a6a166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end885 : Excludes 13 6 29 0x796c3934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x796c3934464a6a36166aacbc9a3868785614132301 0x6c3934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end887 : Excludes 13 6 29 0x2a9bab8926466745022301 :=
  early ThreeLayers.validThirteen 0x2a9bab8926466745022301 0x9bab8926466745022301 0 (0x2a,0,2,false,[0,2]) (by decide +kernel)

theorem end888 : Excludes 13 6 29 0x286b9bab8926466745022301 :=
  early ThreeLayers.validThirteen 0x286b9bab8926466745022301 0x6b9bab8926466745022301 0 (0x28,26,26,false,[2]) (by decide +kernel)

theorem end891 : Excludes 13 6 29 0x2a9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x2a9bab892604466745022301 0x9bab892604466745022301 0 (0x2a,0,2,false,[2]) (by decide +kernel)

theorem end892 : Excludes 13 6 29 0x286b9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x286b9bab892604466745022301 0x6b9bab892604466745022301 0 (0x28,26,26,false,[2]) (by decide +kernel)

theorem end897 (h : Pending) : Excludes 13 6 29 0x9b36166aacbc9a3868785614132301 :=
  shadow 0x9b36166aacbc9a3868785614132301 false false 0x37576745132301 0x35155bba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end898 : Excludes 13 6 29 0x6b0336344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b0336344a3a6a166a3cacbc9a3868785614132301 0x336344a3a6a166a3cacbc9a3868785614132301 0 (0x6b,20,20,true,[4]) (by decide +kernel)

theorem end899 (h : Pending) : Excludes 13 6 29 0x48288b6a8a9a78462445022301 :=
  shadow 0x48288b6a8a9a78462445022301 false false 0x7a7989672445022301 0x2749 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end900 : Excludes 13 6 29 0x4b3438684804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b3438684804464a8a688c6a166aacbc9a68785614132301 0x3438684804464a8a688c6a166aacbc9a68785614132301 0 (0x4b,0,0,false,[]) (by decide +kernel)

theorem end901 : Excludes 13 6 29 0x6b3603344a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b3603344a6a3a36166a3cacbc9a3868785614132301 0x3603344a6a3a36166a3cacbc9a3868785614132301 0 (0x6b,0,0,false,[]) (by decide +kernel)

theorem end902 : Excludes 13 6 29 0x2639344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2639344a6a3a36166aacbc9a3868785614132301 0x39344a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end903 (h : Pending) : Excludes 13 6 29 0x6cab7989672445022301 :=
  shadow 0x6cab7989672445022301 false false 0x201 0x9a1878355634 0xab9b8b7b6c564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end906 : Excludes 13 6 29 0x8b4804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b4804464a8a688c6a166aacbc9a68785614132301 0x4804464a8a688c6a166aacbc9a68785614132301 0 (0x8b,0,0,false,[]) (by decide +kernel)

theorem end911 : Excludes 13 6 29 0x26384804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x26384804464a8a688c6a166aacbc9a68785614132301 0x384804464a8a688c6a166aacbc9a68785614132301 0 (0x26,0,0,false,[]) (by decide +kernel)

theorem end912 : Excludes 13 6 29 0x8b684804464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b684804464a8a688c6a166aacbc9a68785614132301 0x684804464a8a688c6a166aacbc9a68785614132301 0 (0x8b,0,0,false,[]) (by decide +kernel)

theorem end914 : Excludes 13 6 29 0x2603344a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2603344a6a3a36166a3cacbc9a3868785614132301 0x3344a6a3a36166a3cacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end915 : Excludes 13 6 29 0x4a9bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x4a9bab8904466745022301 0x9bab8904466745022301 0 (0x4a,0,4,false,[4]) (by decide +kernel)

theorem end919 : Excludes 13 6 29 0x4b464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b464a8a688c6a166aacbc9a68785614132301 0x464a8a688c6a166aacbc9a68785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end921 : Excludes 13 6 29 0x4b464a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b464a8a8c6a166aacbc9a68785614132301 0x464a8a8c6a166aacbc9a68785614132301 0 (0x4b,4,4,false,[4]) (by decide +kernel)

theorem end926 : Excludes 13 6 29 0x3734464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3734464a6a36166aacbc9a3868785614132301 0x34464a6a36166aacbc9a3868785614132301 0 (0x37,20,20,true,[6]) (by decide +kernel)

theorem end928 : Excludes 13 6 29 0x2336344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2336344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end929 (h : Pending) : Excludes 13 6 29 0x2166aacbc9a3868785614132301 :=
  shadow 0x2166aacbc9a3868785614132301 true false 0x488a9a784656340201 0x242b 0xac9b8c7b6b564b3612 true []
    h.p84 (by decide +kernel)

theorem end930 : Excludes 13 6 29 0x3736344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3736344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x37,4,4,false,[3]) (by decide +kernel)

theorem end931 : Excludes 13 6 29 0x243936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x243936344a3a6a166aacbc9a3868785614132301 0x3936344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end932 : Excludes 13 6 29 0x673934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x673934464a6a36166aacbc9a3868785614132301 0x3934464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end933 : Excludes 13 6 29 0x799c693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x799c693934464a6a36166aacbc9a3868785614132301 0x9c693934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end934 : Excludes 13 6 29 0x6b4604464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b4604464a8a688c6a166aacbc9a68785614132301 0x4604464a8a688c6a166aacbc9a68785614132301 0 (0x6b,0,0,false,[]) (by decide +kernel)

theorem end935 : Excludes 13 6 29 0x794939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x794939344a6a3a36166aacbc9a3868785614132301 0x4939344a6a3a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end936 : Excludes 13 6 29 0x296939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x296939344a6a3a36166aacbc9a3868785614132301 0x6939344a6a3a36166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end937 (h : Pending) : Excludes 13 6 29 0x38bc7a7989672445022301 :=
  shadow 0x38bc7a7989672445022301 false true 0x32301 0x9a7872671445 0xac9b8c2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end938 (h : Pending) : Excludes 13 6 29 0x58bc077a7989672445022301 :=
  shadow 0x58bc077a7989672445022301 true false 0x9a785624130201 0x527157 0xbcab9c6b4638271605 true [9]
    h.p51 (by decide +kernel)

theorem end939 (h : Pending) : Excludes 13 6 29 0x58bc7a7989672445022301 :=
  shadow 0x58bc7a7989672445022301 true false 0x9a785624130201 0x7157 0xbcab9c6b4638271605 true [9]
    h.p51 (by decide +kernel)

theorem end940 (h : Pending) : Excludes 13 6 29 0x38bc077a7989672445022301 :=
  shadow 0x38bc077a7989672445022301 false true 0x32301 0x9a7872671445 0xac9b8c2b1b0c false []
    h.p1 (by decide +kernel)

theorem end941 (h : Pending) : Excludes 13 6 29 0x38bc277a7989672445022301 :=
  shadow 0x38bc277a7989672445022301 false true 0x32301 0x9a177872671445 0xac9b8c2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end942 : Excludes 13 6 29 0x299c693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x299c693934464a6a36166aacbc9a3868785614132301 0x9c693934464a6a36166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end943 : Excludes 13 6 29 0x6b0334464a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b0334464a6a36166a3cacbc9a3868785614132301 0x334464a6a36166a3cacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end944 : Excludes 13 6 29 0x473936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x473936344a3a6a166aacbc9a3868785614132301 0x3936344a3a6a166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end945 : Excludes 13 6 29 0x294939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x294939344a6a3a36166aacbc9a3868785614132301 0x4939344a6a3a36166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end947 : Excludes 13 6 29 0x29493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x29493936344a3a6a166aacbc9a3868785614132301 0x493936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end951 (h : Pending) : Excludes 13 6 29 0x13bc7a7989672445022301 :=
  shadow 0x13bc7a7989672445022301 true false 0x13340201 0xab69687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end952 : Excludes 13 6 29 0x14bc7a7989672445022301 :=
  early ThreeLayers.validThirteen 0x14bc7a7989672445022301 0xbc7a7989672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end953 (h : Pending) : Excludes 13 6 29 0x35bc7a7989672445022301 :=
  shadow 0x35bc7a7989672445022301 true false 0x13340201 0xab69687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end954 : Excludes 13 6 29 0x799c493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x799c493936344a3a6a166aacbc9a3868785614132301 0x9c493936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end955 : Excludes 13 6 29 0x299c493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x299c493936344a3a6a166aacbc9a3868785614132301 0x9c493936344a3a6a166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end957 : Excludes 13 6 29 0x4739344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4739344a6a3a36166aacbc9a3868785614132301 0x39344a6a3a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end958 : Excludes 13 6 29 0x260334464a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x260334464a6a6c36166aacbc9a3868785614132301 0x334464a6a6c36166aacbc9a3868785614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end959 : Excludes 13 6 29 0x4b0336344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b0336344a3a6a166a3cacbc9a3868785614132301 0x336344a3a6a166a3cacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end960 : Excludes 13 6 29 0x6b04464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b04464a8a688c6a166aacbc9a68785614132301 0x4464a8a688c6a166aacbc9a68785614132301 0 (0x6b,4,4,false,[]) (by decide +kernel)

theorem end961 : Excludes 13 6 29 0x6b0334464a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b0334464a6a6c36166aacbc9a3868785614132301 0x334464a6a6c36166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end962 : Excludes 13 6 29 0x240336344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x240336344a3a6a166a3cacbc9a3868785614132301 0x336344a3a6a166a3cacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end971 : Excludes 13 6 29 0x2439344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2439344a6a3a36166aacbc9a3868785614132301 0x39344a6a3a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end972 : Excludes 13 6 29 0x8b04464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b04464a8a688c6a166aacbc9a68785614132301 0x4464a8a688c6a166aacbc9a68785614132301 0 (0x8b,4,4,false,[]) (by decide +kernel)

theorem end975 : Excludes 13 6 29 0x79693934464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x79693934464a6a36166aacbc9a3868785614132301 0x693934464a6a36166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end977 : Excludes 13 6 29 0x79493936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x79493936344a3a6a166aacbc9a3868785614132301 0x493936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end979 : Excludes 13 6 29 0x7939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7939344a6a3a36166aacbc9a3868785614132301 0x39344a6a3a36166aacbc9a3868785614132301 0 (0x79,20,20,true,[4]) (by decide +kernel)

theorem end980 : Excludes 13 6 29 0x7b39344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b39344a6a3a36166aacbc9a3868785614132301 0x39344a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[4]) (by decide +kernel)

theorem end983 : Excludes 13 6 29 0x2939344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2939344a6a3a36166aacbc9a3868785614132301 0x39344a6a3a36166aacbc9a3868785614132301 0 (0x29,2,2,false,[2]) (by decide +kernel)

theorem end984 : Excludes 13 6 29 0x4b04464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b04464a8a688c6a166aacbc9a68785614132301 0x4464a8a688c6a166aacbc9a68785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end985 : Excludes 13 6 29 0x2b39344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b39344a6a3a36166aacbc9a3868785614132301 0x39344a6a3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end986 : Excludes 13 6 29 0x794c3936344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x794c3936344a3a6a166aacbc9a3868785614132301 0x4c3936344a3a6a166aacbc9a3868785614132301 0 (0x79,20,20,false,[]) (by decide +kernel)

theorem end987 : Excludes 13 6 29 0x9b03344a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b03344a6a3a36166a3cacbc9a3868785614132301 0x3344a6a3a36166a3cacbc9a3868785614132301 0 (0x9b,20,20,true,[4]) (by decide +kernel)

theorem end989 (h : Pending) : Excludes 13 6 29 0x5bbc277a7989672445022301 :=
  shadow 0x5bbc277a7989672445022301 false false 0x7a7989672445022301 0x27 0xbc5c false [5]
    h.p88 (by decide +kernel)

theorem end990 (h : Pending) : Excludes 13 6 29 0x13bc277a7989672445022301 :=
  shadow 0x13bc277a7989672445022301 true false 0x13340201 0xab1669687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end993 : Excludes 13 6 29 0x14bc277a7989672445022301 :=
  early ThreeLayers.validThirteen 0x14bc277a7989672445022301 0xbc277a7989672445022301 0 (0x14,2,4,false,[0]) (by decide +kernel)

theorem end997 (h : Pending) : Excludes 13 6 29 0x2363a166aacbc9a68785614132301 :=
  shadow 0x2363a166aacbc9a68785614132301 true false 0x488a9a784656340201 0x84242b 0xac9b8b786b584b3812 true []
    h.p84 (by decide +kernel)

theorem end999 (h : Pending) : Excludes 13 6 29 0x28c363a166aacbc9a68785614132301 :=
  shadow 0x28c363a166aacbc9a68785614132301 true false 0x488a9a784656340201 0x6a84242b 0xac9b8b786b584b3812 true []
    h.p84 (by decide +kernel)

theorem end1009 (h : Pending) : Excludes 13 6 29 0x13bc077a7989672445022301 :=
  shadow 0x13bc077a7989672445022301 true false 0x13340201 0xab0669687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end1010 (h : Pending) : Excludes 13 6 29 0x1bbc277a7989672445022301 :=
  shadow 0x1bbc277a7989672445022301 false false 0x7a7989672445022301 0x27 0xbc1c false [1]
    h.p88 (by decide +kernel)

theorem end1011 (h : Pending) : Excludes 13 6 29 0x35bc277a7989672445022301 :=
  shadow 0x35bc277a7989672445022301 true false 0x13340201 0xab1669687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end1013 (h : Pending) : Excludes 13 6 29 0x35bc9a784656340201 :=
  shadow 0x35bc9a784656340201 false false 0x201 0xab89675434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end1014 (h : Pending) : Excludes 13 6 29 0x35bc077a7989672445022301 :=
  shadow 0x35bc077a7989672445022301 true false 0x13340201 0xab0669687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end1016 (h : Pending) : Excludes 13 6 29 0x13ab89672445022301 :=
  shadow 0x13ab89672445022301 true false 0x13340201 0x9a7856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end1018 : Excludes 13 6 29 0x14ab89672445022301 :=
  early ThreeLayers.validThirteen 0x14ab89672445022301 0xab89672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end1019 (h : Pending) : Excludes 13 6 29 0x17bc7a7989672445022301 :=
  shadow 0x17bc7a7989672445022301 false true 0xab89376735452301 8 0xac896c5634271c05 false [1]
    h.p67 (by decide +kernel)

theorem end1020 (h : Pending) : Excludes 13 6 29 0x3cab89672445022301 :=
  shadow 0x3cab89672445022301 true false 0x13340201 0x9a7856 0xab9b8b7b6b5b4b3b12 true [12]
    h.p3 (by decide +kernel)

theorem end1021 : Excludes 13 6 29 0x2c8926466745022301 :=
  early ThreeLayers.validThirteen 0x2c8926466745022301 0x8926466745022301 0 (0x2c,0,2,false,[0,2]) (by decide +kernel)

theorem end1022 (h : Pending) : Excludes 13 6 29 0x26bc9a58576745022301 :=
  shadow 0x26bc9a58576745022301 false true 0x32301 0xab89466745 0xbcac9c8c5745372c1504 false [2]
    h.p1 (by decide +kernel)

theorem end1023 (h : Pending) : Excludes 13 6 29 0x26bc9a0558576745022301 :=
  shadow 0x26bc9a0558576745022301 false true 0x32301 0xab8943466745 0xbcac9c8c5745372c1504 false [2]
    h.p1 (by decide +kernel)

theorem end1024 (h : Pending) : Excludes 13 6 29 0x57bc7a7989672445022301 :=
  shadow 0x57bc7a7989672445022301 false true 0xab89376735452301 8 0xac89675c34271205 false [5]
    h.p67 (by decide +kernel)

theorem end1025 (h : Pending) : Excludes 13 6 29 0x57bc077a7989672445022301 :=
  shadow 0x57bc077a7989672445022301 false true 0xab944868785624022301 0 0xac89795646372c1508 false [2]
    h.p116 (by decide +kernel)

theorem end1026 : Excludes 13 6 29 0x14bc077a7989672445022301 :=
  early ThreeLayers.validThirteen 0x14bc077a7989672445022301 0xbc077a7989672445022301 0 (0x14,2,4,false,[2]) (by decide +kernel)

theorem end1027 (h : Pending) : Excludes 13 6 29 0x5cab89672445022301 :=
  shadow 0x5cab89672445022301 false true 0x201 0x9a78563134 0xab9b8b7b6b5b4b34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1028 (h : Pending) : Excludes 13 6 29 0x7c077a7989672445022301 :=
  shadow 0x7c077a7989672445022301 false false 0x4541132301 0x688967 0x9c8c786c594837261a0c false []
    h.p11 (by decide +kernel)

theorem end1031 (h : Pending) : Excludes 13 6 29 0x17bc277a7989672445022301 :=
  shadow 0x17bc277a7989672445022301 false true 0xab944868785624022301 0 0xac9c897957463528140c false [0]
    h.p116 (by decide +kernel)

theorem end1032 (h : Pending) : Excludes 13 6 29 0x17bc077a7989672445022301 :=
  shadow 0x17bc077a7989672445022301 false false 0x465641132301 0x9a5778 0xac9b7c6c58473b25140c false []
    h.p25 (by decide +kernel)

theorem end1035 (h : Pending) : Excludes 13 6 29 0x35ab89672445022301 :=
  shadow 0x35ab89672445022301 true false 0x13340201 0x9a7856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end1036 : Excludes 13 6 29 0x2bbc9a1778155614132301 :=
  early ThreeLayers.validThirteen 0x2bbc9a1778155614132301 0xbc9a1778155614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end1037 : Excludes 13 6 29 0x2bbc9a78155614132301 :=
  early ThreeLayers.validThirteen 0x2bbc9a78155614132301 0xbc9a78155614132301 0 (0x2b,2,3,false,[1,2]) (by decide +kernel)

theorem end1039 : Excludes 13 6 29 0x2c892604466745022301 :=
  early ThreeLayers.validThirteen 0x2c892604466745022301 0x892604466745022301 0 (0x2c,0,2,false,[2]) (by decide +kernel)

theorem end1041 (h : Pending) : Excludes 13 6 29 0x58bc277a7989672445022301 :=
  shadow 0x58bc277a7989672445022301 true false 0x9a785624130201 0x727157 0xbcab9c6b4638271605 true [9]
    h.p51 (by decide +kernel)

theorem end1042 (h : Pending) : Excludes 13 6 29 0x57bc277a7989672445022301 :=
  shadow 0x57bc277a7989672445022301 false false 0x4541132301 0xab688967 0xbcac8c785848392c1706 false []
    h.p11 (by decide +kernel)

theorem end1043 : Excludes 13 6 29 0x23344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end1044 : Excludes 13 6 29 0x37344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x37,4,4,false,[3]) (by decide +kernel)

theorem end1045 (h : Pending) : Excludes 13 6 29 0x5bbc9a1778155614132301 :=
  shadow 0x5bbc9a1778155614132301 false false 0x66335452301 0x9a78 0x6b4535241c02 false []
    h.p24 (by decide +kernel)

theorem end1046 (h : Pending) : Excludes 13 6 29 0x25bc9a58576745022301 :=
  shadow 0x25bc9a58576745022301 false false 0x66335452301 0x9a78 0xbcab9c8b7c6c564c3b2c1b0c false [0]
    h.p24 (by decide +kernel)

theorem end1047 (h : Pending) : Excludes 13 6 29 0x5bbc9a78155614132301 :=
  shadow 0x5bbc9a78155614132301 false false 0x66335452301 0x9a78 0x6b4535241c02 false [1]
    h.p24 (by decide +kernel)

theorem end1048 (h : Pending) : Excludes 13 6 29 0x57bc9a1778155614132301 :=
  shadow 0x57bc9a1778155614132301 false false 0x66335452301 0x9a78 0xac9b8c7b6b4535241c02 false []
    h.p24 (by decide +kernel)

theorem end1049 : Excludes 13 6 29 0x26ab8925576745022301 :=
  early ThreeLayers.validThirteen 0x26ab8925576745022301 0xab8925576745022301 0 (0x26,0,2,false,[0,2]) (by decide +kernel)

theorem end1051 : Excludes 13 6 29 0x3b3aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b3aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x3b,4,4,false,[]) (by decide +kernel)

theorem end1052 : Excludes 13 6 29 0x3b366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x3b,16,4,false,[]) (by decide +kernel)

theorem end1059 (h : Pending) : Excludes 13 6 29 0x13099c9bab89466745022301 :=
  shadow 0x13099c9bab89466745022301 false true 0x201 0x8b8a9a78355634 0xbcac9c8c7c6c5c4c3c120c false []
    h.p0 (by decide +kernel)

theorem end1060 (h : Pending) : Excludes 13 6 29 0x57499c9bab8904466745022301 :=
  shadow 0x57499c9bab8904466745022301 false true 0x201 0x388b8a9a78355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end1061 (h : Pending) : Excludes 13 6 29 0x139c9bab89466745022301 :=
  shadow 0x139c9bab89466745022301 false true 0x201 0x8b8a9a78355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1062 (h : Pending) : Excludes 13 6 29 0x579c9bab8904466745022301 :=
  shadow 0x579c9bab8904466745022301 false true 0x201 0x8b8a9a78355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end1063 : Excludes 13 6 29 0x56499c9bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x56499c9bab8904466745022301 0x499c9bab8904466745022301 0 (0x56,6,6,false,[]) (by decide +kernel)

theorem end1064 : Excludes 13 6 29 0x12099c9bab89466745022301 :=
  early ThreeLayers.validThirteen 0x12099c9bab89466745022301 0x99c9bab89466745022301 0 (0x12,2,2,false,[]) (by decide +kernel)

theorem end1065 (h : Pending) : Excludes 13 6 29 0x9bbc9a1778155614132301 :=
  shadow 0x9bbc9a1778155614132301 false false 0x66335452301 0x9a0778 0xbcab9c564535241202 false [9]
    h.p24 (by decide +kernel)

theorem end1066 (h : Pending) : Excludes 13 6 29 0x5bbc9a58576745022301 :=
  shadow 0x5bbc9a58576745022301 false false 0x66335452301 0x9a78 0xbc7c675c4738271b0c false [0]
    h.p24 (by decide +kernel)

theorem end1067 : Excludes 13 6 29 0x569c9bab89466745022301 :=
  early ThreeLayers.validThirteen 0x569c9bab89466745022301 0x9c9bab89466745022301 0 (0x56,6,6,false,[4]) (by decide +kernel)

theorem end1068 : Excludes 13 6 29 0x569c9bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x569c9bab8904466745022301 0x9c9bab8904466745022301 0 (0x56,6,6,false,[]) (by decide +kernel)

theorem end1069 : Excludes 13 6 29 0x56099c9bab89466745022301 :=
  early ThreeLayers.validThirteen 0x56099c9bab89466745022301 0x99c9bab89466745022301 0 (0x56,6,6,false,[4]) (by decide +kernel)

theorem end1070 (h : Pending) : Excludes 13 6 29 0x3a499c9bab8904466745022301 :=
  shadow 0x3a499c9bab8904466745022301 false true 0x32301 0x499a9289466745 0xac2b1b0c false []
    h.p1 (by decide +kernel)

theorem end1071 (h : Pending) : Excludes 13 6 29 0x3a099c9bab89466745022301 :=
  shadow 0x3a099c9bab89466745022301 false true 0x32301 0x9a9289466745 0xac2b1b0c false []
    h.p1 (by decide +kernel)

theorem end1072 (h : Pending) : Excludes 13 6 29 0x19099c9bab89466745022301 :=
  shadow 0x19099c9bab89466745022301 false false 0x4541132301 0x8aab8967 0x8c7b6a59483726140c false []
    h.p11 (by decide +kernel)

theorem end1073 : Excludes 13 6 29 0x56ab89466745022301 :=
  early ThreeLayers.validThirteen 0x56ab89466745022301 0xab89466745022301 0 (0x56,6,6,false,[4]) (by decide +kernel)

theorem end1074 : Excludes 13 6 29 0x56ab8904466745022301 :=
  early ThreeLayers.validThirteen 0x56ab8904466745022301 0xab8904466745022301 0 (0x56,6,6,false,[]) (by decide +kernel)

theorem end1075 (h : Pending) : Excludes 13 6 29 0x3a9c9bab89466745022301 :=
  shadow 0x3a9c9bab89466745022301 false true 0x32301 0x9a9289466745 0xac2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end1076 (h : Pending) : Excludes 13 6 29 0x69bc9a58576745022301 :=
  shadow 0x69bc9a58576745022301 false true 0x201 0xab8927355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1077 (h : Pending) : Excludes 13 6 29 0x3a9c9bab8904466745022301 :=
  shadow 0x3a9c9bab8904466745022301 false true 0x32301 0x9a9289466745 0xac2b1b0c false []
    h.p1 (by decide +kernel)

theorem end1078 (h : Pending) : Excludes 13 6 29 0x5a099c9bab89466745022301 :=
  shadow 0x5a099c9bab89466745022301 false true 0x32301 0x9a9289166745 0xac4b35241b0c false []
    h.p1 (by decide +kernel)

theorem end1079 (h : Pending) : Excludes 13 6 29 0x69bc9a0558576745022301 :=
  shadow 0x69bc9a0558576745022301 false true 0x201 0xab893227355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1080 (h : Pending) : Excludes 13 6 29 0x199c9bab89466745022301 :=
  shadow 0x199c9bab89466745022301 false true 0xaab79896735452301 0 0xbcab8c7867564934231c05 false [1]
    h.p78 (by decide +kernel)

theorem end1081 (h : Pending) : Excludes 13 6 29 0x1cab89466745022301 :=
  shadow 0x1cab89466745022301 false true 0x201 0x9a78355634 0xab9b8b7b6b5b4b3b120c false [0]
    h.p0 (by decide +kernel)

theorem end1082 (h : Pending) : Excludes 13 6 29 0x9bbc9a7856340201 :=
  shadow 0x9bbc9a7856340201 false false 0x201 0x9a785634 0xbcab9c false [9]
    h.p0 (by decide +kernel)

theorem end1083 (h : Pending) : Excludes 13 6 29 0x1cab8904466745022301 :=
  shadow 0x1cab8904466745022301 false true 0x201 0x9a78355634 0xab9b8b7b6b5b4b3b120c false []
    h.p0 (by decide +kernel)

theorem end1084 (h : Pending) : Excludes 13 6 29 0x57099c9bab89466745022301 :=
  shadow 0x57099c9bab89466745022301 false true 0x201 0x388b8a9a78355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1085 (h : Pending) : Excludes 13 6 29 0x7bbc9a1778155614132301 :=
  shadow 0x7bbc9a1778155614132301 false false 0x66335452301 0x9a0778 0xbc7c564535241202 false [7]
    h.p24 (by decide +kernel)

theorem end1086 (h : Pending) : Excludes 13 6 29 0x35499c9bab8904466745022301 :=
  shadow 0x35499c9bab8904466745022301 false true 0x201 0x188b8a9a78155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end1087 (h : Pending) : Excludes 13 6 29 0x13ab89466745022301 :=
  shadow 0x13ab89466745022301 false true 0x201 0x9a78355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1088 (h : Pending) : Excludes 13 6 29 0x57ab8904466745022301 :=
  shadow 0x57ab8904466745022301 false true 0x201 0x9a78355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end1090 : Excludes 13 6 29 0x4c8904466745022301 :=
  early ThreeLayers.validThirteen 0x4c8904466745022301 0x8904466745022301 0 (0x4c,0,4,false,[4]) (by decide +kernel)

theorem end1091 (h : Pending) : Excludes 13 6 29 0x25499c9bab8904466745022301 :=
  shadow 0x25499c9bab8904466745022301 false false 0xa77989672545022301 0xa 0xbcac9a8c7b6c4c0c false []
    h.p93 (by decide +kernel)

theorem end1092 (h : Pending) : Excludes 13 6 29 0x7c277a7989672445022301 :=
  shadow 0x7c277a7989672445022301 false false 0x4541132301 0x688967 0xac8c785a48392c1706 false []
    h.p11 (by decide +kernel)

theorem end1093 : Excludes 13 6 29 0x5abc277a7989672445022301 :=
  shadow 0x5abc277a7989672445022301 false false 0x5414132301 0xab688967 0xbcac8c48392c1706 false []
    f12 (by decide +kernel)

theorem end1098 (h : Pending) : Excludes 13 6 29 0x6c7bab7989672445022301 :=
  shadow 0x6c7bab7989672445022301 false false 0x201 0x1a9a1878355634 0xab9b8b7b6c564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1099 (h : Pending) : Excludes 13 6 29 0xac7bab7989672445022301 :=
  shadow 0xac7bab7989672445022301 false false 0x7a7989672445022301 0 0xbcac false [10]
    h.p88 (by decide +kernel)

theorem end1100 (h : Pending) : Excludes 13 6 29 0x6c277bab7989672445022301 :=
  shadow 0x6c277bab7989672445022301 false false 0x201 0x311a9a1878355634 0xab9b8b7b6c564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1101 (h : Pending) : Excludes 13 6 29 0xac277bab7989672445022301 :=
  shadow 0xac277bab7989672445022301 false false 0x7a7989672445022301 0x27 0xbcac false [10]
    h.p88 (by decide +kernel)

theorem end1102 (h : Pending) : Excludes 13 6 29 0x6c077bab7989672445022301 :=
  shadow 0x6c077bab7989672445022301 false false 0x201 0x1a9a1878355634 0xab9b8b7b6c564534231b0c false []
    h.p0 (by decide +kernel)

theorem end1103 (h : Pending) : Excludes 13 6 29 0xac077bab7989672445022301 :=
  shadow 0xac077bab7989672445022301 false false 0x7a7989672445022301 7 0xbcac false [10]
    h.p88 (by decide +kernel)

theorem end1104 (h : Pending) : Excludes 13 6 29 0x6cbc077a7989672445022301 :=
  shadow 0x6cbc077a7989672445022301 true false 0x77a7989672445022301 0 0 true [12]
    h.p121 (by decide +kernel)

theorem end1105 (h : Pending) : Excludes 13 6 29 0x6cbc277a7989672445022301 :=
  shadow 0x6cbc277a7989672445022301 true false 0x277a7989672445022301 0 0 true [12]
    h.p122 (by decide +kernel)

theorem end1108 (h : Pending) : Excludes 13 6 29 0xbc7aab7989672445022301 :=
  shadow 0xbc7aab7989672445022301 false true 0xab89376735452301 8 0xac897c675634271205 false [7]
    h.p67 (by decide +kernel)

theorem end1109 (h : Pending) : Excludes 13 6 29 0x7cbc7a7989672445022301 :=
  shadow 0x7cbc7a7989672445022301 false true 0xab89376735452301 8 0xac897c675634271205 false [7]
    h.p67 (by decide +kernel)

theorem end1110 (h : Pending) : Excludes 13 6 29 0x8cbc7a7989672445022301 :=
  shadow 0x8cbc7a7989672445022301 true false 0x9a785624130201 0x7957 0x9c8a7b6b5a4938271605 true [9]
    h.p51 (by decide +kernel)

theorem end1111 (h : Pending) : Excludes 13 6 29 0x8b7aab7989672445022301 :=
  shadow 0x8b7aab7989672445022301 true false 0x9a785624130201 0x7957 0xbc9c8a7a5a4938271605 true [9]
    h.p51 (by decide +kernel)

theorem end1112 (h : Pending) : Excludes 13 6 29 0x7cbc077a7989672445022301 :=
  shadow 0x7cbc077a7989672445022301 true false 0x77a7989672445022301 0 0 true [12]
    h.p121 (by decide +kernel)

theorem end1113 (h : Pending) : Excludes 13 6 29 0x7cbc277a7989672445022301 :=
  shadow 0x7cbc277a7989672445022301 true false 0x277a7989672445022301 0 0 true [12]
    h.p122 (by decide +kernel)

theorem end1114 (h : Pending) : Excludes 13 6 29 0x7c277bab7989672445022301 :=
  shadow 0x7c277bab7989672445022301 false false 0x611545132301 0x799a78 0x9a8c675b493a2c1807 false []
    h.p27 (by decide +kernel)

theorem end1115 : Excludes 13 6 29 0xabbc277a7989672445022301 :=
  shadow 0xabbc277a7989672445022301 false false 0x455614132301 0x71799a78 0xab9b8b7b6c5a4938271b0c false [0]
    f26 (by decide +kernel)

theorem end1116 : Excludes 13 6 29 0x6abc277a7989672445022301 :=
  early ThreeLayers.validThirteen 0x6abc277a7989672445022301 0xbc277a7989672445022301 0 (0x6a,24,24,true,[9]) (by decide +kernel)

theorem end1119 (h : Pending) : Excludes 13 6 29 0x6b277a7989672445022301 :=
  shadow 0x6b277a7989672445022301 false true 0x32301 0x636889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end1120 (h : Pending) : Excludes 13 6 29 0x7c077bab7989672445022301 :=
  shadow 0x7c077bab7989672445022301 false false 0x611545132301 0x799a78 0xbcac9c8c7c6c5a4938271b0c false []
    h.p27 (by decide +kernel)

theorem end1121 : Excludes 13 6 29 0x6abc077a7989672445022301 :=
  early ThreeLayers.validThirteen 0x6abc077a7989672445022301 0xbc077a7989672445022301 0 (0x6a,24,24,true,[9]) (by decide +kernel)

theorem end1122 : Excludes 13 6 29 0xabbc077a7989672445022301 :=
  shadow 0xabbc077a7989672445022301 false false 0x455614132301 0x799a78 0xab9b8b7b6c5a4938271b0c false []
    f26 (by decide +kernel)

theorem end1124 (h : Pending) : Excludes 13 6 29 0x6c077a7989672445022301 :=
  shadow 0x6c077a7989672445022301 false false 0x201 0x191878355634 0x9a8a7a6c564534231a0c false []
    h.p0 (by decide +kernel)

theorem end1125 : Excludes 13 6 29 0x6abc7a7989672445022301 :=
  early ThreeLayers.validThirteen 0x6abc7a7989672445022301 0xbc7a7989672445022301 0 (0x6a,24,24,true,[9]) (by decide +kernel)

theorem end1126 : Excludes 13 6 29 0xabbc7a7989672445022301 :=
  shadow 0xabbc7a7989672445022301 false false 0x455614132301 0x799a78 0xab9b8b7b6c5a4938271b0c false [0]
    f26 (by decide +kernel)

theorem end1127 : Excludes 13 6 29 0xac7aab7989672445022301 :=
  shadow 0xac7aab7989672445022301 false false 0x360335452301 0x799a78 0x9a897c675a4938271b0c false [0]
    f20 (by decide +kernel)

theorem end1128 : Excludes 13 6 29 0x6a7aab7989672445022301 :=
  early ThreeLayers.validThirteen 0x6a7aab7989672445022301 0x7aab7989672445022301 0 (0x6a,24,24,true,[9]) (by decide +kernel)

theorem end1129 (h : Pending) : Excludes 13 6 29 0x6b7a7989672445022301 :=
  shadow 0x6b7a7989672445022301 false true 0x32301 0x6889466745 0xbcac896c594837261504 false [6]
    h.p1 (by decide +kernel)

theorem end1130 (h : Pending) : Excludes 13 6 29 0x7cab89672445022301 :=
  shadow 0x7cab89672445022301 false true 0x201 0x9a78355634 0xab9b8b7b6b564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1131 (h : Pending) : Excludes 13 6 29 0x6bab89672445022301 :=
  shadow 0x6bab89672445022301 false true 0x32301 0x89466745 0xbc67574635241a0c false [0]
    h.p1 (by decide +kernel)

theorem end1134 (h : Pending) : Excludes 13 6 29 0x77aab7989672445022301 :=
  shadow 0x77aab7989672445022301 true false 0x5566745022301 0x2889 0xbc9c796a5948 true [9]
    h.p58 (by decide +kernel)

theorem end1135 (h : Pending) : Excludes 13 6 29 0x277aab7989672445022301 :=
  shadow 0x277aab7989672445022301 false true 0x597989672545022301 0 0xbcac9c8a786a584736291a0c false [0]
    h.p95 (by decide +kernel)

theorem end1137 : Excludes 13 6 29 0x234c36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x234c36344a3a6a166aacbc9a3868785614132301 0x4c36344a3a6a166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end1138 (h : Pending) : Excludes 13 6 29 0x5c277bab7989672445022301 :=
  shadow 0x5c277bab7989672445022301 false false 0xab89376735452301 8 0xbcac9a796c5a48392c false []
    h.p67 (by decide +kernel)

theorem end1141 (h : Pending) : Excludes 13 6 29 0x58277bab7989672445022301 :=
  shadow 0x58277bab7989672445022301 false true 0x32301 0x47798972674145 0xbcac9a8c4a35241a0c false [0]
    h.p1 (by decide +kernel)

theorem end1142 (h : Pending) : Excludes 13 6 29 0x5a277bab7989672445022301 :=
  shadow 0x5a277bab7989672445022301 false false 0x7a7989672445022301 0x27 0xbcac5c false [5]
    h.p88 (by decide +kernel)

theorem end1143 (h : Pending) : Excludes 13 6 29 0x57277bab7989672445022301 :=
  shadow 0x57277bab7989672445022301 false false 0x611545132301 0x799a78 0xbc9a8c786756493a2c1807 false []
    h.p27 (by decide +kernel)

theorem end1144 (h : Pending) : Excludes 13 6 29 0x5c277a7989672445022301 :=
  shadow 0x5c277a7989672445022301 false true 0x201 0x36696878563134 0x9a8a7a6a5a4a34231a0c false [0]
    h.p0 (by decide +kernel)

theorem end1145 (h : Pending) : Excludes 13 6 29 0x57277a7989672445022301 :=
  shadow 0x57277a7989672445022301 false false 0x4541132301 0x688967 0xbcac8c785848392c1706 false []
    h.p11 (by decide +kernel)

theorem end1146 (h : Pending) : Excludes 13 6 29 0x58277a7989672445022301 :=
  shadow 0x58277a7989672445022301 false true 0x32301 0x477872674145 0xbcac8c493524190c false [0]
    h.p1 (by decide +kernel)

theorem end1150 : Excludes 13 6 29 0x4c04466745022301 :=
  early ThreeLayers.validThirteen 0x4c04466745022301 0x4466745022301 0 (0x4c,0,4,false,[4]) (by decide +kernel)

theorem end1151 (h : Pending) : Excludes 13 6 29 0x13277a7989672445022301 :=
  shadow 0x13277a7989672445022301 true false 0x13340201 0x1669687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end1152 (h : Pending) : Excludes 13 6 29 0x13277bab7989672445022301 :=
  shadow 0x13277bab7989672445022301 true false 0x13340201 0x166a9a687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end1154 (h : Pending) : Excludes 13 6 29 0x236166aacbc9a3868785614132301 :=
  shadow 0x236166aacbc9a3868785614132301 true false 0x488a9a784656340201 0x64242b 0xac9b8c7b6b564b3612 true []
    h.p84 (by decide +kernel)

theorem end1155 (h : Pending) : Excludes 13 6 29 0x236166a3cacbc9a3868785614132301 :=
  shadow 0x236166a3cacbc9a3868785614132301 true false 0x488a9a784656340201 0x64246a2b 0xac9b8c7b6b564b3612 true []
    h.p84 (by decide +kernel)

theorem end1156 : Excludes 13 6 29 0x3b388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3b388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (0x3b,16,4,false,[]) (by decide +kernel)

theorem end1157 (h : Pending) : Excludes 13 6 29 0x3b6c36166aacbc9a3868785614132301 :=
  shadow 0x3b6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x5b35155aab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end1158 (h : Pending) : Excludes 13 6 29 0x35363a166aacbc9a68785614132301 :=
  shadow 0x35363a166aacbc9a68785614132301 false true 0x201 0x626942299bab8947465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end1159 (h : Pending) : Excludes 13 6 29 0x2166aacbc9a68785614132301 :=
  shadow 0x2166aacbc9a68785614132301 true false 0x488a9a784656340201 0x242b 0xbcab9c8b7c6b5c4b3c12 true [3]
    h.p84 (by decide +kernel)

theorem end1160 (h : Pending) : Excludes 13 6 29 0x28c166aacbc9a68785614132301 :=
  shadow 0x28c166aacbc9a68785614132301 true false 0x488a9a784656340201 0x6a242b 0xbcab9c8b7c6b5c4b3c12 true [3]
    h.p84 (by decide +kernel)

theorem end1161 : Excludes 13 6 29 0x373aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x373aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x37,4,4,false,[]) (by decide +kernel)

theorem end1162 : Excludes 13 6 29 0x376a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x376a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x37,21,21,true,[10]) (by decide +kernel)

theorem end1163 : Excludes 13 6 29 0x37ac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37ac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x37,21,21,false,[]) (by decide +kernel)

theorem end1164 (h : Pending) : Excludes 13 6 29 0x5c288b8a9a78462445022301 :=
  shadow 0x5c288b8a9a78462445022301 false true 0x201 0x377a798967153134 0xab9b8b7b6b5b4b34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1165 (h : Pending) : Excludes 13 6 29 0x56288c6b6a8a9a78462445022301 :=
  shadow 0x56288c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x27b94b 0xac9c8c7c6c5c false [5]
    h.p88 (by decide +kernel)

theorem end1167 : Excludes 13 6 29 0x37366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x37,16,4,false,[]) (by decide +kernel)

theorem end1168 (h : Pending) : Excludes 13 6 29 0x5c288b6a8a9a78462445022301 :=
  shadow 0x5c288b6a8a9a78462445022301 false true 0x201 0x377a59798967153134 0xab9b8b7b6b5b4b34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1169 (h : Pending) : Excludes 13 6 29 0x59288c6b6a8a9a78462445022301 :=
  shadow 0x59288c6b6a8a9a78462445022301 false true 0x611545132301 0x588b6a698978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end1170 (h : Pending) : Excludes 13 6 29 0x358c363a166aacbc9a68785614132301 :=
  shadow 0x358c363a166aacbc9a68785614132301 false true 0x201 0xb626942299bab8947465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end1171 : Excludes 13 6 29 0x3b6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b6a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x3b,21,21,true,[10]) (by decide +kernel)

theorem end1172 : Excludes 13 6 29 0x3bac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3bac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x3b,21,21,false,[]) (by decide +kernel)

theorem end1173 : Excludes 13 6 29 0x3b4a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b4a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x3b,21,21,false,[]) (by decide +kernel)

theorem end1176 (h : Pending) : Excludes 13 6 29 0x59288b8a9a78462445022301 :=
  shadow 0x59288b8a9a78462445022301 false true 0x611545132301 0x588a8978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end1177 (h : Pending) : Excludes 13 6 29 0x59288b6a8a9a78462445022301 :=
  shadow 0x59288b6a8a9a78462445022301 false true 0x611545132301 0x588a698978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end1178 : Excludes 13 6 29 0x3b6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b6a3a36166a3cacbc9a3868785614132301 0x6a3a36166a3cacbc9a3868785614132301 0 (0x3b,16,4,false,[]) (by decide +kernel)

theorem end1179 : Excludes 13 6 29 0x3366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (3,18,18,false,[0]) (by decide +kernel)

theorem end1180 : Excludes 13 6 29 0x233aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x233aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x23,16,16,false,[2]) (by decide +kernel)

theorem end1181 : Excludes 13 6 29 0x236a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x236a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x23,21,21,true,[10]) (by decide +kernel)

theorem end1182 : Excludes 13 6 29 0x23ac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23ac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end1183 : Excludes 13 6 29 0x36a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x36a3a36166a3cacbc9a3868785614132301 0x6a3a36166a3cacbc9a3868785614132301 0 (3,18,18,false,[0]) (by decide +kernel)

theorem end1184 (h : Pending) : Excludes 13 6 29 0x6aab055989576745022301 :=
  shadow 0x6aab055989576745022301 false true 0x201 0x9a322878355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1185 (h : Pending) : Excludes 13 6 29 0x8aab055989576745022301 :=
  shadow 0x8aab055989576745022301 false false 0x6376735452301 0x89 0xbcac8c7968594839281a0c false []
    h.p48 (by decide +kernel)

theorem end1186 : Excludes 13 6 29 0x2aab8925576745022301 :=
  early ThreeLayers.validThirteen 0x2aab8925576745022301 0xab8925576745022301 0 (0x2a,0,2,false,[0,2]) (by decide +kernel)

theorem end1187 (h : Pending) : Excludes 13 6 29 0xacab188916671545132301 :=
  shadow 0xacab188916671545132301 false false 0x3376735452301 0x889 0xbcac67574635241202 false [10]
    h.p47 (by decide +kernel)

theorem end1188 (h : Pending) : Excludes 13 6 29 0xacab055989576745022301 :=
  shadow 0xacab055989576745022301 false false 0x201 0x6a9a68785634 0xac9a897867564534231b0c false []
    h.p0 (by decide +kernel)

theorem end1189 (h : Pending) : Excludes 13 6 29 0x5aab055989576745022301 :=
  shadow 0x5aab055989576745022301 false false 0x3376735452301 0x89 0xbcac9c7c685c4839281a0c false []
    h.p47 (by decide +kernel)

theorem end1190 (h : Pending) : Excludes 13 6 29 0x7c9a1778155614132301 :=
  shadow 0x7c9a1778155614132301 false false 0x201 0x9a78465634 0x8c78685736251c03 false []
    h.p0 (by decide +kernel)

theorem end1191 (h : Pending) : Excludes 13 6 29 0x9b9a1778155614132301 :=
  shadow 0x9b9a1778155614132301 false false 0x66335452301 0x778 0xbcac9c564535241202 false [9]
    h.p24 (by decide +kernel)

theorem end1192 : Excludes 13 6 29 0x299a1778155614132301 :=
  early ThreeLayers.validThirteen 0x299a1778155614132301 0x9a1778155614132301 0 (0x29,2,3,false,[2]) (by decide +kernel)

theorem end1193 (h : Pending) : Excludes 13 6 29 0x9c9a0558576745022301 :=
  shadow 0x9c9a0558576745022301 false false 0x201 0x6968785634 0x9c897867564534231a0c false []
    h.p0 (by decide +kernel)

theorem end1194 (h : Pending) : Excludes 13 6 29 0x699a0558576745022301 :=
  shadow 0x699a0558576745022301 false true 0x201 0x893227355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1195 (h : Pending) : Excludes 13 6 29 0x13466745022301 :=
  shadow 0x13466745022301 false true 0x201 0x355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1199 : Excludes 13 6 29 0x374c36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x374c36344a3a6a166aacbc9a3868785614132301 0x4c36344a3a6a166aacbc9a3868785614132301 0 (0x37,4,4,false,[3]) (by decide +kernel)

theorem end1201 (h : Pending) : Excludes 13 6 29 0x35465634120201 :=
  shadow 0x35465634120201 false false 0x201 0x543412 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end1202 (h : Pending) : Excludes 13 6 29 0x5704466745022301 :=
  shadow 0x5704466745022301 false true 0x201 0x355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end1203 (h : Pending) : Excludes 13 6 29 0x3889466745022301 :=
  shadow 0x3889466745022301 false true 0x32301 0x466745 0xbcac9c8c28180c false [0]
    h.p1 (by decide +kernel)

theorem end1204 (h : Pending) : Excludes 13 6 29 0x1389466745022301 :=
  shadow 0x1389466745022301 false true 0x201 0x78355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1205 : Excludes 13 6 29 0x56466745022301 :=
  early ThreeLayers.validThirteen 0x56466745022301 0x466745022301 0 (0x56,6,6,false,[4]) (by decide +kernel)

theorem end1208 : Excludes 13 6 29 0x6b34464a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b34464a6a36166a3cacbc9a3868785614132301 0x34464a6a36166a3cacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end1209 : Excludes 13 6 29 0x2634464a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2634464a6a6c36166aacbc9a3868785614132301 0x34464a6a6c36166aacbc9a3868785614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end1210 : Excludes 13 6 29 0x4b36344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b36344a3a6a166a3cacbc9a3868785614132301 0x36344a3a6a166a3cacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end1211 (h : Pending) : Excludes 13 6 29 0x388904466745022301 :=
  shadow 0x388904466745022301 false true 0x32301 0x466745 0xbcac9c8c28180c false []
    h.p1 (by decide +kernel)

theorem end1215 : Excludes 13 6 29 0x23363a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x23363a8a688c6a166aacbc9a68785614132301 0x363a8a688c6a166aacbc9a68785614132301 0 (0x23,16,16,false,[]) (by decide +kernel)

theorem end1216 (h : Pending) : Excludes 13 6 29 0x578904466745022301 :=
  shadow 0x578904466745022301 false true 0x201 0x78355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end1217 : Excludes 13 6 29 0x23363a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x23363a8a8c6a166aacbc9a68785614132301 0x363a8a8c6a166aacbc9a68785614132301 0 (0x23,16,16,false,[]) (by decide +kernel)

theorem end1219 (h : Pending) : Excludes 13 6 29 0x460558576745022301 :=
  shadow 0x460558576745022301 false true 0x201 0x3227355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1220 (h : Pending) : Excludes 13 6 29 0x450558576745022301 :=
  shadow 0x450558576745022301 false true 0x201 0x3227355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1221 (h : Pending) : Excludes 13 6 29 0x3578465634120201 :=
  shadow 0x3578465634120201 false false 0x201 0x67543412 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end1223 (h : Pending) : Excludes 13 6 29 0x355634120201 :=
  shadow 0x355634120201 false false 0x201 0x3412 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end1224 : Excludes 13 6 29 0x5604466745022301 :=
  early ThreeLayers.validThirteen 0x5604466745022301 0x4466745022301 0 (0x56,6,6,false,[]) (by decide +kernel)

theorem end1225 : Excludes 13 6 29 0x3404466745022301 :=
  early ThreeLayers.validThirteen 0x3404466745022301 0x4466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end1227 (h : Pending) : Excludes 13 6 29 0x4c5889576745022301 :=
  shadow 0x4c5889576745022301 false false 0x201 0x1778165634 0x897969594c3423190c false [0]
    h.p0 (by decide +kernel)

theorem end1228 : Excludes 13 6 29 0x5689466745022301 :=
  early ThreeLayers.validThirteen 0x5689466745022301 0x89466745022301 0 (0x56,6,6,false,[4]) (by decide +kernel)

theorem end1229 : Excludes 13 6 29 0x299a78155614132301 :=
  early ThreeLayers.validThirteen 0x299a78155614132301 0x9a78155614132301 0 (0x29,2,3,false,[1,2]) (by decide +kernel)

theorem end1230 (h : Pending) : Excludes 13 6 29 0x699a58576745022301 :=
  shadow 0x699a58576745022301 false true 0x201 0x8927355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1231 (h : Pending) : Excludes 13 6 29 0x1c89466745022301 :=
  shadow 0x1c89466745022301 false true 0x201 0x78355634 0x897969594939120c false [0]
    h.p0 (by decide +kernel)

theorem end1232 (h : Pending) : Excludes 13 6 29 0x799a7856340201 :=
  shadow 0x799a7856340201 false false 0x201 0x785634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end1234 (h : Pending) : Excludes 13 6 29 0x4658576745022301 :=
  shadow 0x4658576745022301 false true 0x201 0x27355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1235 (h : Pending) : Excludes 13 6 29 0x4558576745022301 :=
  shadow 0x4558576745022301 false true 0x201 0x27355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1237 (h : Pending) : Excludes 13 6 29 0x798a9a78465634120201 :=
  shadow 0x798a9a78465634120201 false false 0x201 0x987846563412 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end1242 : Excludes 13 6 29 0x6b34464a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b34464a6a6c36166aacbc9a3868785614132301 0x34464a6a6c36166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end1243 : Excludes 13 6 29 0x2436344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2436344a3a6a166a3cacbc9a3868785614132301 0x36344a3a6a166a3cacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end1245 (h : Pending) : Excludes 13 6 29 0x359a78465634120201 :=
  shadow 0x359a78465634120201 false false 0x201 0x8967543412 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end1247 : Excludes 13 6 29 0x238484a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x238484a8a8c6a166aacbc9a68785614132301 0x38484a8a8c6a166aacbc9a68785614132301 0 (2,0,0,false,[0]) (by decide +kernel)

theorem end1248 (h : Pending) : Excludes 13 6 29 0x4b464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x4b464a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x858a5a5b35155aab9a18 0xbc8c7c6c5c4c false [4]
    h.p53 (by decide +kernel)

theorem end1249 : Excludes 13 6 29 0x23344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23344a3a6a166a3cacbc9a3868785614132301 0x344a3a6a166a3cacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end1252 : Excludes 13 6 29 0x3b4a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b4a6a3a36166a3cacbc9a3868785614132301 0x4a6a3a36166a3cacbc9a3868785614132301 0 (0x3b,0,1,false,[0]) (by decide +kernel)

theorem end1253 : Excludes 13 6 29 0x568904466745022301 :=
  early ThreeLayers.validThirteen 0x568904466745022301 0x8904466745022301 0 (0x56,6,6,false,[]) (by decide +kernel)

theorem end1254 (h : Pending) : Excludes 13 6 29 0x469a58576745022301 :=
  shadow 0x469a58576745022301 false true 0x201 0x8927355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1255 (h : Pending) : Excludes 13 6 29 0x469a0558576745022301 :=
  shadow 0x469a0558576745022301 false true 0x201 0x893227355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1256 (h : Pending) : Excludes 13 6 29 0x459a0558576745022301 :=
  shadow 0x459a0558576745022301 false true 0x201 0x893227355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1258 : Excludes 13 6 29 0x348904466745022301 :=
  early ThreeLayers.validThirteen 0x348904466745022301 0x8904466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end1262 (h : Pending) : Excludes 13 6 29 0x1c8904466745022301 :=
  shadow 0x1c8904466745022301 false true 0x201 0x78355634 0x897969594939120c false []
    h.p0 (by decide +kernel)

theorem end1263 (h : Pending) : Excludes 13 6 29 0x57785634120201 :=
  shadow 0x57785634120201 false false 0x201 0x563412 0xbcac9c8c7c675c false [5]
    h.p0 (by decide +kernel)

theorem end1264 : Excludes 13 6 29 0x2416671545132301 :=
  early ThreeLayers.validThirteen 0x2416671545132301 0x16671545132301 0 (0x24,2,3,false,[1,2]) (by decide +kernel)

theorem end1265 (h : Pending) : Excludes 13 6 29 0x459a58576745022301 :=
  shadow 0x459a58576745022301 false true 0x201 0x8927355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1266 (h : Pending) : Excludes 13 6 29 0x1c9bab89466745022301 :=
  shadow 0x1c9bab89466745022301 false true 0x201 0x8a9a78355634 0xab9b8b7b6b5b4b3b120c false [0]
    h.p0 (by decide +kernel)

theorem end1267 (h : Pending) : Excludes 13 6 29 0x9bbc9a784656340201 :=
  shadow 0x9bbc9a784656340201 false false 0x201 0x9a78465634 0xbcab9c false [9]
    h.p0 (by decide +kernel)

theorem end1269 (h : Pending) : Excludes 13 6 29 0x8aab89671514132301 :=
  shadow 0x8aab89671514132301 false false 0x4541132301 0x8967 0xbcac9a8c14 false [8]
    h.p11 (by decide +kernel)

theorem end1270 : Excludes 13 6 29 0x569bab89466745022301 :=
  early ThreeLayers.validThirteen 0x569bab89466745022301 0x9bab89466745022301 0 (0x56,6,6,false,[4]) (by decide +kernel)

theorem end1271 (h : Pending) : Excludes 13 6 29 0x3a9bab89466745022301 :=
  shadow 0x3a9bab89466745022301 false true 0x32301 0x9289466745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end1272 (h : Pending) : Excludes 13 6 29 0x4bab5889576745022301 :=
  shadow 0x4bab5889576745022301 false true 0x32301 0x2889276745 0xbc4535241a0c false [0]
    h.p1 (by decide +kernel)

theorem end1273 (h : Pending) : Excludes 13 6 29 0x35ab89474656340201 :=
  shadow 0x35ab89474656340201 false false 0x201 0x9a78565434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end1274 (h : Pending) : Excludes 13 6 29 0x5a599bab89576745022301 :=
  shadow 0x5a599bab89576745022301 true false 0x161335452301 0x799a78 0xbc9a786958493a291807 true [11]
    h.p19 (by decide +kernel)

theorem end1275 (h : Pending) : Excludes 13 6 29 0x45599bab89576745022301 :=
  shadow 0x45599bab89576745022301 true false 0x161335452301 0x799a78 0xbc9a897c6756483a291807 true [7]
    h.p19 (by decide +kernel)

theorem end1276 (h : Pending) : Excludes 13 6 29 0x45ab89474656340201 :=
  shadow 0x45ab89474656340201 false false 0x201 0x9a78464534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end1277 (h : Pending) : Excludes 13 6 29 0x6aab5989576745022301 :=
  shadow 0x6aab5989576745022301 false true 0x201 0x9a2878355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1278 (h : Pending) : Excludes 13 6 29 0x399bab89466745022301 :=
  shadow 0x399bab89466745022301 false false 0x6376735452301 0x89 0xbcac79685a4c26 false [4]
    h.p48 (by decide +kernel)

theorem end1279 (h : Pending) : Excludes 13 6 29 0x9b9a78155614132301 :=
  shadow 0x9b9a78155614132301 false false 0x66335452301 0x78 0xbcac9c564535241202 false [9]
    h.p24 (by decide +kernel)

theorem end1280 (h : Pending) : Excludes 13 6 29 0x8aab89474656340201 :=
  shadow 0x8aab89474656340201 false false 0x201 0x8947465634 0xbcac9a8c false [8]
    h.p0 (by decide +kernel)

theorem end1281 (h : Pending) : Excludes 13 6 29 0x799a78465634120201 :=
  shadow 0x799a78465634120201 false false 0x201 0x7846563412 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end1283 : Excludes 13 6 29 0x895889576745022301 :=
  shadow 0x895889576745022301 false false 0x141545132301 0x67 0xbcac9c8c584c3726180c false [0]
    f29 (by decide +kernel)

theorem end1284 (h : Pending) : Excludes 13 6 29 0x565989576745022301 :=
  shadow 0x565989576745022301 true false 0x23131201 0x466745 0xbcac9c7c4837261504 true [7]
    h.p6 (by decide +kernel)

theorem end1285 (h : Pending) : Excludes 13 6 29 0x354878465634120201 :=
  shadow 0x354878465634120201 false false 0x201 0x5767543412 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end1286 (h : Pending) : Excludes 13 6 29 0x79bc8a9a78465634120201 :=
  shadow 0x79bc8a9a78465634120201 false false 0x201 0xab987846563412 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end1287 (h : Pending) : Excludes 13 6 29 0x46acbc9a58576745022301 :=
  shadow 0x46acbc9a58576745022301 false true 0x201 0x9bab8927355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1288 (h : Pending) : Excludes 13 6 29 0x9bbc9a78465634120201 :=
  shadow 0x9bbc9a78465634120201 false false 0x201 0x9a7846563412 0xbcab9c false [9]
    h.p0 (by decide +kernel)

theorem end1289 (h : Pending) : Excludes 13 6 29 0x46acbc9a0558576745022301 :=
  shadow 0x46acbc9a0558576745022301 false true 0x201 0x9bab893227355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1290 (h : Pending) : Excludes 13 6 29 0x1c9bab8904466745022301 :=
  shadow 0x1c9bab8904466745022301 false true 0x201 0x8a9a78355634 0xab9b8b7b6b5b4b3b120c false []
    h.p0 (by decide +kernel)

theorem end1291 (h : Pending) : Excludes 13 6 29 0x5ab5889576745022301 :=
  shadow 0x5ab5889576745022301 true false 0x5566745022301 0x89 0xbc9c8a7c6a4a true [7]
    h.p58 (by decide +kernel)

theorem end1292 : Excludes 13 6 29 0x569bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x569bab8904466745022301 0x9bab8904466745022301 0 (0x56,6,6,false,[]) (by decide +kernel)

theorem end1294 : Excludes 13 6 29 0x349bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x349bab8904466745022301 0x9bab8904466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end1296 (h : Pending) : Excludes 13 6 29 0x3a9bab8904466745022301 :=
  shadow 0x3a9bab8904466745022301 false true 0x32301 0x9289466745 0xbcac2a1a0c false []
    h.p1 (by decide +kernel)

theorem end1297 : Excludes 13 6 29 0x6734464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6734464a6a36166aacbc9a3868785614132301 0x34464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end1299 (h : Pending) : Excludes 13 6 29 0x46ab8915576745022301 :=
  shadow 0x46ab8915576745022301 false true 0x201 0x9a7842355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1301 (h : Pending) : Excludes 13 6 29 0x3c9a785634120201 :=
  shadow 0x3c9a785634120201 false false 0x201 0x9a785634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1302 (h : Pending) : Excludes 13 6 29 0x14ab8915576745022301 :=
  shadow 0x14ab8915576745022301 true false 0x23131201 0x9a786445 0xbcac9c8c7c5c352406 true [5]
    h.p6 (by decide +kernel)

theorem end1303 : Excludes 13 6 29 0x14277bab7989672445022301 :=
  early ThreeLayers.validThirteen 0x14277bab7989672445022301 0x277bab7989672445022301 0 (0x14,2,4,false,[0]) (by decide +kernel)

theorem end1304 (h : Pending) : Excludes 13 6 29 0x799a1778155614132301 :=
  shadow 0x799a1778155614132301 false false 0x66335452301 0x778 0xbcac9c7c564535241202 false [7]
    h.p24 (by decide +kernel)

theorem end1305 : Excludes 13 6 29 0x14277a7989672445022301 :=
  early ThreeLayers.validThirteen 0x14277a7989672445022301 0x277a7989672445022301 0 (0x14,2,4,false,[0]) (by decide +kernel)

theorem end1306 (h : Pending) : Excludes 13 6 29 0x599a58576745022301 :=
  shadow 0x599a58576745022301 false false 0x66335452301 0x78 0xbcac9c7c675c473827190c false [0]
    h.p24 (by decide +kernel)

theorem end1307 : Excludes 13 6 29 0x3b3aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b3aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x3b,21,21,false,[]) (by decide +kernel)

theorem end1308 (h : Pending) : Excludes 13 6 29 0x216699a68785614132301 :=
  shadow 0x216699a68785614132301 false true 0x201 0x25588957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1309 (h : Pending) : Excludes 13 6 29 0x2616699a68785614132301 :=
  shadow 0x2616699a68785614132301 false true 0x32301 0x355889576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1310 (h : Pending) : Excludes 13 6 29 0x13299bab89466745022301 :=
  shadow 0x13299bab89466745022301 false true 0x201 0x188a9a78355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1311 : Excludes 13 6 29 0x89ab5889576745022301 :=
  shadow 0x89ab5889576745022301 false false 0x141545132301 0x8967 0xbcac9a8c5a4c37261a0c false [0]
    f29 (by decide +kernel)

theorem end1312 (h : Pending) : Excludes 13 6 29 0x56ab5989576745022301 :=
  shadow 0x56ab5989576745022301 true false 0x23131201 0x89466745 0xbc9c8a7c4a37261504 true [7]
    h.p6 (by decide +kernel)

theorem end1313 (h : Pending) : Excludes 13 6 29 0x4605599bab89576745022301 :=
  shadow 0x4605599bab89576745022301 false true 0x201 0x32288a9a78355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1314 (h : Pending) : Excludes 13 6 29 0x5805599bab89576745022301 :=
  shadow 0x5805599bab89576745022301 false true 0x201 0x38828a9a78355634 0xbc9c7a695c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1315 (h : Pending) : Excludes 13 6 29 0x799a785634120201 :=
  shadow 0x799a785634120201 false false 0x201 0x78563412 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end1316 (h : Pending) : Excludes 13 6 29 0x9c89466745022301 :=
  shadow 0x9c89466745022301 false true 0x201 0x57785634 0x89786756453423190c false [0]
    h.p0 (by decide +kernel)

theorem end1317 (h : Pending) : Excludes 13 6 29 0x9c8904466745022301 :=
  shadow 0x9c8904466745022301 false true 0x201 0x57785634 0x89786756453423190c false []
    h.p0 (by decide +kernel)

theorem end1319 : Excludes 13 6 29 0x24188916671545132301 :=
  early ThreeLayers.validThirteen 0x24188916671545132301 0x188916671545132301 0 (0x24,2,3,false,[2]) (by decide +kernel)

theorem end1320 (h : Pending) : Excludes 13 6 29 0x46055989576745022301 :=
  shadow 0x46055989576745022301 false true 0x201 0x322878355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1321 (h : Pending) : Excludes 13 6 29 0x7904488a9a784656340201 :=
  shadow 0x7904488a9a784656340201 false false 0x201 0x4499878465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end1322 (h : Pending) : Excludes 13 6 29 0x4904488a9a784656340201 :=
  shadow 0x4904488a9a784656340201 false false 0x201 0x4488978465634 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end1323 : Excludes 13 6 29 0x58055989576745022301 :=
  shadow 0x58055989576745022301 false false 0x141545132301 0x67 0xbcac9c8c584c3726180c false []
    f29 (by decide +kernel)

theorem end1324 (h : Pending) : Excludes 13 6 29 0x45055989576745022301 :=
  shadow 0x45055989576745022301 false true 0x201 0x322878355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1325 (h : Pending) : Excludes 13 6 29 0x5aab5989576745022301 :=
  shadow 0x5aab5989576745022301 false false 0x3376735452301 0x89 0xbcac9c7c685c4839281a0c false [0]
    h.p47 (by decide +kernel)

theorem end1326 (h : Pending) : Excludes 13 6 29 0x399bab8904466745022301 :=
  shadow 0x399bab8904466745022301 false false 0x6376735452301 0x89 0xbcac79685a4c260c false []
    h.p48 (by decide +kernel)

theorem end1327 : Excludes 13 6 29 0x248916671545132301 :=
  early ThreeLayers.validThirteen 0x248916671545132301 0x8916671545132301 0 (0x24,2,3,false,[1,2]) (by decide +kernel)

theorem end1328 (h : Pending) : Excludes 13 6 29 0x465989576745022301 :=
  shadow 0x465989576745022301 false true 0x201 0x2878355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1329 : Excludes 13 6 29 0x474878465634120201 :=
  shadow 0x474878465634120201 false false 0x141545132301 0x67 0xbcac9c8c7c6c57463c27160c false [0]
    f29 (by decide +kernel)

theorem end1330 (h : Pending) : Excludes 13 6 29 0x454878465634120201 :=
  shadow 0x454878465634120201 false false 0x201 0x4767453412 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end1331 (h : Pending) : Excludes 13 6 29 0x2bc699a68785614132301 :=
  shadow 0x2bc699a68785614132301 false true 0x201 0xab588957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1332 (h : Pending) : Excludes 13 6 29 0x1bbc699a68785614132301 :=
  shadow 0x1bbc699a68785614132301 false false 0x699a68785641132301 0 0xbc4c1c false [1]
    h.p82 (by decide +kernel)

theorem end1333 (h : Pending) : Excludes 13 6 29 0x45acbc9a58576745022301 :=
  shadow 0x45acbc9a58576745022301 false false 0xaab79896735452301 0 0x9c8b7a6c5a4c3b2a false [4]
    h.p78 (by decide +kernel)

theorem end1334 (h : Pending) : Excludes 13 6 29 0x14ab5889576745022301 :=
  shadow 0x14ab5889576745022301 true false 0x3656341201 0x9a0778 0xbcac9c7c6858473827 true [7]
    h.p10 (by decide +kernel)

theorem end1335 (h : Pending) : Excludes 13 6 29 0x139bab89466745022301 :=
  shadow 0x139bab89466745022301 false true 0x201 0x8a9a78355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1336 (h : Pending) : Excludes 13 6 29 0xbcab5889576745022301 :=
  shadow 0xbcab5889576745022301 true false 0x3656341201 0x799a78 0xbcac9b8a7c6a5a4b3a291807 true [7]
    h.p10 (by decide +kernel)

theorem end1337 (h : Pending) : Excludes 13 6 29 0x57bc9a48784656340201 :=
  shadow 0x57bc9a48784656340201 false false 0x201 0xab8947674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1338 (h : Pending) : Excludes 13 6 29 0x25bc699a68785614132301 :=
  shadow 0x25bc699a68785614132301 false true 0x32301 0xab5889576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1339 (h : Pending) : Excludes 13 6 29 0x79bc488a9a784656340201 :=
  shadow 0x79bc488a9a784656340201 false false 0x201 0xab499878465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end1340 (h : Pending) : Excludes 13 6 29 0x8a9c9bab89474656340201 :=
  shadow 0x8a9c9bab89474656340201 false false 0x201 0xaba98947465634 0xbcac9a8c false [8]
    h.p0 (by decide +kernel)

theorem end1341 (h : Pending) : Excludes 13 6 29 0x57bc488a9a784656340201 :=
  shadow 0x57bc488a9a784656340201 false false 0x201 0xab477989674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1342 (h : Pending) : Excludes 13 6 29 0x35bc9a48784656340201 :=
  shadow 0x35bc9a48784656340201 false false 0x201 0xab8957675434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end1343 (h : Pending) : Excludes 13 6 29 0x589c9bab89474656340201 :=
  shadow 0x589c9bab89474656340201 false false 0x201 0x8b8a9a78464534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1344 : Excludes 13 6 29 0x47bc9a48784656340201 :=
  shadow 0x47bc9a48784656340201 false false 0x141545132301 0x8967 0x9c8b7a6c5b4a3c2b1a0c false [0]
    f29 (by decide +kernel)

theorem end1345 (h : Pending) : Excludes 13 6 29 0x45bc9a48784656340201 :=
  shadow 0x45bc9a48784656340201 false false 0x201 0xab8947674534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end1346 (h : Pending) : Excludes 13 6 29 0x49bc488a9a784656340201 :=
  shadow 0x49bc488a9a784656340201 false false 0x201 0xab488978465634 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end1347 (h : Pending) : Excludes 13 6 29 0x15bc699a68785614132301 :=
  shadow 0x15bc699a68785614132301 true false 0x155614132301 0x9a6778 0xac9b8c7b true [8]
    h.p31 (by decide +kernel)

theorem end1348 (h : Pending) : Excludes 13 6 29 0x57bc9a784656340201 :=
  shadow 0x57bc9a784656340201 false false 0x201 0xab89674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1349 (h : Pending) : Excludes 13 6 29 0x6ab89671445132301 :=
  shadow 0x6ab89671445132301 false true 0x201 0x9a78562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1350 (h : Pending) : Excludes 13 6 29 0x34bc488a9a784656340201 :=
  shadow 0x34bc488a9a784656340201 true false 0x161335452301 0xab7978 0xbcac9c796c574638291807 true [6]
    h.p19 (by decide +kernel)

theorem end1351 (h : Pending) : Excludes 13 6 29 0x9a9c9bab89474656340201 :=
  shadow 0x9a9c9bab89474656340201 false false 0x201 0x9b9a8947465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end1352 (h : Pending) : Excludes 13 6 29 0x5bbc699a68785614132301 :=
  shadow 0x5bbc699a68785614132301 false false 0x699a68785641132301 0 0xbc5c14 false [5]
    h.p82 (by decide +kernel)

theorem end1353 (h : Pending) : Excludes 13 6 29 0xacab89671514132301 :=
  shadow 0xacab89671514132301 false false 0x4541132301 0x8967 0xbcac14 false [10]
    h.p11 (by decide +kernel)

theorem end1354 (h : Pending) : Excludes 13 6 29 0x489c9bab89474656340201 :=
  shadow 0x489c9bab89474656340201 false false 0x201 0x8b8a9a78465634 0xbcac9c8c7c4c false [4]
    h.p0 (by decide +kernel)

theorem end1355 (h : Pending) : Excludes 13 6 29 0x499c9bab89474656340201 :=
  shadow 0x499c9bab89474656340201 false false 0x201 0x8b8a9a78465634 0xbcac9c8c7c4c false [4]
    h.p0 (by decide +kernel)

theorem end1356 : Excludes 13 6 29 0x2aab89671514132301 :=
  early ThreeLayers.validThirteen 0x2aab89671514132301 0xab89671514132301 0 (0x2a,2,3,false,[1,2]) (by decide +kernel)

theorem end1357 (h : Pending) : Excludes 13 6 29 0x4aab8915576745022301 :=
  shadow 0x4aab8915576745022301 false false 0x6376735452301 0x89 0xbcac6c574c2613 false [4]
    h.p48 (by decide +kernel)

theorem end1358 (h : Pending) : Excludes 13 6 29 0x59bc9a48784656340201 :=
  shadow 0x59bc9a48784656340201 false false 0x201 0xab8947674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1359 (h : Pending) : Excludes 13 6 29 0xacab8915576745022301 :=
  shadow 0xacab8915576745022301 false false 0x6376735452301 0x89 0xbcac57462613 false [10]
    h.p48 (by decide +kernel)

theorem end1360 (h : Pending) : Excludes 13 6 29 0x4bbc9a48784656340201 :=
  shadow 0x4bbc9a48784656340201 false false 0x201 0x9a4878465634 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end1361 (h : Pending) : Excludes 13 6 29 0x9bbc9a48784656340201 :=
  shadow 0x9bbc9a48784656340201 false false 0x201 0x9a4878465634 0xbcab9c false [9]
    h.p0 (by decide +kernel)

theorem end1362 (h : Pending) : Excludes 13 6 29 0x58ab89474656340201 :=
  shadow 0x58ab89474656340201 false false 0x201 0x9a78464534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1363 (h : Pending) : Excludes 13 6 29 0x9bbc488a9a784656340201 :=
  shadow 0x9bbc488a9a784656340201 false false 0x201 0xab488978465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end1364 (h : Pending) : Excludes 13 6 29 0x4bbc488a9a784656340201 :=
  shadow 0x4bbc488a9a784656340201 false false 0x201 0x488a9a78465634 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end1365 (h : Pending) : Excludes 13 6 29 0x359a4878465634120201 :=
  shadow 0x359a4878465634120201 false false 0x201 0x895767543412 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end1366 (h : Pending) : Excludes 13 6 29 0x499a4878465634120201 :=
  shadow 0x499a4878465634120201 false false 0x201 0x487846563412 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end1367 (h : Pending) : Excludes 13 6 29 0x5aacbc9a58576745022301 :=
  shadow 0x5aacbc9a58576745022301 false false 0xaab79896735452301 0 0xac9a8b7c6a5c4a3b2a false [5]
    h.p78 (by decide +kernel)

theorem end1368 (h : Pending) : Excludes 13 6 29 0x2bc16699a68785614132301 :=
  shadow 0x2bc16699a68785614132301 false true 0x201 0xab25588957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1369 (h : Pending) : Excludes 13 6 29 0x4bbc9a78465634120201 :=
  shadow 0x4bbc9a78465634120201 false false 0x201 0x9a7846563412 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end1370 (h : Pending) : Excludes 13 6 29 0x26bc16699a68785614132301 :=
  shadow 0x26bc16699a68785614132301 false true 0x32301 0xab355889576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1372 (h : Pending) : Excludes 13 6 29 0xbbc16699a68785614132301 :=
  shadow 0xbbc16699a68785614132301 false false 0x699a68785641132301 0x46 0xbc140c false [0]
    h.p82 (by decide +kernel)

theorem end1373 (h : Pending) : Excludes 13 6 29 0x579bab8904466745022301 :=
  shadow 0x579bab8904466745022301 false true 0x201 0x8a9a78355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end1374 (h : Pending) : Excludes 13 6 29 0x6bbc16699a68785614132301 :=
  shadow 0x6bbc16699a68785614132301 false false 0x699a68785641132301 0x46 0xbc6c14 false [6]
    h.p82 (by decide +kernel)

theorem end1375 : Excludes 13 6 29 0x249bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x249bab8904466745022301 0x9bab8904466745022301 0 (0x24,4,4,false,[]) (by decide +kernel)

theorem end1377 : Excludes 13 6 29 0x24ab188916671545132301 :=
  early ThreeLayers.validThirteen 0x24ab188916671545132301 0xab188916671545132301 0 (0x24,2,3,false,[2]) (by decide +kernel)

theorem end1378 (h : Pending) : Excludes 13 6 29 0x79bc04488a9a784656340201 :=
  shadow 0x79bc04488a9a784656340201 false false 0x201 0xab04499878465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end1379 : Excludes 13 6 29 0x24ab8916671545132301 :=
  early ThreeLayers.validThirteen 0x24ab8916671545132301 0xab8916671545132301 0 (0x24,2,3,false,[1,2]) (by decide +kernel)

theorem end1380 : Excludes 13 6 29 0x34bc9a784656340201 :=
  early ThreeLayers.validThirteen 0x34bc9a784656340201 0xbc9a784656340201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end1381 (h : Pending) : Excludes 13 6 29 0x49bc04488a9a784656340201 :=
  shadow 0x49bc04488a9a784656340201 false false 0x201 0xab04488978465634 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end1382 (h : Pending) : Excludes 13 6 29 0x56bc16699a68785614132301 :=
  shadow 0x56bc16699a68785614132301 false false 0x66335452301 0x9a1878 0xbcab9c4535241c02 false []
    h.p24 (by decide +kernel)

theorem end1383 (h : Pending) : Excludes 13 6 29 0x5bbc16699a68785614132301 :=
  shadow 0x5bbc16699a68785614132301 false false 0x699a68785641132301 0x46 0xbc5c14 false [5]
    h.p82 (by decide +kernel)

theorem end1384 (h : Pending) : Excludes 13 6 29 0x25bc16699a68785614132301 :=
  shadow 0x25bc16699a68785614132301 false true 0x32301 0xab355889576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1385 (h : Pending) : Excludes 13 6 29 0x57bc04488a9a784656340201 :=
  shadow 0x57bc04488a9a784656340201 false false 0x201 0xab04477989674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1386 (h : Pending) : Excludes 13 6 29 0x9bbc04488a9a784656340201 :=
  shadow 0x9bbc04488a9a784656340201 false false 0x201 0xab04488978465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end1387 (h : Pending) : Excludes 13 6 29 0x4bbc04488a9a784656340201 :=
  shadow 0x4bbc04488a9a784656340201 false false 0x201 0x4488a9a78465634 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end1388 (h : Pending) : Excludes 13 6 29 0x13288b8a9a78462445022301 :=
  shadow 0x13288b8a9a78462445022301 true false 0x2445131201 0x277a798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end1389 (h : Pending) : Excludes 13 6 29 0x13288b6a8a9a78462445022301 :=
  shadow 0x13288b6a8a9a78462445022301 true false 0x2445131201 0x277a49798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end1390 (h : Pending) : Excludes 13 6 29 0x46ab5989576745022301 :=
  shadow 0x46ab5989576745022301 false true 0x201 0x9a2878355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1391 (h : Pending) : Excludes 13 6 29 0x46ab055989576745022301 :=
  shadow 0x46ab055989576745022301 false true 0x201 0x9a322878355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1394 : Excludes 13 6 29 0x479a4878465634120201 :=
  shadow 0x479a4878465634120201 false false 0x141545132301 0x8967 0xbcac9c8c7c6c57463c27160c false [0]
    f29 (by decide +kernel)

theorem end1395 (h : Pending) : Excludes 13 6 29 0x459a4878465634120201 :=
  shadow 0x459a4878465634120201 false false 0x201 0x894767453412 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end1396 (h : Pending) : Excludes 13 6 29 0x25acbc9a58576745022301 :=
  shadow 0x25acbc9a58576745022301 false false 0xaab79896735452301 0 0x9c8b7a6c5a4c3b2c false [2]
    h.p78 (by decide +kernel)

theorem end1397 (h : Pending) : Excludes 13 6 29 0x59acbc9a58576745022301 :=
  shadow 0x59acbc9a58576745022301 false false 0xaab79896735452301 0 0xac9a8b7c6a5c4a3b2a false [5]
    h.p78 (by decide +kernel)

theorem end1398 (h : Pending) : Excludes 13 6 29 0x5c599bab89576745022301 :=
  shadow 0x5c599bab89576745022301 false false 0x8115576745132301 0x9a 0xbcac9c8c7a69584c3a291b0c false [0]
    h.p72 (by decide +kernel)

theorem end1399 (h : Pending) : Excludes 13 6 29 0x25599bab89576745022301 :=
  shadow 0x25599bab89576745022301 false false 0x188915576745132301 0 0xbc9c8c796a584c392a1a0c false [0]
    h.p86 (by decide +kernel)

theorem end1400 (h : Pending) : Excludes 13 6 29 0x259a58576745022301 :=
  shadow 0x259a58576745022301 false false 0x66335452301 0x78 0xbcac9c897c6c564c392c190c false [0]
    h.p24 (by decide +kernel)

theorem end1402 (h : Pending) : Excludes 13 6 29 0x57363a166aacbc9a68785614132301 :=
  shadow 0x57363a166aacbc9a68785614132301 false true 0x201 0x626942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1405 : Excludes 13 6 29 0x7b3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b3a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x7b,16,4,false,[]) (by decide +kernel)

theorem end1406 (h : Pending) : Excludes 13 6 29 0x59363a166aacbc9a68785614132301 :=
  shadow 0x59363a166aacbc9a68785614132301 false true 0x201 0x626942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1407 (h : Pending) : Excludes 13 6 29 0x5736166aacbc9a3868785614132301 :=
  shadow 0x5736166aacbc9a3868785614132301 false true 0x201 0x6242299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1408 (h : Pending) : Excludes 13 6 29 0x593a6a166aacbc9a68785614132301 :=
  shadow 0x593a6a166aacbc9a68785614132301 false true 0x201 0x692942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1410 (h : Pending) : Excludes 13 6 29 0x12bc699a68785614132301 :=
  shadow 0x12bc699a68785614132301 false false 0xab89670335452301 0x79 0xbcac584739281c06 false [1]
    h.p65 (by decide +kernel)

theorem end1411 : Excludes 13 6 29 0x1c099c9bab89466745022301 :=
  shadow 0x1c099c9bab89466745022301 false false 0x5414132301 0x8aab8967 0x8c7b6a59483726150c false []
    f12 (by decide +kernel)

theorem end1413 : Excludes 13 6 29 0x373a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x373a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x37,16,4,false,[]) (by decide +kernel)

theorem end1414 (h : Pending) : Excludes 13 6 29 0x6bbc9a1778155614132301 :=
  shadow 0x6bbc9a1778155614132301 true false 0x3656341201 0x9a177815 0xbc6c4b3c2b0b true [3]
    h.p10 (by decide +kernel)

theorem end1415 : Excludes 13 6 29 0x7b366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x7b,16,4,false,[]) (by decide +kernel)

theorem end1416 : Excludes 13 6 29 0x7b6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x7b,21,21,true,[10]) (by decide +kernel)

theorem end1417 : Excludes 13 6 29 0x7bac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7bac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x7b,21,21,false,[]) (by decide +kernel)

theorem end1418 (h : Pending) : Excludes 13 6 29 0x6bbc9a78155614132301 :=
  shadow 0x6bbc9a78155614132301 true false 0x3656341201 0x9a7815 0xbc6c4b3c2b0b true [3]
    h.p10 (by decide +kernel)

theorem end1419 (h : Pending) : Excludes 13 6 29 0x67bc9a1778155614132301 :=
  shadow 0x67bc9a1778155614132301 true false 0x5114132301 0xab895667 0xbcac9c8c7c15 true [7]
    h.p15 (by decide +kernel)

theorem end1420 (h : Pending) : Excludes 13 6 29 0x1bbc9a78465634120201 :=
  shadow 0x1bbc9a78465634120201 false false 0x201 0x9a7846563412 0xbc1c false [1]
    h.p0 (by decide +kernel)

theorem end1421 (h : Pending) : Excludes 13 6 29 0x57166aacbc9a68785614132301 :=
  shadow 0x57166aacbc9a68785614132301 false true 0x201 0x42299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1422 (h : Pending) : Excludes 13 6 29 0x9b166aacbc9a3868785614132301 :=
  shadow 0x9b166aacbc9a3868785614132301 false false 0x37576745132301 0x155bba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end1423 : Excludes 13 6 29 0x374a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x374a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x37,21,21,false,[]) (by decide +kernel)

theorem end1424 (h : Pending) : Excludes 13 6 29 0x566a166aacbc9a3868785614132301 :=
  shadow 0x566a166aacbc9a3868785614132301 false true 0x201 0x2942299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1425 (h : Pending) : Excludes 13 6 29 0x5b6a166aacbc9a3868785614132301 :=
  shadow 0x5b6a166aacbc9a3868785614132301 false false 0x37576745132301 0x5a155aab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end1426 (h : Pending) : Excludes 13 6 29 0x25acbc9a0558576745022301 :=
  shadow 0x25acbc9a0558576745022301 false false 0x66335452301 0x8a9a78 0xbcab9c8b7c6c564c3b2c1b0c false []
    h.p24 (by decide +kernel)

theorem end1427 (h : Pending) : Excludes 13 6 29 0x3536166aacbc9a3868785614132301 :=
  shadow 0x3536166aacbc9a3868785614132301 false true 0x201 0x6242299bab896047465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end1428 (h : Pending) : Excludes 13 6 29 0x698c166aacbc9a68785614132301 :=
  shadow 0x698c166aacbc9a68785614132301 false true 0x201 0xb049929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1429 (h : Pending) : Excludes 13 6 29 0xb6c36166aacbc9a3868785614132301 :=
  shadow 0xb6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x5b35155aab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end1430 (h : Pending) : Excludes 13 6 29 0xacbc277a7989672445022301 :=
  shadow 0xacbc277a7989672445022301 true false 0x277a7989672445022301 0 0 true [12]
    h.p122 (by decide +kernel)

theorem end1431 (h : Pending) : Excludes 13 6 29 0x578c6a166aacbc9a68785614132301 :=
  shadow 0x578c6a166aacbc9a68785614132301 false true 0x201 0xb2942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1432 (h : Pending) : Excludes 13 6 29 0x578c363a166aacbc9a68785614132301 :=
  shadow 0x578c363a166aacbc9a68785614132301 false true 0x201 0xb626942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1433 (h : Pending) : Excludes 13 6 29 0x576a166aacbc9a3868785614132301 :=
  shadow 0x576a166aacbc9a3868785614132301 false true 0x201 0x2942299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1435 : Excludes 13 6 29 0x9b688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0x9b,4,4,false,[]) (by decide +kernel)

theorem end1436 (h : Pending) : Excludes 13 6 29 0x576a166aacbc9a68785614132301 :=
  shadow 0x576a166aacbc9a68785614132301 false true 0x201 0x2942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1437 : Excludes 13 6 29 0x3b3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b3a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x3b,16,4,false,[]) (by decide +kernel)

theorem end1438 (h : Pending) : Excludes 13 6 29 0x6b6a166aacbc9a3868785614132301 :=
  shadow 0x6b6a166aacbc9a3868785614132301 false false 0x37576745132301 0x5a155aab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end1439 (h : Pending) : Excludes 13 6 29 0x596a166aacbc9a68785614132301 :=
  shadow 0x596a166aacbc9a68785614132301 false true 0x201 0x2942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1440 (h : Pending) : Excludes 13 6 29 0x598c6a166aacbc9a68785614132301 :=
  shadow 0x598c6a166aacbc9a68785614132301 false true 0x201 0xb2942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1441 : Excludes 13 6 29 0x9b3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b3a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (0x9b,16,4,false,[]) (by decide +kernel)

theorem end1446 (h : Pending) : Excludes 13 6 29 0x598c363a166aacbc9a68785614132301 :=
  shadow 0x598c363a166aacbc9a68785614132301 false true 0x201 0xb626942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1449 (h : Pending) : Excludes 13 6 29 0x57688c166aacbc9a68785614132301 :=
  shadow 0x57688c166aacbc9a68785614132301 false true 0x201 0x200b42299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1450 (h : Pending) : Excludes 13 6 29 0x9b36166a3cacbc9a3868785614132301 :=
  shadow 0x9b36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x35155b3aba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end1451 (h : Pending) : Excludes 13 6 29 0x69166aacbc9a68785614132301 :=
  shadow 0x69166aacbc9a68785614132301 false true 0x201 0x49929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1452 (h : Pending) : Excludes 13 6 29 0x3b36166aacbc9a3868785614132301 :=
  shadow 0x3b36166aacbc9a3868785614132301 false false 0x37576745132301 0x35155aab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end1453 (h : Pending) : Excludes 13 6 29 0x6b166aacbc9a3868785614132301 :=
  shadow 0x6b166aacbc9a3868785614132301 false false 0x37576745132301 0x155aab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end1454 (h : Pending) : Excludes 13 6 29 0x9b6a166aacbc9a3868785614132301 :=
  shadow 0x9b6a166aacbc9a3868785614132301 false false 0x37576745132301 0x5b155bba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end1455 : Excludes 13 6 29 0x7b6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x7b,16,4,false,[]) (by decide +kernel)

theorem end1457 : Excludes 13 6 29 0x9b38688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b38688c6a166aacbc9a68785614132301 0x38688c6a166aacbc9a68785614132301 0 (0x9b,4,4,false,[]) (by decide +kernel)

theorem end1458 (h : Pending) : Excludes 13 6 29 0x5738688c166aacbc9a68785614132301 :=
  shadow 0x5738688c166aacbc9a68785614132301 false true 0x201 0x60200b42299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1459 (h : Pending) : Excludes 13 6 29 0x573a6a166aacbc9a68785614132301 :=
  shadow 0x573a6a166aacbc9a68785614132301 false true 0x201 0x692942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1460 : Excludes 13 6 29 0x9b688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b688c3a6a166aacbc9a68785614132301 0x688c3a6a166aacbc9a68785614132301 0 (0x9b,4,4,false,[]) (by decide +kernel)

theorem end1461 (h : Pending) : Excludes 13 6 29 0x578c3a6a166aacbc9a68785614132301 :=
  shadow 0x578c3a6a166aacbc9a68785614132301 false true 0x201 0xb692942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1462 (h : Pending) : Excludes 13 6 29 0x5938688c166aacbc9a68785614132301 :=
  shadow 0x5938688c166aacbc9a68785614132301 false true 0x201 0x60200b42299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1463 (h : Pending) : Excludes 13 6 29 0x598c3a6a166aacbc9a68785614132301 :=
  shadow 0x598c3a6a166aacbc9a68785614132301 false true 0x201 0xb692942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1464 (h : Pending) : Excludes 13 6 29 0x59688c166aacbc9a68785614132301 :=
  shadow 0x59688c166aacbc9a68785614132301 false true 0x201 0x200b42299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1465 (h : Pending) : Excludes 13 6 29 0x5b36166a3cacbc9a3868785614132301 :=
  shadow 0x5b36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x35155a3bab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end1466 (h : Pending) : Excludes 13 6 29 0x5b6a166a3cacbc9a3868785614132301 :=
  shadow 0x5b6a166a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a155a3bab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end1467 (h : Pending) : Excludes 13 6 29 0x26c36166aacbc9a3868785614132301 :=
  shadow 0x26c36166aacbc9a3868785614132301 true false 0x488a9a784656340201 0x4a64242b 0xac9b8c7b6b564b3612 true []
    h.p84 (by decide +kernel)

theorem end1468 (h : Pending) : Excludes 13 6 29 0x576c36166aacbc9a3868785614132301 :=
  shadow 0x576c36166aacbc9a3868785614132301 false true 0x201 0x2b6242299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1469 (h : Pending) : Excludes 13 6 29 0x49ab5889576745022301 :=
  shadow 0x49ab5889576745022301 true false 0x9a785624130201 0x57 0xbcac9c7c4738271605 true [7]
    h.p51 (by decide +kernel)

theorem end1471 (h : Pending) : Excludes 13 6 29 0x6bab7989672445022301 :=
  shadow 0x6bab7989672445022301 false true 0x32301 0x2989466745 0xbc67574635241a0c false [0]
    h.p1 (by decide +kernel)

theorem end1472 : Excludes 13 6 29 0x6b688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0x6b,4,4,false,[]) (by decide +kernel)

theorem end1473 : Excludes 13 6 29 0x67688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x67688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0x67,4,4,false,[]) (by decide +kernel)

theorem end1474 (h : Pending) : Excludes 13 6 29 0x696a166aacbc9a68785614132301 :=
  shadow 0x696a166aacbc9a68785614132301 false true 0x201 0x9249929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1475 (h : Pending) : Excludes 13 6 29 0x698c6a166aacbc9a68785614132301 :=
  shadow 0x698c6a166aacbc9a68785614132301 false true 0x201 0xb09249929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1476 (h : Pending) : Excludes 13 6 29 0x578c166aacbc9a68785614132301 :=
  shadow 0x578c166aacbc9a68785614132301 false true 0x201 0xb42299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1477 : Excludes 13 6 29 0x3b363a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3b363a8a688c6a166aacbc9a68785614132301 0x363a8a688c6a166aacbc9a68785614132301 0 (0x3b,16,16,false,[]) (by decide +kernel)

theorem end1478 : Excludes 13 6 29 0x6b8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b8a688c6a166aacbc9a68785614132301 0x8a688c6a166aacbc9a68785614132301 0 (0x6b,4,4,false,[]) (by decide +kernel)

theorem end1479 : Excludes 13 6 29 0x6b3a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b3a8a688c6a166aacbc9a68785614132301 0x3a8a688c6a166aacbc9a68785614132301 0 (0x6b,4,4,false,[]) (by decide +kernel)

theorem end1480 : Excludes 13 6 29 0x3b3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b3a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (0x3b,16,4,false,[]) (by decide +kernel)

theorem end1481 (h : Pending) : Excludes 13 6 29 0x3b36166a3cacbc9a3868785614132301 :=
  shadow 0x3b36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x35155a3bab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end1482 (h : Pending) : Excludes 13 6 29 0xabbc16699a68785614132301 :=
  shadow 0xabbc16699a68785614132301 false false 0x699a68785641132301 0x46 0xbcac14 false [10]
    h.p82 (by decide +kernel)

theorem end1483 (h : Pending) : Excludes 13 6 29 0x56166aacbc9a3868785614132301 :=
  shadow 0x56166aacbc9a3868785614132301 false true 0x201 0x42299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1484 (h : Pending) : Excludes 13 6 29 0x69688c166aacbc9a68785614132301 :=
  shadow 0x69688c166aacbc9a68785614132301 false true 0x201 0x9bb049929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1485 : Excludes 13 6 29 0x69055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x69055bbc8c6b6a8a9a78462445022301 0x55bbc8c6b6a8a9a78462445022301 0 (0x69,23,23,true,[12]) (by decide +kernel)

theorem end1486 : Excludes 13 6 29 0x69bc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x69bc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x69,23,23,false,[]) (by decide +kernel)

theorem end1487 : Excludes 13 6 29 0x49055b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x49055b1cbc8c6b6a8a9a78462445022301 0x55b1cbc8c6b6a8a9a78462445022301 0 (0x49,23,23,false,[]) (by decide +kernel)

theorem end1488 : Excludes 13 6 29 0x49055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x49055bbc8c6b6a8a9a78462445022301 0x55bbc8c6b6a8a9a78462445022301 0 (0x49,23,23,true,[12]) (by decide +kernel)

theorem end1489 : Excludes 13 6 29 0x49bc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x49bc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x49,23,23,false,[]) (by decide +kernel)

theorem end1499 : Excludes 13 6 29 0x59055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x59055bbc8c6b6a8a9a78462445022301 0x55bbc8c6b6a8a9a78462445022301 0 (0x59,23,23,true,[12]) (by decide +kernel)

theorem end1500 : Excludes 13 6 29 0x595bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x595bbc055bbc8c6b6a8a9a78462445022301 0x5bbc055bbc8c6b6a8a9a78462445022301 0 (0x59,0,0,false,[]) (by decide +kernel)

theorem end1501 : Excludes 13 6 29 0x59055b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x59055b1cbc8c6b6a8a9a78462445022301 0x55b1cbc8c6b6a8a9a78462445022301 0 (0x59,23,23,false,[]) (by decide +kernel)

theorem end1502 : Excludes 13 6 29 0x59bc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x59bc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x59,23,23,false,[]) (by decide +kernel)

theorem end1507 (h : Pending) : Excludes 13 6 29 0x6c7989672445022301 :=
  shadow 0x6c7989672445022301 false false 0x201 0x1878355634 0x89796c56453423190c false [0]
    h.p0 (by decide +kernel)

theorem end1508 (h : Pending) : Excludes 13 6 29 0xacbc7a7989672445022301 :=
  shadow 0xacbc7a7989672445022301 true false 0x24341201 0x799a577856 0xab9c8a7b6b5a4938271605 true [9]
    h.p8 (by decide +kernel)

theorem end1509 (h : Pending) : Excludes 13 6 29 0xacbc077a7989672445022301 :=
  shadow 0xacbc077a7989672445022301 true false 0x77a7989672445022301 0 0 true [12]
    h.p121 (by decide +kernel)

theorem end1510 (h : Pending) : Excludes 13 6 29 0xbcab7989672445022301 :=
  shadow 0xbcab7989672445022301 false true 0x201 0x8a9a78355634 0xab9a897867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1511 : Excludes 13 6 29 0x9b8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b8a8c6a166aacbc9a68785614132301 0x8a8c6a166aacbc9a68785614132301 0 (0x9b,21,23,true,[10]) (by decide +kernel)

theorem end1512 : Excludes 13 6 29 0x9b3a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b3a8a8c6a166aacbc9a68785614132301 0x3a8a8c6a166aacbc9a68785614132301 0 (0x9b,0,1,false,[0]) (by decide +kernel)

theorem end1513 : Excludes 13 6 29 0x6b8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b8a8c6a166aacbc9a68785614132301 0x8a8c6a166aacbc9a68785614132301 0 (0x6b,21,23,true,[10]) (by decide +kernel)

theorem end1514 : Excludes 13 6 29 0x6b3a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b3a8a8c6a166aacbc9a68785614132301 0x3a8a8c6a166aacbc9a68785614132301 0 (0x6b,0,1,false,[0]) (by decide +kernel)

theorem end1515 : Excludes 13 6 29 0x376c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x376c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x37,16,4,false,[]) (by decide +kernel)

theorem end1516 (h : Pending) : Excludes 13 6 29 0x6b6a166a3cacbc9a3868785614132301 :=
  shadow 0x6b6a166a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a155a3bab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end1517 (h : Pending) : Excludes 13 6 29 0x6938688c166aacbc9a68785614132301 :=
  shadow 0x6938688c166aacbc9a68785614132301 false true 0x201 0x6b9bb049929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1518 : Excludes 13 6 29 0x24464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end1519 : Excludes 13 6 29 0x23344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end1520 (h : Pending) : Excludes 13 6 29 0x3bbc9a58576745022301 :=
  shadow 0x3bbc9a58576745022301 false true 0x32301 0x9a58576745 0xbc2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end1521 : Excludes 13 6 29 0x2cab188916671545132301 :=
  early ThreeLayers.validThirteen 0x2cab188916671545132301 0xab188916671545132301 0 (0x2c,2,3,false,[2]) (by decide +kernel)

theorem end1522 (h : Pending) : Excludes 13 6 29 0x4cab188916671545132301 :=
  shadow 0x4cab188916671545132301 false false 0x66335452301 0x9a0778 0xbcac9c8c7c4c35241202 false [4]
    h.p24 (by decide +kernel)

theorem end1524 : Excludes 13 6 29 0x2b6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b6a166aacbc9a68785614132301 0x6a166aacbc9a68785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end1525 : Excludes 13 6 29 0x2b3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b3a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x2b,16,4,false,[]) (by decide +kernel)

theorem end1526 : Excludes 13 6 29 0x273a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x273a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x27,16,4,false,[]) (by decide +kernel)

theorem end1528 : Excludes 13 6 29 0x574c36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x574c36344a3a6a166aacbc9a3868785614132301 0x4c36344a3a6a166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end1529 (h : Pending) : Excludes 13 6 29 0x25363a166aacbc9a68785614132301 :=
  shadow 0x25363a166aacbc9a68785614132301 false true 0x32301 0x50935599bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1530 (h : Pending) : Excludes 13 6 29 0x258c363a166aacbc9a68785614132301 :=
  shadow 0x258c363a166aacbc9a68785614132301 false false 0x37576745132301 0xa1a591159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end1531 : Excludes 13 6 29 0x2b6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x2b,21,21,true,[10]) (by decide +kernel)

theorem end1532 : Excludes 13 6 29 0x2bac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2bac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end1533 : Excludes 13 6 29 0x2b464a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b464a8a8c6a166aacbc9a68785614132301 0x464a8a8c6a166aacbc9a68785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end1534 : Excludes 13 6 29 0x2bbc9a78161545132301 :=
  early ThreeLayers.validThirteen 0x2bbc9a78161545132301 0xbc9a78161545132301 0 (0x2b,2,3,false,[1,2]) (by decide +kernel)

theorem end1535 (h : Pending) : Excludes 13 6 29 0x4bbc9a78161545132301 :=
  shadow 0x4bbc9a78161545132301 false false 0x611545132301 0x9a78 0xbc4c16 false [4]
    h.p27 (by decide +kernel)

theorem end1536 : Excludes 13 6 29 0x2cab8916671545132301 :=
  early ThreeLayers.validThirteen 0x2cab8916671545132301 0xab8916671545132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end1537 (h : Pending) : Excludes 13 6 29 0x1bbc9a78144656340201 :=
  shadow 0x1bbc9a78144656340201 false false 0x201 0x9a7814465634 0xbc1c false [1]
    h.p0 (by decide +kernel)

theorem end1538 : Excludes 13 6 29 0x4bbc9a78155614132301 :=
  shadow 0x4bbc9a78155614132301 false false 0x455614132301 0x9a78 0xbc6b5c1c false [1]
    f26 (by decide +kernel)

theorem end1539 (h : Pending) : Excludes 13 6 29 0x3aab5889576745022301 :=
  shadow 0x3aab5889576745022301 false true 0x32301 0x5889576745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end1540 : Excludes 13 6 29 0x47bc9a1778155614132301 :=
  shadow 0x47bc9a1778155614132301 false false 0x455614132301 0x9a78 0xbcab9c8b7c6b5c1c false []
    f26 (by decide +kernel)

theorem end1541 : Excludes 13 6 29 0x26ab8916671545132301 :=
  early ThreeLayers.validThirteen 0x26ab8916671545132301 0xab8916671545132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end1542 : Excludes 13 6 29 0x12ab8915576745022301 :=
  shadow 0x12ab8915576745022301 false false 0x141545132301 0x8967 0xbcac9a8c7a6c4c3a240c false [0]
    f29 (by decide +kernel)

theorem end1543 : Excludes 13 6 29 0x46ab8916671545132301 :=
  shadow 0x46ab8916671545132301 false false 0x141545132301 0x8967 0xbcac9a8c7a6c4c1c false [1]
    f29 (by decide +kernel)

theorem end1544 : Excludes 13 6 29 0x266a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x266a166aacbc9a68785614132301 0x6a166aacbc9a68785614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end1545 : Excludes 13 6 29 0x26688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x26688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0x26,4,4,false,[]) (by decide +kernel)

theorem end1546 : Excludes 13 6 29 0x268c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x268c6a166aacbc9a68785614132301 0x8c6a166aacbc9a68785614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end1547 : Excludes 13 6 29 0x276a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x276a166aacbc9a3868785614132301 0x6a166aacbc9a3868785614132301 0 (0x27,2,3,false,[2]) (by decide +kernel)

theorem end1548 : Excludes 13 6 29 0x233a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x233a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x23,16,4,false,[]) (by decide +kernel)

theorem end1549 : Excludes 13 6 29 0x47464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x47,4,4,false,[4]) (by decide +kernel)

theorem end1550 : Excludes 13 6 29 0x4b464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x4b,4,4,false,[4]) (by decide +kernel)

theorem end1551 : Excludes 13 6 29 0x3b344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x3b,20,20,true,[4]) (by decide +kernel)

theorem end1552 : Excludes 13 6 29 0x3363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3363a166aacbc9a68785614132301 0x363a166aacbc9a68785614132301 0 (3,18,4,false,[0]) (by decide +kernel)

theorem end1553 : Excludes 13 6 29 0x3388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (3,18,18,false,[0]) (by decide +kernel)

theorem end1554 : Excludes 13 6 29 0x38c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x38c363a166aacbc9a68785614132301 0x8c363a166aacbc9a68785614132301 0 (3,18,4,false,[0]) (by decide +kernel)

theorem end1555 (h : Pending) : Excludes 13 6 29 0x23a166aacbc9a68785614132301 :=
  shadow 0x23a166aacbc9a68785614132301 true false 0x488a9a784656340201 0x242b 0xac9b8b786b584b3812 true []
    h.p84 (by decide +kernel)

theorem end1556 (h : Pending) : Excludes 13 6 29 0x28c3a166aacbc9a68785614132301 :=
  shadow 0x28c3a166aacbc9a68785614132301 true false 0x488a9a784656340201 0x6a242b 0xac9b8b786b584b3812 true []
    h.p84 (by decide +kernel)

theorem end1557 : Excludes 13 6 29 0x33a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x33a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (3,18,18,false,[0]) (by decide +kernel)

theorem end1558 : Excludes 13 6 29 0x336166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x336166a3cacbc9a3868785614132301 0x36166a3cacbc9a3868785614132301 0 (3,18,4,false,[0]) (by decide +kernel)

theorem end1559 (h : Pending) : Excludes 13 6 29 0x2166a3cacbc9a3868785614132301 :=
  shadow 0x2166a3cacbc9a3868785614132301 true false 0x488a9a784656340201 0x246a2b 0xac9b8c7b6b564b3612 true []
    h.p84 (by decide +kernel)

theorem end1560 : Excludes 13 6 29 0x263a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x263a6a166aacbc9a68785614132301 0x3a6a166aacbc9a68785614132301 0 (0x26,16,4,false,[2]) (by decide +kernel)

theorem end1561 : Excludes 13 6 29 0x6688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6688c3a6a166aacbc9a68785614132301 0x688c3a6a166aacbc9a68785614132301 0 (6,18,18,false,[0]) (by decide +kernel)

theorem end1562 : Excludes 13 6 29 0x268c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x268c3a6a166aacbc9a68785614132301 0x8c3a6a166aacbc9a68785614132301 0 (0x26,16,4,false,[2]) (by decide +kernel)

theorem end1563 : Excludes 13 6 29 0x234a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x234a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end1574 (h : Pending) : Excludes 13 6 29 0x35099c9bab89466745022301 :=
  shadow 0x35099c9bab89466745022301 false true 0x201 0x8b8a9a78155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end1576 : Excludes 13 6 29 0x268a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x268a688c6a166aacbc9a68785614132301 0x8a688c6a166aacbc9a68785614132301 0 (0x26,4,4,false,[]) (by decide +kernel)

theorem end1577 : Excludes 13 6 29 0x263a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x263a8a688c6a166aacbc9a68785614132301 0x3a8a688c6a166aacbc9a68785614132301 0 (0x26,16,16,false,[2]) (by decide +kernel)

theorem end1578 : Excludes 13 6 29 0x638688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x638688c6a166aacbc9a68785614132301 0x38688c6a166aacbc9a68785614132301 0 (6,18,18,false,[0]) (by decide +kernel)

theorem end1579 : Excludes 13 6 29 0x2638688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2638688c166aacbc9a68785614132301 0x38688c166aacbc9a68785614132301 0 (0x26,16,4,false,[2]) (by decide +kernel)

theorem end1580 : Excludes 13 6 29 0x28ab188916671545132301 :=
  early ThreeLayers.validThirteen 0x28ab188916671545132301 0xab188916671545132301 0 (0x28,2,3,false,[2]) (by decide +kernel)

theorem end1581 (h : Pending) : Excludes 13 6 29 0x48ab188916671545132301 :=
  shadow 0x48ab188916671545132301 false false 0x6376735452301 0x89 0xbc9c8a7a675735241c02 false []
    h.p48 (by decide +kernel)

theorem end1582 : Excludes 13 6 29 0x2aab188916671545132301 :=
  early ThreeLayers.validThirteen 0x2aab188916671545132301 0xab188916671545132301 0 (0x2a,2,3,false,[2]) (by decide +kernel)

theorem end1583 (h : Pending) : Excludes 13 6 29 0x4aab188916671545132301 :=
  shadow 0x4aab188916671545132301 false false 0x6376735452301 0x89 0xbc7a675735241c02 false []
    h.p48 (by decide +kernel)

theorem end1584 (h : Pending) : Excludes 13 6 29 0x16288b8a9a78462445022301 :=
  shadow 0x16288b8a9a78462445022301 true false 0x277a7989672445022301 0 0xbcac9c8c7c6c true [6]
    h.p122 (by decide +kernel)

theorem end1585 (h : Pending) : Excludes 13 6 29 0x8aab188916671545132301 :=
  shadow 0x8aab188916671545132301 false false 0x3376735452301 0x889 0xbcac8c67574635241202 false [8]
    h.p47 (by decide +kernel)

theorem end1587 : Excludes 13 6 29 0xac277a7989672445022301 :=
  shadow 0xac277a7989672445022301 false false 0x5414132301 0x61688967 0x9a8c7a6c594837261a0c false [0]
    f12 (by decide +kernel)

theorem end1588 : Excludes 13 6 29 0x6a277a7989672445022301 :=
  early ThreeLayers.validThirteen 0x6a277a7989672445022301 0x277a7989672445022301 0 (0x6a,24,24,true,[9]) (by decide +kernel)

theorem end1591 (h : Pending) : Excludes 13 6 29 0x599a1778155614132301 :=
  shadow 0x599a1778155614132301 false false 0x66335452301 0x78 0xbcac694535241c02 false []
    h.p24 (by decide +kernel)

theorem end1592 : Excludes 13 6 29 0x2aab8916671545132301 :=
  early ThreeLayers.validThirteen 0x2aab8916671545132301 0xab8916671545132301 0 (0x2a,2,3,false,[1,2]) (by decide +kernel)

theorem end1593 (h : Pending) : Excludes 13 6 29 0x1aab8915576745022301 :=
  shadow 0x1aab8915576745022301 false false 0x3376735452301 0x89 0xbc57463a261c0c false [0]
    h.p47 (by decide +kernel)

theorem end1594 (h : Pending) : Excludes 13 6 29 0xbbc699a68785614132301 :=
  shadow 0xbbc699a68785614132301 false false 0x699a68785641132301 0 0xbc140c false [0]
    h.p82 (by decide +kernel)

theorem end1595 (h : Pending) : Excludes 13 6 29 0x3cab5889576745022301 :=
  shadow 0x3cab5889576745022301 false false 0xab89670335452301 0 0xbc9c8a7c5c463a26170c false [0]
    h.p65 (by decide +kernel)

theorem end1596 (h : Pending) : Excludes 13 6 29 0x35ab89466745022301 :=
  shadow 0x35ab89466745022301 false true 0x201 0x9a78155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end1597 (h : Pending) : Excludes 13 6 29 0x359c9bab89466745022301 :=
  shadow 0x359c9bab89466745022301 false true 0x201 0x8b8a9a78155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end1598 (h : Pending) : Excludes 13 6 29 0x35ab8904466745022301 :=
  shadow 0x35ab8904466745022301 false true 0x201 0x9a78155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end1599 (h : Pending) : Excludes 13 6 29 0x359c9bab8904466745022301 :=
  shadow 0x359c9bab8904466745022301 false true 0x201 0x8b8a9a78155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end1600 (h : Pending) : Excludes 13 6 29 0x599a78155614132301 :=
  shadow 0x599a78155614132301 false false 0x66335452301 0x78 0xbcac694535241c02 false [1]
    h.p24 (by decide +kernel)

theorem end1601 : Excludes 13 6 29 0x2b8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b8c6a166aacbc9a68785614132301 0x8c6a166aacbc9a68785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end1602 (h : Pending) : Excludes 13 6 29 0x26166aacbc9a68785614132301 :=
  shadow 0x26166aacbc9a68785614132301 false true 0x32301 0x35599bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1603 : Excludes 13 6 29 0x26688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x26688c166aacbc9a68785614132301 0x688c166aacbc9a68785614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end1604 (h : Pending) : Excludes 13 6 29 0x268c166aacbc9a68785614132301 :=
  shadow 0x268c166aacbc9a68785614132301 false false 0x37576745132301 0x91159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end1605 (h : Pending) : Excludes 13 6 29 0x26166aacbc9a3868785614132301 :=
  shadow 0x26166aacbc9a3868785614132301 false true 0x32301 0x35599bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1606 (h : Pending) : Excludes 13 6 29 0x593a166aacbc9a68785614132301 :=
  shadow 0x593a166aacbc9a68785614132301 false true 0x201 0x6942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1607 (h : Pending) : Excludes 13 6 29 0x13288c6b6a8a9a78462445022301 :=
  shadow 0x13288c6b6a8a9a78462445022301 true false 0x2445131201 0x277b4a49798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end1612 (h : Pending) : Excludes 13 6 29 0x693a6a166aacbc9a68785614132301 :=
  shadow 0x693a6a166aacbc9a68785614132301 false true 0x201 0x629249929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1613 (h : Pending) : Excludes 13 6 29 0x5b36166aacbc9a3868785614132301 :=
  shadow 0x5b36166aacbc9a3868785614132301 false false 0x37576745132301 0x35155aab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end1614 : Excludes 13 6 29 0x278c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x278c6a166aacbc9a68785614132301 0x8c6a166aacbc9a68785614132301 0 (0x27,2,3,false,[2]) (by decide +kernel)

theorem end1615 : Excludes 13 6 29 0x26ab188916671545132301 :=
  early ThreeLayers.validThirteen 0x26ab188916671545132301 0xab188916671545132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end1616 : Excludes 13 6 29 0x46ab188916671545132301 :=
  shadow 0x46ab188916671545132301 false false 0x141545132301 0x8967 0xbcac9a8c7a6c4c1c false []
    f29 (by decide +kernel)

theorem end1617 : Excludes 13 6 29 0x2b6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6a166aacbc9a3868785614132301 0x6a166aacbc9a3868785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end1618 : Excludes 13 6 29 0x266a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266a166aacbc9a3868785614132301 0x6a166aacbc9a3868785614132301 0 (0x26,16,4,false,[2]) (by decide +kernel)

theorem end1619 : Excludes 13 6 29 0x336166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x336166aacbc9a3868785614132301 0x36166aacbc9a3868785614132301 0 (3,18,4,false,[0]) (by decide +kernel)

theorem end1620 (h : Pending) : Excludes 13 6 29 0x59166aacbc9a68785614132301 :=
  shadow 0x59166aacbc9a68785614132301 false true 0x201 0x42299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1621 (h : Pending) : Excludes 13 6 29 0x25166aacbc9a68785614132301 :=
  shadow 0x25166aacbc9a68785614132301 false true 0x32301 0x35599bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1622 (h : Pending) : Excludes 13 6 29 0x5b166aacbc9a3868785614132301 :=
  shadow 0x5b166aacbc9a3868785614132301 false false 0x37576745132301 0x155aab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end1623 (h : Pending) : Excludes 13 6 29 0xb166aacbc9a3868785614132301 :=
  shadow 0xb166aacbc9a3868785614132301 false false 0x37576745132301 0x155aab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end1624 : Excludes 13 6 29 0x373aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x373aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x37,21,21,false,[]) (by decide +kernel)

theorem end1625 (h : Pending) : Excludes 13 6 29 0x573a166aacbc9a68785614132301 :=
  shadow 0x573a166aacbc9a68785614132301 false true 0x201 0x6942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1626 (h : Pending) : Excludes 13 6 29 0xb36166aacbc9a3868785614132301 :=
  shadow 0xb36166aacbc9a3868785614132301 false false 0x37576745132301 0x35155aab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end1627 : Excludes 13 6 29 0x2b688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b688c166aacbc9a68785614132301 0x688c166aacbc9a68785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end1628 (h : Pending) : Excludes 13 6 29 0x5b6c36166aacbc9a3868785614132301 :=
  shadow 0x5b6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x5b35155aab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end1629 : Excludes 13 6 29 0x7b6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x7b,21,21,true,[10]) (by decide +kernel)

theorem end1630 : Excludes 13 6 29 0x7bac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7bac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x7b,21,21,false,[]) (by decide +kernel)

theorem end1631 : Excludes 13 6 29 0x7b4a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x7b,21,21,false,[]) (by decide +kernel)

theorem end1632 : Excludes 13 6 29 0x7b3aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b3aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x7b,21,21,false,[]) (by decide +kernel)

theorem end1633 : Excludes 13 6 29 0x7bac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7bac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x7b,21,21,false,[]) (by decide +kernel)

theorem end1634 : Excludes 13 6 29 0x2b6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x2b,16,4,false,[]) (by decide +kernel)

theorem end1635 (h : Pending) : Excludes 13 6 29 0x258c166aacbc9a68785614132301 :=
  shadow 0x258c166aacbc9a68785614132301 false false 0x37576745132301 0x91159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end1636 (h : Pending) : Excludes 13 6 29 0x7cbc9a78155614132301 :=
  shadow 0x7cbc9a78155614132301 true false 0x155614132301 0x9a78 0 true [12]
    h.p31 (by decide +kernel)

theorem end1637 : Excludes 13 6 29 0x9b363a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b363a8a8c6a166aacbc9a68785614132301 0x363a8a8c6a166aacbc9a68785614132301 0 (0x9b,16,16,false,[]) (by decide +kernel)

theorem end1638 (h : Pending) : Excludes 13 6 29 0x2536166aacbc9a3868785614132301 :=
  shadow 0x2536166aacbc9a3868785614132301 false true 0x32301 0x535599bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1639 (h : Pending) : Excludes 13 6 29 0xb36166a3cacbc9a3868785614132301 :=
  shadow 0xb36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x35155a3bab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end1640 (h : Pending) : Excludes 13 6 29 0x256c36166aacbc9a3868785614132301 :=
  shadow 0x256c36166aacbc9a3868785614132301 false true 0x32301 0x5b0535599bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1641 (h : Pending) : Excludes 13 6 29 0x9b6a166a3cacbc9a3868785614132301 :=
  shadow 0x9b6a166a3cacbc9a3868785614132301 false false 0x37576745132301 0x5b155b3aba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end1643 : Excludes 13 6 29 0x3b6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b6a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x3b,21,21,true,[10]) (by decide +kernel)

theorem end1644 : Excludes 13 6 29 0x3bac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3bac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x3b,21,21,false,[]) (by decide +kernel)

theorem end1645 : Excludes 13 6 29 0x3b4a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b4a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x3b,21,21,false,[]) (by decide +kernel)

theorem end1646 (h : Pending) : Excludes 13 6 29 0x57688c3a166aacbc9a68785614132301 :=
  shadow 0x57688c3a166aacbc9a68785614132301 false true 0x201 0x200b6942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1647 (h : Pending) : Excludes 13 6 29 0x5b166a3cacbc9a3868785614132301 :=
  shadow 0x5b166a3cacbc9a3868785614132301 false false 0x37576745132301 0x155a3bab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end1651 (h : Pending) : Excludes 13 6 29 0x598c3a166aacbc9a68785614132301 :=
  shadow 0x598c3a166aacbc9a68785614132301 false true 0x201 0xb6942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1652 : Excludes 13 6 29 0x6b6aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b6aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x6b,4,4,false,[]) (by decide +kernel)

theorem end1653 : Excludes 13 6 29 0x6b3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b3a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x6b,21,21,true,[10]) (by decide +kernel)

theorem end1654 : Excludes 13 6 29 0x6bac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6bac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x6b,21,21,false,[]) (by decide +kernel)

theorem end1656 : Excludes 13 6 29 0x6b4a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b4a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x6b,21,21,false,[]) (by decide +kernel)

theorem end1657 : Excludes 13 6 29 0x276c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x276c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x27,16,4,false,[]) (by decide +kernel)

theorem end1658 : Excludes 13 6 29 0x2b3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b3a6a166aacbc9a68785614132301 0x3a6a166aacbc9a68785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end1659 (h : Pending) : Excludes 13 6 29 0x25166aacbc9a3868785614132301 :=
  shadow 0x25166aacbc9a3868785614132301 false true 0x32301 0x35599bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1660 (h : Pending) : Excludes 13 6 29 0x598c166aacbc9a68785614132301 :=
  shadow 0x598c166aacbc9a68785614132301 false true 0x201 0xb42299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1661 : Excludes 13 6 29 0x3b363a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3b363a8a8c6a166aacbc9a68785614132301 0x363a8a8c6a166aacbc9a68785614132301 0 (0x3b,16,16,false,[]) (by decide +kernel)

theorem end1662 (h : Pending) : Excludes 13 6 29 0x356c36166aacbc9a3868785614132301 :=
  shadow 0x356c36166aacbc9a3868785614132301 false true 0x201 0x2b6242299bab896047465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end1663 (h : Pending) : Excludes 13 6 29 0x9b166a3cacbc9a3868785614132301 :=
  shadow 0x9b166a3cacbc9a3868785614132301 false false 0x37576745132301 0x155b3aba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end1664 (h : Pending) : Excludes 13 6 29 0x578c3a166aacbc9a68785614132301 :=
  shadow 0x578c3a166aacbc9a68785614132301 false true 0x201 0xb6942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1665 (h : Pending) : Excludes 13 6 29 0x69688c3a166aacbc9a68785614132301 :=
  shadow 0x69688c3a166aacbc9a68785614132301 false true 0x201 0x9bb06249929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1666 : Excludes 13 6 29 0x2b38688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b38688c166aacbc9a68785614132301 0x38688c166aacbc9a68785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end1667 (h : Pending) : Excludes 13 6 29 0x6b166a3cacbc9a3868785614132301 :=
  shadow 0x6b166a3cacbc9a3868785614132301 false false 0x37576745132301 0x155a3bab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end1668 (h : Pending) : Excludes 13 6 29 0x698c3a6a166aacbc9a68785614132301 :=
  shadow 0x698c3a6a166aacbc9a68785614132301 false true 0x201 0xb0629249929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1669 : Excludes 13 6 29 0x2b8c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b8c3a6a166aacbc9a68785614132301 0x8c3a6a166aacbc9a68785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end1670 : Excludes 13 6 29 0x236c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x236c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x23,16,4,false,[]) (by decide +kernel)

theorem end1671 : Excludes 13 6 29 0x36c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x36c36166aacbc9a3868785614132301 0x6c36166aacbc9a3868785614132301 0 (3,18,4,false,[0]) (by decide +kernel)

theorem end1672 (h : Pending) : Excludes 13 6 29 0x263a166aacbc9a68785614132301 :=
  shadow 0x263a166aacbc9a68785614132301 false true 0x32301 0x935599bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1673 : Excludes 13 6 29 0x26688c3a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x26688c3a166aacbc9a68785614132301 0x688c3a166aacbc9a68785614132301 0 (0x26,16,4,false,[2]) (by decide +kernel)

theorem end1674 (h : Pending) : Excludes 13 6 29 0x268c3a166aacbc9a68785614132301 :=
  shadow 0x268c3a166aacbc9a68785614132301 false false 0x37576745132301 0xa591159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end1675 (h : Pending) : Excludes 13 6 29 0x69acbc9a58576745022301 :=
  shadow 0x69acbc9a58576745022301 false true 0x201 0x9bab8927355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1676 (h : Pending) : Excludes 13 6 29 0x4cab89576745022301 :=
  shadow 0x4cab89576745022301 false false 0x201 0x9a78165634 0xab9b8b7b6b5b4c34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1677 (h : Pending) : Excludes 13 6 29 0x69acbc9a0558576745022301 :=
  shadow 0x69acbc9a0558576745022301 false true 0x201 0x9bab893227355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1678 (h : Pending) : Excludes 13 6 29 0x9bbc9a78161545132301 :=
  shadow 0x9bbc9a78161545132301 false false 0x611545132301 0x9a78 0xbcab9c16 false [9]
    h.p27 (by decide +kernel)

theorem end1679 (h : Pending) : Excludes 13 6 29 0x4cab5989576745022301 :=
  shadow 0x4cab5989576745022301 false false 0x201 0x9a1878165634 0xab9b8b7b6b5b4c34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1680 (h : Pending) : Excludes 13 6 29 0x9bbc9a78144656340201 :=
  shadow 0x9bbc9a78144656340201 false false 0x201 0x9a7814465634 0xbcab9c false [9]
    h.p0 (by decide +kernel)

theorem end1681 : Excludes 13 6 29 0x8bbc9a58576745022301 :=
  shadow 0x8bbc9a58576745022301 false false 0x455614132301 0x9a78 0x8c78675b4c38271b0c false [0]
    f26 (by decide +kernel)

theorem end1682 (h : Pending) : Excludes 13 6 29 0x3c299bab89466745022301 :=
  shadow 0x3c299bab89466745022301 false false 0xab89670335452301 0x68 0xbcac9a8c796857463a2c0c false [0]
    h.p65 (by decide +kernel)

theorem end1683 (h : Pending) : Excludes 13 6 29 0x3c299bab8904466745022301 :=
  shadow 0x3c299bab8904466745022301 false false 0xab89670335452301 0x68 0xbcac9a8c796857463a2c0c false []
    h.p65 (by decide +kernel)

theorem end1684 (h : Pending) : Excludes 13 6 29 0x4cab055989576745022301 :=
  shadow 0x4cab055989576745022301 false false 0x201 0x9a1878165634 0xab9b8b7b6b5b4c34231b0c false []
    h.p0 (by decide +kernel)

theorem end1685 (h : Pending) : Excludes 13 6 29 0x8cab055989576745022301 :=
  shadow 0x8cab055989576745022301 false false 0x201 0x9a6168785634 0xab9b8c7867564534231b0c false []
    h.p0 (by decide +kernel)

theorem end1686 (h : Pending) : Excludes 13 6 29 0xabbc9a58576745022301 :=
  shadow 0xabbc9a58576745022301 true false 0x3656341201 0x799a78 0xbc897c67584b3a291807 true [7]
    h.p10 (by decide +kernel)

theorem end1687 : Excludes 13 6 29 0x9aacbc9a58576745022301 :=
  early ThreeLayers.validThirteen 0x9aacbc9a58576745022301 0xacbc9a58576745022301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end1688 : Excludes 13 6 29 0x8cab5889576745022301 :=
  shadow 0x8cab5889576745022301 false false 0x360335452301 0x9a78 0xab9b7c675c4738271b0c false [0]
    f20 (by decide +kernel)

theorem end1689 (h : Pending) : Excludes 13 6 29 0x4c05599bab89576745022301 :=
  shadow 0x4c05599bab89576745022301 false false 0x201 0x188a9a78165634 0xab9b8b7b6b5b4c34231b0c false []
    h.p0 (by decide +kernel)

theorem end1690 : Excludes 13 6 29 0x9aacbc9a0558576745022301 :=
  early ThreeLayers.validThirteen 0x9aacbc9a0558576745022301 0xacbc9a0558576745022301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end1691 (h : Pending) : Excludes 13 6 29 0x5c05599bab89576745022301 :=
  shadow 0x5c05599bab89576745022301 false false 0x8115576745132301 0x9a 0xbcac9c8c7a69584c3a291b0c false []
    h.p72 (by decide +kernel)

theorem end1692 : Excludes 13 6 29 0x233aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x233aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end1693 : Excludes 13 6 29 0x236a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x236a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x23,21,21,true,[10]) (by decide +kernel)

theorem end1694 : Excludes 13 6 29 0x23ac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23ac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end1695 : Excludes 13 6 29 0x234a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x234a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end1696 : Excludes 13 6 29 0x274a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end1697 (h : Pending) : Excludes 13 6 29 0x5bacbc9a0558576745022301 :=
  shadow 0x5bacbc9a0558576745022301 false false 0x66335452301 0xa19a78 0xbc7c675c4738271b0c false []
    h.p24 (by decide +kernel)

theorem end1698 (h : Pending) : Excludes 13 6 29 0x68ab5989576745022301 :=
  shadow 0x68ab5989576745022301 false true 0x201 0x9a2878355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1699 : Excludes 13 6 29 0x2c9a78155614132301 :=
  early ThreeLayers.validThirteen 0x2c9a78155614132301 0x9a78155614132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end1700 (h : Pending) : Excludes 13 6 29 0x68ab055989576745022301 :=
  shadow 0x68ab055989576745022301 false true 0x201 0x9a322878355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1701 : Excludes 13 6 29 0x48ab5889576745022301 :=
  early ThreeLayers.validThirteen 0x48ab5889576745022301 0xab5889576745022301 0 (0x48,22,22,true,[7]) (by decide +kernel)

theorem end1702 (h : Pending) : Excludes 13 6 29 0x3a299bab89466745022301 :=
  shadow 0x3a299bab89466745022301 false true 0x32301 0x199289466745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end1703 : Excludes 13 6 29 0x12299bab89466745022301 :=
  early ThreeLayers.validThirteen 0x12299bab89466745022301 0x299bab89466745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end1704 (h : Pending) : Excludes 13 6 29 0x3a299bab8904466745022301 :=
  shadow 0x3a299bab8904466745022301 false true 0x32301 0x199289466745 0xbcac2a1a0c false []
    h.p1 (by decide +kernel)

theorem end1705 : Excludes 13 6 29 0x58ab055989576745022301 :=
  shadow 0x58ab055989576745022301 false false 0x141545132301 0x8967 0xbcac9a8c5a4c37261a0c false []
    f29 (by decide +kernel)

theorem end1706 (h : Pending) : Excludes 13 6 29 0x45ab055989576745022301 :=
  shadow 0x45ab055989576745022301 false true 0x201 0x9a322878355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1707 (h : Pending) : Excludes 13 6 29 0x68599bab89576745022301 :=
  shadow 0x68599bab89576745022301 false true 0x201 0x288a9a78355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1708 (h : Pending) : Excludes 13 6 29 0x4c9a58576745022301 :=
  shadow 0x4c9a58576745022301 false false 0x201 0x8917165634 0x9a8a7a6a5a4c34231a0c false [0]
    h.p0 (by decide +kernel)

theorem end1709 : Excludes 13 6 29 0x45ab89576745022301 :=
  early ThreeLayers.validThirteen 0x45ab89576745022301 0xab89576745022301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end1710 (h : Pending) : Excludes 13 6 29 0x6805599bab89576745022301 :=
  shadow 0x6805599bab89576745022301 false true 0x201 0x32288a9a78355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1711 (h : Pending) : Excludes 13 6 29 0x4c9a0558576745022301 :=
  shadow 0x4c9a0558576745022301 false false 0x201 0x8917165634 0x9a8a7a6a5a4c34231a0c false []
    h.p0 (by decide +kernel)

theorem end1712 : Excludes 13 6 29 0x39299bab89466745022301 :=
  shadow 0x39299bab89466745022301 false false 0x360335452301 0x799a78 0xbc8c7a6958472c0c false [0]
    f20 (by decide +kernel)

theorem end1713 : Excludes 13 6 29 0x39299bab8904466745022301 :=
  shadow 0x39299bab8904466745022301 false false 0x360335452301 0x799a78 0xbc8c7a6958472c0c false []
    f20 (by decide +kernel)

theorem end1714 (h : Pending) : Excludes 13 6 29 0x5c9a0558576745022301 :=
  shadow 0x5c9a0558576745022301 false false 0x4541132301 0x8967 0x9a8a5c4c37261a0c false []
    h.p11 (by decide +kernel)

theorem end1715 : Excludes 13 6 29 0x266aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end1716 : Excludes 13 6 29 0x263a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x263a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x26,21,21,true,[10]) (by decide +kernel)

theorem end1717 : Excludes 13 6 29 0x26ac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26ac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end1718 : Excludes 13 6 29 0x259a78155614132301 :=
  early ThreeLayers.validThirteen 0x259a78155614132301 0x9a78155614132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end1719 : Excludes 13 6 29 0x264a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end1720 : Excludes 13 6 29 0x279a1778155614132301 :=
  early ThreeLayers.validThirteen 0x279a1778155614132301 0x9a1778155614132301 0 (0x27,2,3,false,[2]) (by decide +kernel)

theorem end1721 (h : Pending) : Excludes 13 6 29 0x599a0558576745022301 :=
  shadow 0x599a0558576745022301 false false 0x66335452301 0x78 0xbcac9c7c675c473827190c false []
    h.p24 (by decide +kernel)

theorem end1722 : Excludes 13 6 29 0x259a1778155614132301 :=
  early ThreeLayers.validThirteen 0x259a1778155614132301 0x9a1778155614132301 0 (0x25,2,3,false,[2]) (by decide +kernel)

theorem end1723 : Excludes 13 6 29 0x2b6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x2b,21,21,true,[10]) (by decide +kernel)

theorem end1724 : Excludes 13 6 29 0x2b4a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end1725 : Excludes 13 6 29 0x248904466745022301 :=
  early ThreeLayers.validThirteen 0x248904466745022301 0x8904466745022301 0 (0x24,4,4,false,[]) (by decide +kernel)

theorem end1726 : Excludes 13 6 29 0x268a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x268a8c6a166aacbc9a68785614132301 0x8a8c6a166aacbc9a68785614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end1727 : Excludes 13 6 29 0x263a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x263a8a8c6a166aacbc9a68785614132301 0x3a8a8c6a166aacbc9a68785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end1728 : Excludes 13 6 29 0x266a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266a166a3cacbc9a3868785614132301 0x6a166a3cacbc9a3868785614132301 0 (0x26,16,4,false,[2]) (by decide +kernel)

theorem end1729 (h : Pending) : Excludes 13 6 29 0x26166a3cacbc9a3868785614132301 :=
  shadow 0x26166a3cacbc9a3868785614132301 false true 0x32301 0x35590b9bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1735 : Excludes 13 6 29 0x89055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x89055bbc8c6b6a8a9a78462445022301 0x55bbc8c6b6a8a9a78462445022301 0 (0x89,23,23,true,[12]) (by decide +kernel)

theorem end1736 : Excludes 13 6 29 0x895bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x895bbc055bbc8c6b6a8a9a78462445022301 0x5bbc055bbc8c6b6a8a9a78462445022301 0 (0x89,0,0,false,[]) (by decide +kernel)

theorem end1737 : Excludes 13 6 29 0x89055b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x89055b1cbc8c6b6a8a9a78462445022301 0x55b1cbc8c6b6a8a9a78462445022301 0 (0x89,23,23,false,[]) (by decide +kernel)

theorem end1738 : Excludes 13 6 29 0x89bc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x89bc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x89,23,23,false,[]) (by decide +kernel)

theorem end1746 : Excludes 13 6 29 0x4c2604466745022301 :=
  early ThreeLayers.validThirteen 0x4c2604466745022301 0x2604466745022301 0 (0x4c,0,4,false,[4]) (by decide +kernel)

theorem end1747 (h : Pending) : Excludes 13 6 29 0x56088b8a9a78462445022301 :=
  shadow 0x56088b8a9a78462445022301 true false 0x568978462445022301 8 0xbcac9a7a true [10]
    h.p90 (by decide +kernel)

theorem end1750 : Excludes 13 6 29 0xac077a7989672445022301 :=
  shadow 0xac077a7989672445022301 false false 0x5414132301 0x688967 0x9a8c7a6c594837261a0c false []
    f12 (by decide +kernel)

theorem end1751 : Excludes 13 6 29 0x6a077a7989672445022301 :=
  early ThreeLayers.validThirteen 0x6a077a7989672445022301 0x77a7989672445022301 0 (0x6a,24,24,true,[9]) (by decide +kernel)

theorem end1754 : Excludes 13 6 29 0xac7a7989672445022301 :=
  shadow 0xac7a7989672445022301 false false 0x5414132301 0x688967 0x9a8c7a6c594837261a0c false [0]
    f12 (by decide +kernel)

theorem end1755 : Excludes 13 6 29 0x6a7a7989672445022301 :=
  early ThreeLayers.validThirteen 0x6a7a7989672445022301 0x7a7989672445022301 0 (0x6a,24,24,true,[9]) (by decide +kernel)

theorem end1757 (h : Pending) : Excludes 13 6 29 0x7c89672445022301 :=
  shadow 0x7c89672445022301 false true 0x201 0x78355634 0x89796956453423190c false [0]
    h.p0 (by decide +kernel)

theorem end1758 (h : Pending) : Excludes 13 6 29 0x6989672445022301 :=
  shadow 0x6989672445022301 false true 0x32301 0x466745 0xbcac9c6757463524180c false [0]
    h.p1 (by decide +kernel)

theorem end1760 (h : Pending) : Excludes 13 6 29 0x2505599bab89576745022301 :=
  shadow 0x2505599bab89576745022301 false false 0x188915576745132301 0 0xbc9c8c796a584c392a1a0c false []
    h.p86 (by decide +kernel)

theorem end1761 (h : Pending) : Excludes 13 6 29 0x579a1778155614132301 :=
  shadow 0x579a1778155614132301 false false 0x66335452301 0x78 0xbcac8c79694535241c02 false []
    h.p24 (by decide +kernel)

theorem end1762 : Excludes 13 6 29 0x2c2604466745022301 :=
  early ThreeLayers.validThirteen 0x2c2604466745022301 0x2604466745022301 0 (0x2c,0,2,false,[2]) (by decide +kernel)

theorem end1763 (h : Pending) : Excludes 13 6 29 0xb166a3cacbc9a3868785614132301 :=
  shadow 0xb166a3cacbc9a3868785614132301 false false 0x37576745132301 0x155a3bab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end1764 : Excludes 13 6 29 0x2b6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6a166a3cacbc9a3868785614132301 0x6a166a3cacbc9a3868785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end1765 : Excludes 13 6 29 0x2b4a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end1766 (h : Pending) : Excludes 13 6 29 0x2516699a68785614132301 :=
  shadow 0x2516699a68785614132301 false true 0x32301 0x355889576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end1767 (h : Pending) : Excludes 13 6 29 0x5616699a68785614132301 :=
  shadow 0x5616699a68785614132301 false false 0x66335452301 0x1878 0xbcac9c4535241c02 false []
    h.p24 (by decide +kernel)

theorem end1768 (h : Pending) : Excludes 13 6 29 0x5704488a9a784656340201 :=
  shadow 0x5704488a9a784656340201 false false 0x201 0x4477989674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1769 : Excludes 13 6 29 0x4c088b6a8a9a78462445022301 :=
  shadow 0x4c088b6a8a9a78462445022301 false true 0x5414132301 0x7a19798967 0xab9b8b7b6b5c3c231b0c false []
    f12 (by decide +kernel)

theorem end1770 (h : Pending) : Excludes 13 6 29 0x3c9a7814465634120201 :=
  shadow 0x3c9a7814465634120201 false false 0x201 0x9a7831165634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1771 (h : Pending) : Excludes 13 6 29 0x19bc488a9a784656340201 :=
  shadow 0x19bc488a9a784656340201 true false 0x13340201 0x9a68847856 0xac9b6c463b true [6]
    h.p3 (by decide +kernel)

theorem end1772 (h : Pending) : Excludes 13 6 29 0x796889672445022301 :=
  shadow 0x796889672445022301 false true 0x201 0x5778355634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1773 (h : Pending) : Excludes 13 6 29 0x3b8aab8926466745022301 :=
  shadow 0x3b8aab8926466745022301 false true 0x6376735452301 0x8189 0xbc574536271a0c false [0]
    h.p48 (by decide +kernel)

theorem end1774 (h : Pending) : Excludes 13 6 29 0x35ab8946672445022301 :=
  shadow 0x35ab8946672445022301 true false 0x13340201 0x9a783556 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end1775 (h : Pending) : Excludes 13 6 29 0x386889672445022301 :=
  shadow 0x386889672445022301 true false 0x13340201 0x577856 0xbcac9c8c6757473712 true [8]
    h.p3 (by decide +kernel)

theorem end1777 : Excludes 13 6 29 0x695cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x695cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x69,23,23,false,[]) (by decide +kernel)

theorem end1778 : Excludes 13 6 29 0x2cab8967161545132301 :=
  early ThreeLayers.validThirteen 0x2cab8967161545132301 0xab8967161545132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end1781 (h : Pending) : Excludes 13 6 29 0x1cbc9a78144656340201 :=
  shadow 0x1cbc9a78144656340201 false false 0x465641132301 0x9a78 0x6c5b3c2b140c false [0]
    h.p25 (by decide +kernel)

theorem end1782 (h : Pending) : Excludes 13 6 29 0x6bbc9a78161545132301 :=
  shadow 0x6bbc9a78161545132301 false false 0x611545132301 0x9a78 0xbc6c16 false [6]
    h.p27 (by decide +kernel)

theorem end1783 (h : Pending) : Excludes 13 6 29 0x6cab893715576745132301 :=
  shadow 0x6cab893715576745132301 false true 0x201 0x9a786042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1784 (h : Pending) : Excludes 13 6 29 0x48bc8a9a78465634120201 :=
  shadow 0x48bc8a9a78465634120201 true false 0x4878465634120201 0x9a 0xac9b7b6c573b true [6]
    h.p66 (by decide +kernel)

theorem end1785 : Excludes 13 6 29 0x895cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x895cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x89,23,23,false,[]) (by decide +kernel)

theorem end1787 : Excludes 13 6 29 0x78566a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x78566a8a9a78462445022301 0x566a8a9a78462445022301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end1788 (h : Pending) : Excludes 13 6 29 0x898c6b6a8a9a78462445022301 :=
  shadow 0x898c6b6a8a9a78462445022301 false true 0x611545132301 0x8b6a698978 0xbcac9c8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end1789 (h : Pending) : Excludes 13 6 29 0x8a6b9bab8946672445022301 :=
  shadow 0x8a6b9bab8946672445022301 false true 0x17671545132301 0x19a989 0xbcac9a8c67574735251303 false [8]
    h.p52 (by decide +kernel)

theorem end1790 (h : Pending) : Excludes 13 6 29 0x798b6a8a9a78462445022301 :=
  shadow 0x798b6a8a9a78462445022301 false true 0x611545132301 0x9a689878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end1791 (h : Pending) : Excludes 13 6 29 0x8bbc6a8a9a78462445022301 :=
  shadow 0x8bbc6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end1792 (h : Pending) : Excludes 13 6 29 0x8bbc8a9a78462445022301 :=
  shadow 0x8bbc8a9a78462445022301 false true 0x611545132301 0x8a9a78 0xbc8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end1793 (h : Pending) : Excludes 13 6 29 0x898b8a9a78462445022301 :=
  shadow 0x898b8a9a78462445022301 false true 0x611545132301 0x8a8978 0xbcac9c8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end1794 (h : Pending) : Excludes 13 6 29 0x898b6a8a9a78462445022301 :=
  shadow 0x898b6a8a9a78462445022301 false true 0x611545132301 0x8a698978 0xbcac9c8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end1795 (h : Pending) : Excludes 13 6 29 0x187aab7989672445022301 :=
  shadow 0x187aab7989672445022301 true false 0x3656341201 0x799a0778 0xbc9c786a5a493827 true [9]
    h.p10 (by decide +kernel)

theorem end1796 (h : Pending) : Excludes 13 6 29 0x587aab7989672445022301 :=
  shadow 0x587aab7989672445022301 false true 0x32301 0x788972674145 0xbcac9a8c4a35241a0c false [0]
    h.p1 (by decide +kernel)

theorem end1797 (h : Pending) : Excludes 13 6 29 0x467aab7989672445022301 :=
  shadow 0x467aab7989672445022301 false true 0x6376735452301 0x6889 0xbc9c8a67574735251a0c false [0]
    h.p48 (by decide +kernel)

theorem end1798 (h : Pending) : Excludes 13 6 29 0x8c8b8a9a78462445022301 :=
  shadow 0x8c8b8a9a78462445022301 false true 0x611545132301 0x8a9a78 0xbc8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end1799 (h : Pending) : Excludes 13 6 29 0x8c8b6a8a9a78462445022301 :=
  shadow 0x8c8b6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end1800 (h : Pending) : Excludes 13 6 29 0x24ab5889576745022301 :=
  shadow 0x24ab5889576745022301 false true 0x6376735452301 0x89 0xbcac9a8c7c675c34271205 false [5]
    h.p48 (by decide +kernel)

theorem end1801 (h : Pending) : Excludes 13 6 29 0xacab8947672445022301 :=
  shadow 0xacab8947672445022301 false true 0x3376735452301 0x89 0xbcac675634271205 false [10]
    h.p47 (by decide +kernel)

theorem end1802 (h : Pending) : Excludes 13 6 29 0x8a9bab8947672445022301 :=
  shadow 0x8a9bab8947672445022301 false true 0x3376735452301 0xa989 0xbcac9a8c675634271205 false [8]
    h.p47 (by decide +kernel)

theorem end1803 (h : Pending) : Excludes 13 6 29 0x4bbc9a784656340201 :=
  shadow 0x4bbc9a784656340201 false false 0x201 0x9a78465634 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end1804 (h : Pending) : Excludes 13 6 29 0x8a9bab8915576745022301 :=
  shadow 0x8a9bab8915576745022301 false false 0x6376735452301 0xa989 0xbcac9a8c57462613 false [8]
    h.p48 (by decide +kernel)

theorem end1805 (h : Pending) : Excludes 13 6 29 0x798a9a78462445022301 :=
  shadow 0x798a9a78462445022301 false true 0x611545132301 0x9878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end1806 (h : Pending) : Excludes 13 6 29 0x796a8a9a78462445022301 :=
  shadow 0x796a8a9a78462445022301 false true 0x611545132301 0x689878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end1807 (h : Pending) : Excludes 13 6 29 0x57299bab89466745022301 :=
  shadow 0x57299bab89466745022301 false true 0x201 0x588a9a78355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1808 : Excludes 13 6 29 0x786889672445022301 :=
  early ThreeLayers.validThirteen 0x786889672445022301 0x6889672445022301 0 (0x78,8,8,false,[6]) (by decide +kernel)

theorem end1809 : Excludes 13 6 29 0x56299bab89466745022301 :=
  early ThreeLayers.validThirteen 0x56299bab89466745022301 0x299bab89466745022301 0 (0x56,6,6,false,[4]) (by decide +kernel)

theorem end1810 (h : Pending) : Excludes 13 6 29 0x8a5c5b9bab8925576745022301 :=
  shadow 0x8a5c5b9bab8925576745022301 false true 0x201 0x8b80588a9a78355634 0xbc9c8c7a69584736251403 false [8]
    h.p0 (by decide +kernel)

theorem end1811 (h : Pending) : Excludes 13 6 29 0x8cab8925576745022301 :=
  shadow 0x8cab8925576745022301 false false 0x201 0x9a3668785634 0xab9b8c7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1812 (h : Pending) : Excludes 13 6 29 0x5c299bab89466745022301 :=
  shadow 0x5c299bab89466745022301 false true 0x201 0x388a9a78155634 0xab9b8b7b6b5b4b34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end1813 (h : Pending) : Excludes 13 6 29 0x7c6889672445022301 :=
  shadow 0x7c6889672445022301 false true 0x201 0x1778355634 0x89796956453423190c false [0]
    h.p0 (by decide +kernel)

theorem end1814 (h : Pending) : Excludes 13 6 29 0x796b6a8a9a78462445022301 :=
  shadow 0x796b6a8a9a78462445022301 false true 0x611545132301 0x6a689878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end1815 (h : Pending) : Excludes 13 6 29 0x9b9a78462445022301 :=
  shadow 0x9b9a78462445022301 false true 0x611545132301 0x78 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end1816 (h : Pending) : Excludes 13 6 29 0x14bc488a9a784656340201 :=
  shadow 0x14bc488a9a784656340201 true false 0x17671335452301 0x9a68 0xac9b8b786c56473b2806 true [6]
    h.p41 (by decide +kernel)

theorem end1817 (h : Pending) : Excludes 13 6 29 0x468915576745022301 :=
  shadow 0x468915576745022301 false true 0x201 0x7842355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1818 (h : Pending) : Excludes 13 6 29 0x138926466745022301 :=
  shadow 0x138926466745022301 false true 0x201 0x7815355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1819 (h : Pending) : Excludes 13 6 29 0x68477989672445022301 :=
  shadow 0x68477989672445022301 false true 0x201 0x725778355634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1820 (h : Pending) : Excludes 13 6 29 0x48477989672445022301 :=
  shadow 0x48477989672445022301 false true 0x201 0x725778355634 0xbcac9c786c584c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1822 (h : Pending) : Excludes 13 6 29 0x3c785634120201 :=
  shadow 0x3c785634120201 false false 0x201 0x785634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1823 (h : Pending) : Excludes 13 6 29 0x148915576745022301 :=
  shadow 0x148915576745022301 true false 0x23131201 0x786445 0xbcac9c8c7c5c352406 true [5]
    h.p6 (by decide +kernel)

theorem end1824 (h : Pending) : Excludes 13 6 29 0x469bab8915576745022301 :=
  shadow 0x469bab8915576745022301 false true 0x201 0x8a9a7842355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1825 (h : Pending) : Excludes 13 6 29 0x139bab8926466745022301 :=
  shadow 0x139bab8926466745022301 false true 0x201 0x8a9a7815355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1826 (h : Pending) : Excludes 13 6 29 0x136b9bab8926466745022301 :=
  shadow 0x136b9bab8926466745022301 false true 0x201 0x5a8a9a7815355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1828 (h : Pending) : Excludes 13 6 29 0x7c9a78465634120201 :=
  shadow 0x7c9a78465634120201 false false 0x201 0x9a68785634 0x8c7c6857463524130c false [0]
    h.p0 (by decide +kernel)

theorem end1829 (h : Pending) : Excludes 13 6 29 0x149bab8915576745022301 :=
  shadow 0x149bab8915576745022301 true false 0x23131201 0x8a9a786445 0xbcac9c8c7c5c352406 true [5]
    h.p6 (by decide +kernel)

theorem end1830 (h : Pending) : Excludes 13 6 29 0x9bbc8a9a78465634120201 :=
  shadow 0x9bbc8a9a78465634120201 false false 0x201 0xab897846563412 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end1831 (h : Pending) : Excludes 13 6 29 0x579a78465634120201 :=
  shadow 0x579a78465634120201 false false 0x201 0x8967453412 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1832 (h : Pending) : Excludes 13 6 29 0x579a4878465634120201 :=
  shadow 0x579a4878465634120201 false false 0x201 0x894767453412 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1833 (h : Pending) : Excludes 13 6 29 0x499a78465634120201 :=
  shadow 0x499a78465634120201 false false 0x201 0x7846563412 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end1834 (h : Pending) : Excludes 13 6 29 0x599a4878465634120201 :=
  shadow 0x599a4878465634120201 false false 0x201 0x894767453412 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1835 (h : Pending) : Excludes 13 6 29 0x799a4878465634120201 :=
  shadow 0x799a4878465634120201 false false 0x201 0x894746563412 0xbcac9c8c7c false [7]
    h.p0 (by decide +kernel)

theorem end1837 (h : Pending) : Excludes 13 6 29 0x4bbc8a9a78465634120201 :=
  shadow 0x4bbc8a9a78465634120201 false false 0x201 0x8a9a7846563412 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end1838 (h : Pending) : Excludes 13 6 29 0x136c6b9bab8926466745022301 :=
  shadow 0x136c6b9bab8926466745022301 false true 0x201 0x5b5a8a9a7815355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1839 (h : Pending) : Excludes 13 6 29 0x466b6a8a9a78462445022301 :=
  shadow 0x466b6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc6c5c4c35251303 false [4]
    h.p27 (by decide +kernel)

theorem end1840 : Excludes 13 6 29 0x457aab7989671445132301 :=
  shadow 0x457aab7989671445132301 false false 0x141545132301 0x798967 0xbcac7c false [7]
    f29 (by decide +kernel)

theorem end1841 (h : Pending) : Excludes 13 6 29 0x3c9a4878465634120201 :=
  shadow 0x3c9a4878465634120201 false false 0x201 0x9a1878165634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1842 (h : Pending) : Excludes 13 6 29 0x7c9a4878465634120201 :=
  shadow 0x7c9a4878465634120201 false false 0x201 0x9a6168785634 0x8c7c6857463524130c false [0]
    h.p0 (by decide +kernel)

theorem end1843 (h : Pending) : Excludes 13 6 29 0x3c9a78465634120201 :=
  shadow 0x3c9a78465634120201 false false 0x201 0x9a78165634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1844 (h : Pending) : Excludes 13 6 29 0x4c9a4878465634120201 :=
  shadow 0x4c9a4878465634120201 true false 0x161335452301 0x9a78 0x8c6858483c2c1807 true [2]
    h.p19 (by decide +kernel)

theorem end1846 (h : Pending) : Excludes 13 6 29 0x9c9a4878465634120201 :=
  shadow 0x9c9a4878465634120201 false false 0x201 0x6a9a68785634 0xac9c8a796857463524130c false [0]
    h.p0 (by decide +kernel)

theorem end1847 (h : Pending) : Excludes 13 6 29 0x8a5b9bab8925576745022301 :=
  shadow 0x8a5b9bab8925576745022301 false true 0x201 0x80588a9a78355634 0xbc9c8c7a69584736251403 false [8]
    h.p0 (by decide +kernel)

theorem end1848 (h : Pending) : Excludes 13 6 29 0x79566a8a9a78462445022301 :=
  shadow 0x79566a8a9a78462445022301 false true 0x611545132301 0x46689878 0xbcac9c897c4535251303 false [7]
    h.p27 (by decide +kernel)

theorem end1851 (h : Pending) : Excludes 13 6 29 0x4bbc8a9a784656340201 :=
  shadow 0x4bbc8a9a784656340201 false false 0x201 0x8a9a78465634 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end1852 (h : Pending) : Excludes 13 6 29 0x2bab5889576745022301 :=
  shadow 0x2bab5889576745022301 false true 0x32301 0x5889576745 0xbc231a0c false [0]
    h.p1 (by decide +kernel)

theorem end1853 (h : Pending) : Excludes 13 6 29 0x49bc8a9a784656340201 :=
  shadow 0x49bc8a9a784656340201 false false 0x201 0xab8978465634 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end1854 (h : Pending) : Excludes 13 6 29 0x357aab7989672445022301 :=
  shadow 0x357aab7989672445022301 true false 0x13340201 0x699a687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end1855 (h : Pending) : Excludes 13 6 29 0x8a8947672445022301 :=
  shadow 0x8a8947672445022301 false true 0x3376735452301 0 0xbcac9c8c675634271205 false [8]
    h.p47 (by decide +kernel)

theorem end1856 (h : Pending) : Excludes 13 6 29 0x245889576745022301 :=
  shadow 0x245889576745022301 false true 0x6376735452301 0 0xbcac9c8c7c675c34271205 false [5]
    h.p48 (by decide +kernel)

theorem end1857 (h : Pending) : Excludes 13 6 29 0x4cbc488a9a784656340201 :=
  shadow 0x4cbc488a9a784656340201 true false 0x488a9a784656340201 0 0 true [12]
    h.p84 (by decide +kernel)

theorem end1858 (h : Pending) : Excludes 13 6 29 0x4aacbc9a48784656340201 :=
  shadow 0x4aacbc9a48784656340201 true false 0x488a9a784656340201 0 0xac9b8c7b6c5b3b true [6]
    h.p84 (by decide +kernel)

theorem end1859 (h : Pending) : Excludes 13 6 29 0x35599bab89576745022301 :=
  shadow 0x35599bab89576745022301 true false 0x488a9a784656340201 0 0xbcac9c8c7c6c5c34 true [5]
    h.p84 (by decide +kernel)

theorem end1860 (h : Pending) : Excludes 13 6 29 0x7c9a78044656341201 :=
  shadow 0x7c9a78044656341201 false false 0x201 0x9a68785634 0x8c7c6857463524130c false [0]
    h.p0 (by decide +kernel)

theorem end1861 (h : Pending) : Excludes 13 6 29 0x9b9a78561514132301 :=
  shadow 0x9b9a78561514132301 false false 0x465641132301 0x78 0xbcac9c14 false [9]
    h.p25 (by decide +kernel)

theorem end1862 (h : Pending) : Excludes 13 6 29 0x5aacbc9a48784656340201 :=
  shadow 0x5aacbc9a48784656340201 false false 0x201 0x9bab8947674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1863 (h : Pending) : Excludes 13 6 29 0x7aacbc9a48784656340201 :=
  shadow 0x7aacbc9a48784656340201 false false 0x201 0x9bab8947465634 0xbcac9c8c7c false [7]
    h.p0 (by decide +kernel)

theorem end1864 (h : Pending) : Excludes 13 6 29 0x799c9bab89474656340201 :=
  shadow 0x799c9bab89474656340201 false false 0x201 0x9bab8947465634 0x9c7c false [7]
    h.p0 (by decide +kernel)

theorem end1865 (h : Pending) : Excludes 13 6 29 0x399bab89474656340201 :=
  shadow 0x399bab89474656340201 true false 0x144656341201 0x7978 0xbc796c5a4738291807 true [6]
    h.p22 (by decide +kernel)

theorem end1866 (h : Pending) : Excludes 13 6 29 0x9b9a78161545132301 :=
  shadow 0x9b9a78161545132301 false false 0x611545132301 0x78 0xbcac9c16 false [9]
    h.p27 (by decide +kernel)

theorem end1867 (h : Pending) : Excludes 13 6 29 0x499a784656340201 :=
  shadow 0x499a784656340201 false false 0x201 0x78465634 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end1868 (h : Pending) : Excludes 13 6 29 0x8c8925576745022301 :=
  shadow 0x8c8925576745022301 false false 0x201 0x3668785634 0x8c786756453423190c false [0]
    h.p0 (by decide +kernel)

theorem end1870 (h : Pending) : Excludes 13 6 29 0x3c34120201 :=
  shadow 0x3c34120201 false false 0x201 0x34 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1871 (h : Pending) : Excludes 13 6 29 0x4615576745022301 :=
  shadow 0x4615576745022301 false true 0x201 0x42355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end1872 (h : Pending) : Excludes 13 6 29 0x1326466745022301 :=
  shadow 0x1326466745022301 false true 0x201 0x15355634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1874 (h : Pending) : Excludes 13 6 29 0x3c5634120201 :=
  shadow 0x3c5634120201 false false 0x201 0x5634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1875 (h : Pending) : Excludes 13 6 29 0x1415576745022301 :=
  shadow 0x1415576745022301 true false 0x23131201 0x6445 0xbcac9c8c7c5c352406 true [5]
    h.p6 (by decide +kernel)

theorem end1877 (h : Pending) : Excludes 13 6 29 0x7c78465634120201 :=
  shadow 0x7c78465634120201 false false 0x201 0x68785634 0x8c7c6857463524130c false [0]
    h.p0 (by decide +kernel)

theorem end1878 (h : Pending) : Excludes 13 6 29 0x574878465634120201 :=
  shadow 0x574878465634120201 false false 0x201 0x4767453412 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1879 (h : Pending) : Excludes 13 6 29 0x5778465634120201 :=
  shadow 0x5778465634120201 false false 0x201 0x67453412 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1880 (h : Pending) : Excludes 13 6 29 0x3c465634120201 :=
  shadow 0x3c465634120201 false false 0x201 0x165634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1881 (h : Pending) : Excludes 13 6 29 0x4778465634120201 :=
  shadow 0x4778465634120201 false false 0x201 0x46563412 0xbcac9c8c7c4c false [4]
    h.p0 (by decide +kernel)

theorem end1883 (h : Pending) : Excludes 13 6 29 0x3c78465634120201 :=
  shadow 0x3c78465634120201 false false 0x201 0x78165634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1884 (h : Pending) : Excludes 13 6 29 0x4c4878465634120201 :=
  shadow 0x4c4878465634120201 true false 0x161335452301 0x78 0x8c6858483c2c1807 true [2]
    h.p19 (by decide +kernel)

theorem end1885 (h : Pending) : Excludes 13 6 29 0x3c4878465634120201 :=
  shadow 0x3c4878465634120201 false false 0x201 0x1878165634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1886 (h : Pending) : Excludes 13 6 29 0x7c4878465634120201 :=
  shadow 0x7c4878465634120201 false false 0x201 0x6168785634 0x8c7c6857463524130c false [0]
    h.p0 (by decide +kernel)

theorem end1887 (h : Pending) : Excludes 13 6 29 0x3c8a9a78465634120201 :=
  shadow 0x3c8a9a78465634120201 false false 0x201 0x8a9a78165634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end1888 (h : Pending) : Excludes 13 6 29 0x498a9a78465634120201 :=
  shadow 0x498a9a78465634120201 false false 0x201 0x897846563412 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end1889 (h : Pending) : Excludes 13 6 29 0x578a9a78465634120201 :=
  shadow 0x578a9a78465634120201 false false 0x201 0x798967453412 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1890 (h : Pending) : Excludes 13 6 29 0x4a9a4878465634120201 :=
  shadow 0x4a9a4878465634120201 true false 0x4878465634120201 0 0xbcac8c796c5939 true [6]
    h.p66 (by decide +kernel)

theorem end1891 (h : Pending) : Excludes 13 6 29 0x488a9a78465634120201 :=
  shadow 0x488a9a78465634120201 true false 0x4878465634120201 0 0xbcac796c5739 true [6]
    h.p66 (by decide +kernel)

theorem end1892 (h : Pending) : Excludes 13 6 29 0x6cab8915576745132301 :=
  shadow 0x6cab8915576745132301 false true 0x201 0x9a7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1893 (h : Pending) : Excludes 13 6 29 0x18bc8a9a78144656340201 :=
  shadow 0x18bc8a9a78144656340201 true false 0x17671335452301 0x9a08 0xac9b8b7b6858483828 true [10]
    h.p41 (by decide +kernel)

theorem end1894 (h : Pending) : Excludes 13 6 29 0x595c5b9bab8925576745022301 :=
  shadow 0x595c5b9bab8925576745022301 false false 0xaab79896735452301 0x39a3 0xbc9c8a7c6a5c4a3b2a false [5]
    h.p78 (by decide +kernel)

theorem end1895 (h : Pending) : Excludes 13 6 29 0x58bc8a9a78144656340201 :=
  shadow 0x58bc8a9a78144656340201 false false 0x201 0xab798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1896 (h : Pending) : Excludes 13 6 29 0x188c6b6a8a9a78462445022301 :=
  shadow 0x188c6b6a8a9a78462445022301 false true 0x611545132301 0x6b6a8a9a78 0x8c5c4c35251c03 false [1]
    h.p27 (by decide +kernel)

theorem end1897 (h : Pending) : Excludes 13 6 29 0x1c9a78044656341201 :=
  shadow 0x1c9a78044656341201 false false 0x201 0x9a78465634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end1898 (h : Pending) : Excludes 13 6 29 0x5aab89671514132301 :=
  shadow 0x5aab89671514132301 false false 0x4541132301 0x8967 0xbcac5c14 false [5]
    h.p11 (by decide +kernel)

theorem end1899 (h : Pending) : Excludes 13 6 29 0x199bab8915576745022301 :=
  shadow 0x199bab8915576745022301 true false 0x17671335452301 0x889 0xbc8a796859483928 true [11]
    h.p41 (by decide +kernel)

theorem end1900 (h : Pending) : Excludes 13 6 29 0x366c6b9bab8926466745022301 :=
  shadow 0x366c6b9bab8926466745022301 false true 0x37ab79896735452301 0x3a0a 0xab786956493c271205 false [3]
    h.p80 (by decide +kernel)

theorem end1901 (h : Pending) : Excludes 13 6 29 0x1c9bab8926466745022301 :=
  shadow 0x1c9bab8926466745022301 false true 0xab89376735452301 8 0xac9c8b574536271b0c false [0]
    h.p67 (by decide +kernel)

theorem end1902 : Excludes 13 6 29 0x256c6b9bab8926466745022301 :=
  early ThreeLayers.validThirteen 0x256c6b9bab8926466745022301 0x6c6b9bab8926466745022301 0 (0x25,6,6,false,[4]) (by decide +kernel)

theorem end1903 (h : Pending) : Excludes 13 6 29 0x1c6b9bab8926466745022301 :=
  shadow 0x1c6b9bab8926466745022301 false true 0xab89376735452301 0x3808 0xac9c8b574536271b0c false [0]
    h.p67 (by decide +kernel)

theorem end1904 (h : Pending) : Excludes 13 6 29 0x588c6b6a8a9a78462445022301 :=
  shadow 0x588c6b6a8a9a78462445022301 false true 0x611545132301 0x6b6a8a9a78 0x8c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end1905 (h : Pending) : Excludes 13 6 29 0x257aab7989671445132301 :=
  shadow 0x257aab7989671445132301 true false 0x9a785624130201 0x6968 0xbcac9c8c7c6c5c4c3c01 true [3]
    h.p51 (by decide +kernel)

theorem end1906 (h : Pending) : Excludes 13 6 29 0x3a6c6b9bab8926466745022301 :=
  shadow 0x3a6c6b9bab8926466745022301 false true 0x32301 0x6a62928916466745 0xac2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end1907 : Excludes 13 6 29 0x49bc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x49bc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x49,23,23,true,[12]) (by decide +kernel)

theorem end1908 (h : Pending) : Excludes 13 6 29 0x58bc8a9a78465634120201 :=
  shadow 0x58bc8a9a78465634120201 false false 0xab89670335452301 0x91 0xbcac5c493827160c false [0]
    h.p65 (by decide +kernel)

theorem end1909 (h : Pending) : Excludes 13 6 29 0x19bc699a68785614132301 :=
  shadow 0x19bc699a68785614132301 false false 0x4668785641132301 0x9a 0xbcab9c6c14 false [6]
    h.p68 (by decide +kernel)

theorem end1910 (h : Pending) : Excludes 13 6 29 0xabbc699a68785614132301 :=
  shadow 0xabbc699a68785614132301 false false 0x699a68785641132301 0 0xbcac14 false [10]
    h.p82 (by decide +kernel)

theorem end1911 (h : Pending) : Excludes 13 6 29 0x199c9bab89474656340201 :=
  shadow 0x199c9bab89474656340201 false false 0x201 0x9bab8947465634 0x9c1c false [1]
    h.p0 (by decide +kernel)

theorem end1912 (h : Pending) : Excludes 13 6 29 0x3a9bab8926466745022301 :=
  shadow 0x3a9bab8926466745022301 false true 0x32301 0x928916466745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end1913 (h : Pending) : Excludes 13 6 29 0x3a6b9bab8926466745022301 :=
  shadow 0x3a6b9bab8926466745022301 false true 0x32301 0x62928916466745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end1914 : Excludes 13 6 29 0x259bab8926466745022301 :=
  early ThreeLayers.validThirteen 0x259bab8926466745022301 0x9bab8926466745022301 0 (0x25,6,6,false,[4]) (by decide +kernel)

theorem end1915 (h : Pending) : Excludes 13 6 29 0x56bc8a9a78462445022301 :=
  shadow 0x56bc8a9a78462445022301 false true 0x4541132301 0xab798967 0xbcac9c8c7c6c4c3c2c1303 false [2]
    h.p11 (by decide +kernel)

theorem end1916 : Excludes 13 6 29 0x569bab8946672445022301 :=
  shadow 0x569bab8946672445022301 false true 0x141545132301 0x798967 0xbcac9a8c7a6c5c4c35251303 false [4]
    f29 (by decide +kernel)

theorem end1917 : Excludes 13 6 29 0x78bc8a9a784656340201 :=
  early ThreeLayers.validThirteen 0x78bc8a9a784656340201 0xbc8a9a784656340201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end1918 : Excludes 13 6 29 0x67ab7989671445132301 :=
  early ThreeLayers.validThirteen 0x67ab7989671445132301 0xab7989671445132301 0 (0x67,24,24,true,[9]) (by decide +kernel)

theorem end1919 : Excludes 13 6 29 0x495bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x495bbc8c6b6a8a9a78462445022301 0x5bbc8c6b6a8a9a78462445022301 0 (0x49,23,23,true,[12]) (by decide +kernel)

theorem end1920 : Excludes 13 6 29 0x49bc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x49bc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x49,23,23,false,[]) (by decide +kernel)

theorem end1921 (h : Pending) : Excludes 13 6 29 0x3bab8926466745022301 :=
  shadow 0x3bab8926466745022301 false true 0x6376735452301 0x89 0xbc574536271a0c false [0]
    h.p48 (by decide +kernel)

theorem end1926 : Excludes 13 6 29 0x695bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x695bbc8c6b6a8a9a78462445022301 0x5bbc8c6b6a8a9a78462445022301 0 (0x69,23,23,true,[12]) (by decide +kernel)

theorem end1927 : Excludes 13 6 29 0x69bc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x69bc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x69,23,23,false,[]) (by decide +kernel)

theorem end1928 : Excludes 13 6 29 0x4a9bab8947672445022301 :=
  shadow 0x4a9bab8947672445022301 false true 0x37670335452301 0x9689 0xbcac7c6a574735251a0c false [0]
    f44 (by decide +kernel)

theorem end1930 : Excludes 13 6 29 0x59bc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x59bc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x59,23,23,false,[]) (by decide +kernel)

theorem end1932 : Excludes 13 6 29 0x78bc8a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x78bc8a9a78144656340201 0xbc8a9a78144656340201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end1933 (h : Pending) : Excludes 13 6 29 0x3aab8925576745022301 :=
  shadow 0x3aab8925576745022301 false true 0x32301 0x8915576745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end1934 : Excludes 13 6 29 0x78bc4a8a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x78bc4a8a9a78144656340201 0xbc4a8a9a78144656340201 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end1935 (h : Pending) : Excludes 13 6 29 0x57bc8a9a78465634120201 :=
  shadow 0x57bc8a9a78465634120201 false false 0x201 0xab798967453412 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1936 : Excludes 13 6 29 0x45ab89576745130201 :=
  early ThreeLayers.validThirteen 0x45ab89576745130201 0xab89576745130201 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end1937 (h : Pending) : Excludes 13 6 29 0x189bab8915576745022301 :=
  shadow 0x189bab8915576745022301 true false 0x16671335452301 0x889 0xbc796859483928 true [11]
    h.p38 (by decide +kernel)

theorem end1938 (h : Pending) : Excludes 13 6 29 0x16299bab89466745022301 :=
  shadow 0x16299bab89466745022301 false true 0xa77989672545022301 0 0xbc9a786a56493425170c false [0]
    h.p93 (by decide +kernel)

theorem end1939 (h : Pending) : Excludes 13 6 29 0x596889672445022301 :=
  shadow 0x596889672445022301 false true 0x6376735452301 0 0xbcac9c786c5634271205 false [6]
    h.p48 (by decide +kernel)

theorem end1940 : Excludes 13 6 29 0x89bc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x89bc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x89,23,23,true,[12]) (by decide +kernel)

theorem end1941 : Excludes 13 6 29 0x895bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x895bbc8c6b6a8a9a78462445022301 0x5bbc8c6b6a8a9a78462445022301 0 (0x89,23,23,true,[12]) (by decide +kernel)

theorem end1942 : Excludes 13 6 29 0x89bc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x89bc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x89,23,23,false,[]) (by decide +kernel)

theorem end1943 (h : Pending) : Excludes 13 6 29 0x585c5b9bab8925576745022301 :=
  shadow 0x585c5b9bab8925576745022301 false false 0xaab79896735452301 0x39a3 0xbc9c8a7c6a5c4a3b2a false [5]
    h.p78 (by decide +kernel)

theorem end1944 (h : Pending) : Excludes 13 6 29 0x685c5b9bab8925576745022301 :=
  shadow 0x685c5b9bab8925576745022301 false true 0x201 0x2b2a8a9a7852355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1945 (h : Pending) : Excludes 13 6 29 0x689bab8925576745022301 :=
  shadow 0x689bab8925576745022301 false true 0x201 0x8a9a7852355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1946 (h : Pending) : Excludes 13 6 29 0x696b6a8a9a78462445022301 :=
  shadow 0x696b6a8a9a78462445022301 false true 0x611545132301 0x6a698978 0xbcac9c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end1947 (h : Pending) : Excludes 13 6 29 0x496b6a8a9a78462445022301 :=
  shadow 0x496b6a8a9a78462445022301 false true 0x611545132301 0x6a698978 0xbcac9c5c4c35251303 false [4]
    h.p27 (by decide +kernel)

theorem end1948 (h : Pending) : Excludes 13 6 29 0x6a9bab8947672445022301 :=
  shadow 0x6a9bab8947672445022301 false true 0x3376735452301 0x9a89 0xbcac7c6c5634271205 false [6]
    h.p47 (by decide +kernel)

theorem end1949 (h : Pending) : Excludes 13 6 29 0x799bab8926466745022301 :=
  shadow 0x799bab8926466745022301 false false 0x7a7989672445022301 0 0xbcac9a8c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end1950 (h : Pending) : Excludes 13 6 29 0x796c6b9bab8926466745022301 :=
  shadow 0x796c6b9bab8926466745022301 false false 0x7a7989672445022301 0x4b49 0xbcac9a8c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end1952 : Excludes 13 6 29 0x5aab8925576745022301 :=
  shadow 0x5aab8925576745022301 false false 0x36670335452301 0x89 0xbcac7a6c5a4c3a2c1a0c false [0]
    f42 (by decide +kernel)

theorem end1953 : Excludes 13 6 29 0x28ab5889576745022301 :=
  shadow 0x28ab5889576745022301 false false 0x36670335452301 0x89 0xbcac9a8c7c675c4737231a0c false [0]
    f42 (by decide +kernel)

theorem end1954 (h : Pending) : Excludes 13 6 29 0x1c8926466745022301 :=
  shadow 0x1c8926466745022301 false true 0x201 0x7815355634 0x897969594939120c false [0]
    h.p0 (by decide +kernel)

theorem end1955 : Excludes 13 6 29 0x258926466745022301 :=
  early ThreeLayers.validThirteen 0x258926466745022301 0x8926466745022301 0 (0x25,6,6,false,[4]) (by decide +kernel)

theorem end1956 : Excludes 13 6 29 0x4c477989672445022301 :=
  shadow 0x4c477989672445022301 false false 0x8225576745022301 0 0x79685948392c190c false [0]
    f76 (by decide +kernel)

theorem end1957 (h : Pending) : Excludes 13 6 29 0x2c5889576745022301 :=
  shadow 0x2c5889576745022301 false false 0x201 0x4778465634 0x8979695949392c190c false [0]
    h.p0 (by decide +kernel)

theorem end1958 (h : Pending) : Excludes 13 6 29 0x688925576745022301 :=
  shadow 0x688925576745022301 false true 0x201 0x7852355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1959 (h : Pending) : Excludes 13 6 29 0x568b8a9a78462445022301 :=
  shadow 0x568b8a9a78462445022301 true false 0x568978462445022301 0 0xbcac9a7a true [10]
    h.p90 (by decide +kernel)

theorem end1960 : Excludes 13 6 29 0x9b5cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x9b5cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x9b,23,23,false,[]) (by decide +kernel)

theorem end1961 (h : Pending) : Excludes 13 6 29 0x569a78462445022301 :=
  shadow 0x569a78462445022301 false true 0x4541132301 0x8967 0xbcac9c8c7c6c4c3c2c1303 false [2]
    h.p11 (by decide +kernel)

theorem end1963 : Excludes 13 6 29 0x57ab477989672445022301 :=
  shadow 0x57ab477989672445022301 false true 0x8225576745022301 0x9a 0xbcac9c8c786c5c45362c1407 false [2]
    f76 (by decide +kernel)

theorem end1964 : Excludes 13 6 29 0x568946672445022301 :=
  shadow 0x568946672445022301 false true 0x141545132301 0x67 0xbcac9c8c786c5c4c35251303 false [4]
    f29 (by decide +kernel)

theorem end1965 (h : Pending) : Excludes 13 6 29 0x6ab7989671445132301 :=
  shadow 0x6ab7989671445132301 false true 0x201 0x9a6878562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end1966 : Excludes 13 6 29 0x9aacbc9a48784656340201 :=
  early ThreeLayers.validThirteen 0x9aacbc9a48784656340201 0xacbc9a48784656340201 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end1967 : Excludes 13 6 29 0x899bab89474656340201 :=
  early ThreeLayers.validThirteen 0x899bab89474656340201 0x9bab89474656340201 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end1968 : Excludes 13 6 29 0x349a784656340201 :=
  early ThreeLayers.validThirteen 0x349a784656340201 0x9a784656340201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end1969 : Excludes 13 6 29 0x891cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x891cbc8c6b6a8a9a78462445022301 0x1cbc8c6b6a8a9a78462445022301 0 (0x89,23,23,false,[]) (by decide +kernel)

theorem end1971 : Excludes 13 6 29 0x695b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x695b1cbc8c6b6a8a9a78462445022301 0x5b1cbc8c6b6a8a9a78462445022301 0 (0x69,23,23,false,[]) (by decide +kernel)

theorem end1972 : Excludes 13 6 29 0x895b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x895b1cbc8c6b6a8a9a78462445022301 0x5b1cbc8c6b6a8a9a78462445022301 0 (0x89,23,23,false,[]) (by decide +kernel)

theorem end1973 : Excludes 13 6 29 0x256b9bab8926466745022301 :=
  early ThreeLayers.validThirteen 0x256b9bab8926466745022301 0x6b9bab8926466745022301 0 (0x25,6,6,false,[4]) (by decide +kernel)

theorem end1974 : Excludes 13 6 29 0x495cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x495cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x49,23,23,false,[]) (by decide +kernel)

theorem end1975 (h : Pending) : Excludes 13 6 29 0x58bc4a8a9a78144656340201 :=
  shadow 0x58bc4a8a9a78144656340201 false false 0x201 0xab49798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end1976 : Excludes 13 6 29 0x491cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x491cbc8c6b6a8a9a78462445022301 0x1cbc8c6b6a8a9a78462445022301 0 (0x49,23,23,false,[]) (by decide +kernel)

theorem end1977 : Excludes 13 6 29 0x495b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x495b1cbc8c6b6a8a9a78462445022301 0x5b1cbc8c6b6a8a9a78462445022301 0 (0x49,23,23,false,[]) (by decide +kernel)

theorem end1979 (h : Pending) : Excludes 13 6 29 0x685b9bab8925576745022301 :=
  shadow 0x685b9bab8925576745022301 false true 0x201 0x2a8a9a7852355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end1980 (h : Pending) : Excludes 13 6 29 0x576aacbc9a3868785614132301 :=
  shadow 0x576aacbc9a3868785614132301 false true 0x201 0x299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end1981 (h : Pending) : Excludes 13 6 29 0x26aacbc9a3868785614132301 :=
  shadow 0x26aacbc9a3868785614132301 true false 0x488a9a784656340201 0x2b 0xac9b8c7b6b564b3612 true []
    h.p84 (by decide +kernel)

theorem end1982 (h : Pending) : Excludes 13 6 29 0x456a166aacbc9a3868785614132301 :=
  shadow 0x456a166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x59155937 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end1983 : Excludes 13 6 29 0x4b3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b3a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x4b,16,4,false,[]) (by decide +kernel)

theorem end1984 : Excludes 13 6 29 0x473a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x473a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x47,16,4,false,[]) (by decide +kernel)

theorem end1985 (h : Pending) : Excludes 13 6 29 0x46688c166aacbc9a68785614132301 :=
  shadow 0x46688c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x577b1559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end1986 (h : Pending) : Excludes 13 6 29 0x69363a166aacbc9a68785614132301 :=
  shadow 0x69363a166aacbc9a68785614132301 false true 0x201 0x696249929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1987 : Excludes 13 6 29 0x676c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x67,16,4,false,[]) (by decide +kernel)

theorem end1988 : Excludes 13 6 29 0x376a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x376a166aacbc9a3868785614132301 0x6a166aacbc9a3868785614132301 0 (0x37,16,16,false,[]) (by decide +kernel)

theorem end1989 : Excludes 13 6 29 0x673a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x673a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x67,16,16,false,[]) (by decide +kernel)

theorem end1993 (h : Pending) : Excludes 13 6 29 0x698c363a166aacbc9a68785614132301 :=
  shadow 0x698c363a166aacbc9a68785614132301 false true 0x201 0xb0696249929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end1996 (h : Pending) : Excludes 13 6 29 0x155c5b9bab8915576745132301 :=
  shadow 0x155c5b9bab8915576745132301 false false 0x37ab79896735452301 0x7b1b 0x9c79684635241c02 false [1]
    h.p80 (by decide +kernel)

theorem end1997 (h : Pending) : Excludes 13 6 29 0x165c5b9bab8915576745132301 :=
  shadow 0x165c5b9bab8915576745132301 true false 0x161335452301 0x3b3a8a9a78 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end2000 (h : Pending) : Excludes 13 6 29 0x6cbc9a78155614132301 :=
  shadow 0x6cbc9a78155614132301 true false 0x155614132301 0x9a78 0 true [12]
    h.p31 (by decide +kernel)

theorem end2001 (h : Pending) : Excludes 13 6 29 0x6cbc9a1778155614132301 :=
  shadow 0x6cbc9a1778155614132301 true false 0x155614132301 0x9a1778 0 true [12]
    h.p31 (by decide +kernel)

theorem end2002 (h : Pending) : Excludes 13 6 29 0x3abc9a58576745022301 :=
  shadow 0x3abc9a58576745022301 false true 0x201 0xab6968785634 0xbcac897867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end2003 (h : Pending) : Excludes 13 6 29 0x5bbc9a3868785614132301 :=
  shadow 0x5bbc9a3868785614132301 false false 0x37576745132301 0x9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end2004 (h : Pending) : Excludes 13 6 29 0x3abc9a0558576745022301 :=
  shadow 0x3abc9a0558576745022301 false true 0x201 0xab6968785634 0xbcac897867564523140c false []
    h.p0 (by decide +kernel)

theorem end2005 (h : Pending) : Excludes 13 6 29 0x4cbc9a78155614132301 :=
  shadow 0x4cbc9a78155614132301 true false 0x155614132301 0x9a78 0 true [12]
    h.p31 (by decide +kernel)

theorem end2006 (h : Pending) : Excludes 13 6 29 0x4cbc9a1778155614132301 :=
  shadow 0x4cbc9a1778155614132301 true false 0x155614132301 0x9a1778 0 true [12]
    h.p31 (by decide +kernel)

theorem end2007 (h : Pending) : Excludes 13 6 29 0x79bc4a288a9a78144656340201 :=
  shadow 0x79bc4a288a9a78144656340201 false false 0x201 0xab4829987814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end2008 (h : Pending) : Excludes 13 6 29 0x79bc684a288a9a78144656340201 :=
  shadow 0x79bc684a288a9a78144656340201 false false 0x201 0xab694829987814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end2009 : Excludes 13 6 29 0x26bc9a1778155614132301 :=
  early ThreeLayers.validThirteen 0x26bc9a1778155614132301 0xbc9a1778155614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end2010 : Excludes 13 6 29 0x4bc9a1778155614132301 :=
  early ThreeLayers.validThirteen 0x4bc9a1778155614132301 0xbc9a1778155614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end2011 (h : Pending) : Excludes 13 6 29 0x698c6aacbc9a68785614132301 :=
  shadow 0x698c6aacbc9a68785614132301 true false 0x161335452301 0x8b8a9a78 0x897b68594b3a291807 true []
    h.p19 (by decide +kernel)

theorem end2012 (h : Pending) : Excludes 13 6 29 0x68ab89576745130201 :=
  shadow 0x68ab89576745130201 false false 0x201 0x9a78564513 0xbcac9c8c7c6c false [6]
    h.p0 (by decide +kernel)

theorem end2013 (h : Pending) : Excludes 13 6 29 0x35ab896745022301 :=
  shadow 0x35ab896745022301 false true 0x201 0x9a785634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end2014 (h : Pending) : Excludes 13 6 29 0x57bc288a9a78144656340201 :=
  shadow 0x57bc288a9a78144656340201 false false 0x201 0xab27798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2015 (h : Pending) : Excludes 13 6 29 0x29bc4a288a9a78144656340201 :=
  shadow 0x29bc4a288a9a78144656340201 false false 0x201 0xab4928897814465634 0xbcac9c2c false [2]
    h.p0 (by decide +kernel)

theorem end2017 : Excludes 13 6 29 0x46bc9a1778155614132301 :=
  shadow 0x46bc9a1778155614132301 false false 0x5414132301 0xab8967 0xbcac9c8c7c6c5c451c false []
    f12 (by decide +kernel)

theorem end2018 (h : Pending) : Excludes 13 6 29 0x359a7814465634120201 :=
  shadow 0x359a7814465634120201 false false 0x201 0x896715543412 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end2019 (h : Pending) : Excludes 13 6 29 0x46ab8925576745130201 :=
  shadow 0x46ab8925576745130201 false false 0x201 0x9a7826654513 0xbcac9c8c7c6c564c false [4]
    h.p0 (by decide +kernel)

theorem end2020 : Excludes 13 6 29 0x24ab8967161545132301 :=
  early ThreeLayers.validThirteen 0x24ab8967161545132301 0xab8967161545132301 0 (0x24,2,3,false,[1,2]) (by decide +kernel)

theorem end2021 (h : Pending) : Excludes 13 6 29 0x57ab6968785614132301 :=
  shadow 0x57ab6968785614132301 false true 0x32301 0x9a58576745 0xbcac9c7c675c4837261504 false [5]
    h.p1 (by decide +kernel)

theorem end2022 (h : Pending) : Excludes 13 6 29 0x57ab693868785614132301 :=
  shadow 0x57ab693868785614132301 false true 0x32301 0x9a7058576745 0xbcac9c7c675c4837261504 false [5]
    h.p1 (by decide +kernel)

theorem end2023 : Excludes 13 6 29 0x27ab188916671545132301 :=
  early ThreeLayers.validThirteen 0x27ab188916671545132301 0xab188916671545132301 0 (0x27,2,3,false,[2]) (by decide +kernel)

theorem end2024 (h : Pending) : Excludes 13 6 29 0x47ab188916671545132301 :=
  shadow 0x47ab188916671545132301 true false 0x161335452301 0x9a1778 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end2025 : Excludes 13 6 29 0x18bc9a0558576745022301 :=
  shadow 0x18bc9a0558576745022301 false false 0x5414132301 0xab8967 0xbcac9c8c4c3726150c false []
    f12 (by decide +kernel)

theorem end2026 : Excludes 13 6 29 0x18bc9a58576745022301 :=
  shadow 0x18bc9a58576745022301 false false 0x5414132301 0xab8967 0xbcac9c8c4c3726150c false [0]
    f12 (by decide +kernel)

theorem end2027 (h : Pending) : Excludes 13 6 29 0x57bc9a784656341201 :=
  shadow 0x57bc9a784656341201 false true 0x201 0xab89674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end2028 (h : Pending) : Excludes 13 6 29 0x7abc699a68785614132301 :=
  shadow 0x7abc699a68785614132301 true false 0x9a785624130201 0x6b68 0xbcab9c8c564b38271605 true [8]
    h.p51 (by decide +kernel)

theorem end2029 (h : Pending) : Excludes 13 6 29 0x13bc9a48784656340201 :=
  shadow 0x13bc9a48784656340201 true false 0x13340201 0x9a784656 0xac9b8c7b6c5b true [6]
    h.p3 (by decide +kernel)

theorem end2030 (h : Pending) : Excludes 13 6 29 0x2bbc9a78144656340201 :=
  shadow 0x2bbc9a78144656340201 true false 0x13340201 0x9a782656 0x6c463b12 true [6]
    h.p3 (by decide +kernel)

theorem end2031 (h : Pending) : Excludes 13 6 29 0x2cab8915576745022301 :=
  shadow 0x2cab8915576745022301 false false 0x201 0xab8974465634 0x675747372c170c false [0]
    h.p0 (by decide +kernel)

theorem end2032 (h : Pending) : Excludes 13 6 29 0x6cab8925576745130201 :=
  shadow 0x6cab8925576745130201 false true 0x32301 0x9a78255645 0xbcac9c8c7c6c03 false [6]
    h.p1 (by decide +kernel)

theorem end2033 (h : Pending) : Excludes 13 6 29 0x3cbc9a78144656340201 :=
  shadow 0x3cbc9a78144656340201 false true 0x32301 0x9a78622545 0x6b5b4b2b160c false [0]
    h.p1 (by decide +kernel)

theorem end2034 (h : Pending) : Excludes 13 6 29 0x36ab8925576745022301 :=
  shadow 0x36ab8925576745022301 false true 0x32301 0x8967155245 0xbcac9a8c7a6c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2035 (h : Pending) : Excludes 13 6 29 0x14ab8925576745130201 :=
  shadow 0x14ab8925576745130201 true false 0x13340201 0x9a782656 0xbcac9c8c7c56 true [7]
    h.p3 (by decide +kernel)

theorem end2036 (h : Pending) : Excludes 13 6 29 0x36ab8915576745022301 :=
  shadow 0x36ab8915576745022301 false true 0x32301 0x9a78655245 0xbcac9c8c7c6c26160c false [0]
    h.p1 (by decide +kernel)

theorem end2037 (h : Pending) : Excludes 13 6 29 0x79bc288a9a78144656340201 :=
  shadow 0x79bc288a9a78144656340201 false false 0x201 0xab29987814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end2038 : Excludes 13 6 29 0x59bc699a68785614132301 :=
  early ThreeLayers.validThirteen 0x59bc699a68785614132301 0xbc699a68785614132301 0 (0x59,23,23,true,[8]) (by decide +kernel)

theorem end2039 (h : Pending) : Excludes 13 6 29 0x19bc288a9a78144656340201 :=
  shadow 0x19bc288a9a78144656340201 false false 0x201 0xab28897814465634 0xbcac9c1c false [1]
    h.p0 (by decide +kernel)

theorem end2040 (h : Pending) : Excludes 13 6 29 0x25ab693868785614132301 :=
  shadow 0x25ab693868785614132301 false true 0x32301 0x9a5807576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2041 : Excludes 13 6 29 0x4734464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4734464a6a36166aacbc9a3868785614132301 0x34464a6a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[6]) (by decide +kernel)

theorem end2042 : Excludes 13 6 29 0x6736344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6736344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x67,20,20,true,[4]) (by decide +kernel)

theorem end2043 : Excludes 13 6 29 0x2636344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2636344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2044 : Excludes 13 6 29 0x4b34464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b34464a6a36166aacbc9a3868785614132301 0x34464a6a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[6]) (by decide +kernel)

theorem end2045 : Excludes 13 6 29 0x4b34464a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b34464a6a36166a3cacbc9a3868785614132301 0x34464a6a36166a3cacbc9a3868785614132301 0 (0x4b,20,20,true,[6]) (by decide +kernel)

theorem end2046 : Excludes 13 6 29 0x6b36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b36344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x6b,20,20,true,[4]) (by decide +kernel)

theorem end2047 (h : Pending) : Excludes 13 6 29 0x496889672445022301 :=
  shadow 0x496889672445022301 false true 0x3376735452301 0 0xbcac9c786c5634271205 false [6]
    h.p47 (by decide +kernel)

theorem end2049 : Excludes 13 6 29 0x2b6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6a3a36166a3cacbc9a3868785614132301 0x6a3a36166a3cacbc9a3868785614132301 0 (0x2b,16,4,false,[]) (by decide +kernel)

theorem end2050 : Excludes 13 6 29 0x2b366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x2b,16,4,false,[]) (by decide +kernel)

theorem end2052 : Excludes 13 6 29 0x26bc9a78155614132301 :=
  early ThreeLayers.validThirteen 0x26bc9a78155614132301 0xbc9a78155614132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end2053 (h : Pending) : Excludes 13 6 29 0x16bc9a58576745022301 :=
  shadow 0x16bc9a58576745022301 true false 0x9a785624130201 0x15 0xbcab9c8b7c4b362501 true [7]
    h.p51 (by decide +kernel)

theorem end2054 (h : Pending) : Excludes 13 6 29 0x16bc9a0558576745022301 :=
  shadow 0x16bc9a0558576745022301 true false 0x9a785624130201 0x1215 0xbcab9c8b7c4b362501 true [7]
    h.p51 (by decide +kernel)

theorem end2055 : Excludes 13 6 29 0x23464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end2056 : Excludes 13 6 29 0x4b688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end2057 : Excludes 13 6 29 0x9b363a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b363a8a688c6a166aacbc9a68785614132301 0x363a8a688c6a166aacbc9a68785614132301 0 (0x9b,16,16,false,[]) (by decide +kernel)

theorem end2058 : Excludes 13 6 29 0x7b3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b3a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (0x7b,16,4,false,[]) (by decide +kernel)

theorem end2059 : Excludes 13 6 29 0x28464a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x28464a8a8c6a166aacbc9a68785614132301 0x464a8a8c6a166aacbc9a68785614132301 0 (0x28,2,2,false,[2]) (by decide +kernel)

theorem end2060 (h : Pending) : Excludes 13 6 29 0x7abc16699a68785614132301 :=
  shadow 0x7abc16699a68785614132301 true false 0x9a785624130201 0x606b68 0xbcab9c8c564b38271605 true [8]
    h.p51 (by decide +kernel)

theorem end2061 (h : Pending) : Excludes 13 6 29 0x45363a166aacbc9a68785614132301 :=
  shadow 0x45363a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x35391559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end2062 : Excludes 13 6 29 0x4bc9a78155614132301 :=
  early ThreeLayers.validThirteen 0x4bc9a78155614132301 0xbc9a78155614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end2063 (h : Pending) : Excludes 13 6 29 0x25bc9a785624130201 :=
  shadow 0x25bc9a785624130201 false false 0x201 0xab89674513 0xbcac9c8c7c6c5c4c2c false [2]
    h.p0 (by decide +kernel)

theorem end2064 (h : Pending) : Excludes 13 6 29 0x25bc9a785614132301 :=
  shadow 0x25bc9a785614132301 false true 0x32301 0xab896745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2065 (h : Pending) : Excludes 13 6 29 0x13bc9a58576745022301 :=
  shadow 0x13bc9a58576745022301 false true 0x201 0xab8947465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2066 : Excludes 13 6 29 0x12bc9a58576745022301 :=
  early ThreeLayers.validThirteen 0x12bc9a58576745022301 0xbc9a58576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end2067 (h : Pending) : Excludes 13 6 29 0x57bc9a3868785614132301 :=
  shadow 0x57bc9a3868785614132301 false true 0x201 0xab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end2068 : Excludes 13 6 29 0x273aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x273aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2069 : Excludes 13 6 29 0x43a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x43a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2070 : Excludes 13 6 29 0x37464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x37,20,20,true,[6]) (by decide +kernel)

theorem end2071 : Excludes 13 6 29 0x2b388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (0x2b,16,4,false,[]) (by decide +kernel)

theorem end2072 : Excludes 13 6 29 0x2b3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b3a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (0x2b,16,4,false,[]) (by decide +kernel)

theorem end2073 : Excludes 13 6 29 0x4b6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b6a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[10,11]) (by decide +kernel)

theorem end2074 : Excludes 13 6 29 0x4bac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4bac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end2075 : Excludes 13 6 29 0x4b4a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b4a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end2076 : Excludes 13 6 29 0x4b8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b8a688c6a166aacbc9a68785614132301 0x8a688c6a166aacbc9a68785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end2077 : Excludes 13 6 29 0x4b3a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b3a8a688c6a166aacbc9a68785614132301 0x3a8a688c6a166aacbc9a68785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end2079 : Excludes 13 6 29 0x43a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x43a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2080 : Excludes 13 6 29 0x24363a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x24363a8a688c6a166aacbc9a68785614132301 0x363a8a688c6a166aacbc9a68785614132301 0 (0x24,16,16,false,[]) (by decide +kernel)

theorem end2081 : Excludes 13 6 29 0x2b4a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4a6a3a36166a3cacbc9a3868785614132301 0x4a6a3a36166a3cacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2082 : Excludes 13 6 29 0x59bc16699a68785614132301 :=
  early ThreeLayers.validThirteen 0x59bc16699a68785614132301 0xbc16699a68785614132301 0 (0x59,23,23,true,[8]) (by decide +kernel)

theorem end2083 (h : Pending) : Excludes 13 6 29 0x26aacbc9a68785614132301 :=
  shadow 0x26aacbc9a68785614132301 true false 0x488a9a784656340201 0x2b 0xbcab9c8b7c6b5c4b3c12 true [3]
    h.p84 (by decide +kernel)

theorem end2084 (h : Pending) : Excludes 13 6 29 0x28c6aacbc9a68785614132301 :=
  shadow 0x28c6aacbc9a68785614132301 true false 0x488a9a784656340201 0x6a2b 0xbcab9c8b7c6b5c4b3c12 true [3]
    h.p84 (by decide +kernel)

theorem end2085 (h : Pending) : Excludes 13 6 29 0x19bc04488a9a784656340201 :=
  shadow 0x19bc04488a9a784656340201 true false 0x13340201 0x9a0668847856 0xac9b6c463b true [6]
    h.p3 (by decide +kernel)

theorem end2086 (h : Pending) : Excludes 13 6 29 0x458c363a166aacbc9a68785614132301 :=
  shadow 0x458c363a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b35391559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end2088 (h : Pending) : Excludes 13 6 29 0x29a785614132301 :=
  shadow 0x29a785614132301 false true 0x201 0x89674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2089 (h : Pending) : Excludes 13 6 29 0x453a6a166aacbc9a68785614132301 :=
  shadow 0x453a6a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x39591559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end2090 (h : Pending) : Excludes 13 6 29 0x2bc9a68785614132301 :=
  shadow 0x2bc9a68785614132301 false true 0x201 0xab8957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2091 (h : Pending) : Excludes 13 6 29 0x2bc9a3868785614132301 :=
  shadow 0x2bc9a3868785614132301 false true 0x201 0xab890757674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2092 (h : Pending) : Excludes 13 6 29 0x2ab89671545132301 :=
  shadow 0x2ab89671545132301 false true 0x201 0x9a78562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2093 : Excludes 13 6 29 0x27ab8916671545132301 :=
  early ThreeLayers.validThirteen 0x27ab8916671545132301 0xab8916671545132301 0 (0x27,2,3,false,[1,2]) (by decide +kernel)

theorem end2094 (h : Pending) : Excludes 13 6 29 0x47ab8916671545132301 :=
  shadow 0x47ab8916671545132301 true false 0x161335452301 0x9a78 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end2097 (h : Pending) : Excludes 13 6 29 0x26ab8925576745130201 :=
  shadow 0x26ab8925576745130201 false false 0x201 0x9a7825564513 0xbcac9c8c7c6c2c false [2]
    h.p0 (by decide +kernel)

theorem end2098 (h : Pending) : Excludes 13 6 29 0x13ab8925576745022301 :=
  shadow 0x13ab8925576745022301 false true 0x201 0x9a7814465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2099 (h : Pending) : Excludes 13 6 29 0x2ab893715576745132301 :=
  shadow 0x2ab893715576745132301 false true 0x201 0x9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2100 (h : Pending) : Excludes 13 6 29 0x35ab89474656341201 :=
  shadow 0x35ab89474656341201 true false 0x3656341201 0x9a78 0xbcac9c8c7c6c45 true [6]
    h.p10 (by decide +kernel)

theorem end2101 (h : Pending) : Excludes 13 6 29 0x4c9a78465634120201 :=
  shadow 0x4c9a78465634120201 true false 0x4534120201 0x8967 0xac9c8c7c6c5a3a true [6]
    h.p9 (by decide +kernel)

theorem end2102 : Excludes 13 6 29 0x566b9bab892604466745022301 :=
  shadow 0x566b9bab892604466745022301 false false 0x54497989672445022301 0 0xbcac9a8c7a6c4c0c false []
    f113 (by decide +kernel)

theorem end2103 (h : Pending) : Excludes 13 6 29 0x568c6aacbc9a68785614132301 :=
  shadow 0x568c6aacbc9a68785614132301 true false 0x161335452301 0x8b8a9a78 0x584b3a291807 true []
    h.p19 (by decide +kernel)

theorem end2104 : Excludes 13 6 29 0x43a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x43a6a166aacbc9a68785614132301 0x3a6a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2105 : Excludes 13 6 29 0x4688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4688c3a6a166aacbc9a68785614132301 0x688c3a6a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2106 : Excludes 13 6 29 0x48c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x48c3a6a166aacbc9a68785614132301 0x8c3a6a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2107 (h : Pending) : Excludes 13 6 29 0x126aacbc9a3868785614132301 :=
  shadow 0x126aacbc9a3868785614132301 false false 0x37576745132301 0x599bab89 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end2108 (h : Pending) : Excludes 13 6 29 0x26363a166aacbc9a68785614132301 :=
  shadow 0x26363a166aacbc9a68785614132301 false true 0x32301 0x50935599bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2109 : Excludes 13 6 29 0x26366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x26,16,4,false,[]) (by decide +kernel)

theorem end2110 (h : Pending) : Excludes 13 6 29 0x126aacbc9a68785614132301 :=
  shadow 0x126aacbc9a68785614132301 false false 0x37ab79896735452301 0x1b 0xbcac9b8a7c6b5a4c3b2a1c false [1]
    h.p80 (by decide +kernel)

theorem end2111 (h : Pending) : Excludes 13 6 29 0x128c6aacbc9a68785614132301 :=
  shadow 0x128c6aacbc9a68785614132301 false false 0x37ab79896735452301 0x591b 0xbcac9b8a7c6b5a4c3b2a1c false [1]
    h.p80 (by decide +kernel)

theorem end2112 (h : Pending) : Excludes 13 6 29 0x576aacbc9a68785614132301 :=
  shadow 0x576aacbc9a68785614132301 false true 0x201 0x299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end2113 (h : Pending) : Excludes 13 6 29 0x9b6aacbc9a3868785614132301 :=
  shadow 0x9b6aacbc9a3868785614132301 false false 0x37576745132301 0x5bba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end2114 (h : Pending) : Excludes 13 6 29 0xabc699a68785614132301 :=
  shadow 0xabc699a68785614132301 true false 0x9a785624130201 0x6268 0xac9b4c3c2b true [3]
    h.p51 (by decide +kernel)

theorem end2115 (h : Pending) : Excludes 13 6 29 0xcbc9a785614132301 :=
  shadow 0xcbc9a785614132301 true false 0x9a785624130201 0 0x4c3c2b true [3]
    h.p51 (by decide +kernel)

theorem end2116 (h : Pending) : Excludes 13 6 29 0x38bc9a78465634120201 :=
  shadow 0x38bc9a78465634120201 true false 0x4534120201 0xab8967 0xbcac9c8c6c564734 true [6]
    h.p9 (by decide +kernel)

theorem end2117 (h : Pending) : Excludes 13 6 29 0x13bc9a784656340201 :=
  shadow 0x13bc9a784656340201 true false 0x13340201 0x9a7856 0xac9b8c7b6c5b true [6]
    h.p3 (by decide +kernel)

theorem end2118 (h : Pending) : Excludes 13 6 29 0x25ab89671445132301 :=
  shadow 0x25ab89671445132301 true false 0x9a785624130201 0 0xbcac9c8c7c6c5c4c3c01 true [3]
    h.p51 (by decide +kernel)

theorem end2119 (h : Pending) : Excludes 13 6 29 0x13ab89474656340201 :=
  shadow 0x13ab89474656340201 true false 0x13340201 0x896745 0xbcac9a8c7a6c5a true [6]
    h.p3 (by decide +kernel)

theorem end2120 (h : Pending) : Excludes 13 6 29 0x578c6aacbc9a68785614132301 :=
  shadow 0x578c6aacbc9a68785614132301 false true 0x201 0xb299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end2121 (h : Pending) : Excludes 13 6 29 0x1a9c9bab89474656340201 :=
  shadow 0x1a9c9bab89474656340201 true false 0x13340201 0x9a94896756 0xbcab6c463b true [6]
    h.p3 (by decide +kernel)

theorem end2122 (h : Pending) : Excludes 13 6 29 0x9bc699a68785614132301 :=
  shadow 0x9bc699a68785614132301 true false 0x2445131201 0x9a383767 0xbcab9c8c5b4837261301 true [8]
    h.p16 (by decide +kernel)

theorem end2123 (h : Pending) : Excludes 13 6 29 0x29bc288a9a78144656340201 :=
  shadow 0x29bc288a9a78144656340201 false false 0x201 0xab28897814465634 0xbcac9c2c false [2]
    h.p0 (by decide +kernel)

theorem end2124 (h : Pending) : Excludes 13 6 29 0x4ab89671545132301 :=
  shadow 0x4ab89671545132301 false true 0x201 0x9a78562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2125 (h : Pending) : Excludes 13 6 29 0x35bc9a48784656341201 :=
  shadow 0x35bc9a48784656341201 false true 0x201 0xab8957675434 0xbcac9c8c7c6c5c453c1201 false [3]
    h.p0 (by decide +kernel)

theorem end2126 (h : Pending) : Excludes 13 6 29 0x57bc9a48784656341201 :=
  shadow 0x57bc9a48784656341201 false true 0x201 0xab8947674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end2127 : Excludes 13 6 29 0x2cbc9a78161545132301 :=
  early ThreeLayers.validThirteen 0x2cbc9a78161545132301 0xbc9a78161545132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end2128 (h : Pending) : Excludes 13 6 29 0x4cbc9a78161545132301 :=
  shadow 0x4cbc9a78161545132301 true false 0x161335452301 0x9a78 0x352402 true [12]
    h.p19 (by decide +kernel)

theorem end2129 (h : Pending) : Excludes 13 6 29 0x13bc9a48784656341201 :=
  shadow 0x13bc9a48784656341201 false false 0xab89376735452301 0 0xbcac9c8c7c6c5c4c3c2c1c false [1]
    h.p67 (by decide +kernel)

theorem end2130 (h : Pending) : Excludes 13 6 29 0x3cab8915576745022301 :=
  shadow 0x3cab8915576745022301 false false 0xab89376735452301 0 0xbcac9a8c57463a26130c false [0]
    h.p67 (by decide +kernel)

theorem end2131 (h : Pending) : Excludes 13 6 29 0x5cbc9a785624130201 :=
  shadow 0x5cbc9a785624130201 true false 0x9a785624130201 0 0 true [12]
    h.p51 (by decide +kernel)

theorem end2132 (h : Pending) : Excludes 13 6 29 0xcab89671545132301 :=
  shadow 0xcab89671545132301 false true 0x201 0x9a78562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2134 (h : Pending) : Excludes 13 6 29 0x4bbc9a785614132301 :=
  shadow 0x4bbc9a785614132301 true false 0x231201 0x9a785614 0xbc4b3c2b120b true [3]
    h.p2 (by decide +kernel)

theorem end2135 : Excludes 13 6 29 0x4ab89671445132301 :=
  early ThreeLayers.validThirteen 0x4ab89671445132301 0xab89671445132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end2136 : Excludes 13 6 29 0x4ab89671514132301 :=
  early ThreeLayers.validThirteen 0x4ab89671514132301 0xab89671514132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end2137 (h : Pending) : Excludes 13 6 29 0x2aab896745130201 :=
  shadow 0x2aab896745130201 false true 0x32301 0x896745 0xbcac2c03 false [2]
    h.p1 (by decide +kernel)

theorem end2138 (h : Pending) : Excludes 13 6 29 0x129a785624130201 :=
  shadow 0x129a785624130201 false false 0x201 0x89674523 0xbcac9c8c7c6c5c4c3c1c false [1]
    h.p0 (by decide +kernel)

theorem end2139 (h : Pending) : Excludes 13 6 29 0x3cab8925576745022301 :=
  shadow 0x3cab8925576745022301 false false 0xab89670335452301 0 0xbcac9a8c7a6c5a4c3a2c0c false [0]
    h.p65 (by decide +kernel)

theorem end2140 : Excludes 13 6 29 0x26ab8967161545132301 :=
  early ThreeLayers.validThirteen 0x26ab8967161545132301 0xab8967161545132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end2141 (h : Pending) : Excludes 13 6 29 0x46ab8967161545132301 :=
  shadow 0x46ab8967161545132301 false false 0x611545132301 0x9a78 0xbcac9c8c7c6c4c16 false [4]
    h.p27 (by decide +kernel)

theorem end2142 (h : Pending) : Excludes 13 6 29 0x6cab8916671545132301 :=
  shadow 0x6cab8916671545132301 false false 0x611545132301 0x9a78 0xab9b8b7b1c false [1]
    h.p27 (by decide +kernel)

theorem end2143 (h : Pending) : Excludes 13 6 29 0x6bbc9a785614132301 :=
  shadow 0x6bbc9a785614132301 true false 0x3656341201 0x9a78 0xbc6c4b3c2b0b true [3]
    h.p10 (by decide +kernel)

theorem end2144 : Excludes 13 6 29 0x56bc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x56bc9a68785614132301 0xbc9a68785614132301 0 (0x56,23,23,true,[8]) (by decide +kernel)

theorem end2145 : Excludes 13 6 29 0x56bc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x56bc9a3868785614132301 0xbc9a3868785614132301 0 (0x56,23,23,false,[]) (by decide +kernel)

theorem end2146 (h : Pending) : Excludes 13 6 29 0x4ab893715576745132301 :=
  shadow 0x4ab893715576745132301 false true 0x201 0x9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2147 (h : Pending) : Excludes 13 6 29 0x57488a9a784656340201 :=
  shadow 0x57488a9a784656340201 false false 0x201 0x477989674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2148 (h : Pending) : Excludes 13 6 29 0x12bc288a9a78144656340201 :=
  shadow 0x12bc288a9a78144656340201 true false 0x177989671335452301 0xab 0xbcac9c8969584c3627 true [4]
    h.p81 (by decide +kernel)

theorem end2149 (h : Pending) : Excludes 13 6 29 0x256aacbc9a68785614132301 :=
  shadow 0x256aacbc9a68785614132301 false true 0x32301 0x599bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2150 (h : Pending) : Excludes 13 6 29 0xb6aacbc9a3868785614132301 :=
  shadow 0xb6aacbc9a3868785614132301 false false 0x37576745132301 0x5aab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end2151 (h : Pending) : Excludes 13 6 29 0x9abc699a68785614132301 :=
  shadow 0x9abc699a68785614132301 true false 0x23131201 0x9a58576745 0xac9b8c786b5b4837261504 true [8]
    h.p6 (by decide +kernel)

theorem end2152 (h : Pending) : Excludes 13 6 29 0x258c6aacbc9a68785614132301 :=
  shadow 0x258c6aacbc9a68785614132301 false false 0x37576745132301 0x159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end2153 (h : Pending) : Excludes 13 6 29 0x256aacbc9a3868785614132301 :=
  shadow 0x256aacbc9a3868785614132301 false true 0x32301 0x599bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2154 (h : Pending) : Excludes 13 6 29 0x188b8a9a78462445022301 :=
  shadow 0x188b8a9a78462445022301 false true 0x611545132301 0x8a9a78 0xbc8c5c4c35251c03 false [1]
    h.p27 (by decide +kernel)

theorem end2155 (h : Pending) : Excludes 13 6 29 0x188b6a8a9a78462445022301 :=
  shadow 0x188b6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc8c5c4c35251c03 false [1]
    h.p27 (by decide +kernel)

theorem end2157 (h : Pending) : Excludes 13 6 29 0x28c3a6aacbc9a68785614132301 :=
  shadow 0x28c3a6aacbc9a68785614132301 true false 0x488a9a784656340201 0x6a2b 0xac9b8b786b584b3812 true []
    h.p84 (by decide +kernel)

theorem end2158 (h : Pending) : Excludes 13 6 29 0x26a3cacbc9a3868785614132301 :=
  shadow 0x26a3cacbc9a3868785614132301 true false 0x488a9a784656340201 0x6a2b 0xac9b8c7b6b564b3612 true []
    h.p84 (by decide +kernel)

theorem end2159 : Excludes 13 6 29 0x67344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,true,[4]) (by decide +kernel)

theorem end2162 (h : Pending) : Excludes 13 6 29 0x1bc9a785614132301 :=
  shadow 0x1bc9a785614132301 false true 0x201 0xab89674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2163 (h : Pending) : Excludes 13 6 29 0x45688c166aacbc9a68785614132301 :=
  shadow 0x45688c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x577b1559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end2164 (h : Pending) : Excludes 13 6 29 0x9bbc8a9a78462445022301 :=
  shadow 0x9bbc8a9a78462445022301 false true 0x611545132301 0xab8978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end2165 (h : Pending) : Excludes 13 6 29 0x9bbc6a8a9a78462445022301 :=
  shadow 0x9bbc6a8a9a78462445022301 false true 0x611545132301 0xab698978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end2166 (h : Pending) : Excludes 13 6 29 0x6b8aab8926466745022301 :=
  shadow 0x6b8aab8926466745022301 false true 0x3376735452301 0x8189 0xbc574536271a0c false [0]
    h.p47 (by decide +kernel)

theorem end2167 : Excludes 13 6 29 0x27366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x27,16,4,false,[]) (by decide +kernel)

theorem end2168 (h : Pending) : Excludes 13 6 29 0x6aab8947672445022301 :=
  shadow 0x6aab8947672445022301 false true 0x3376735452301 0x89 0xbcac7c6c5634271205 false [6]
    h.p47 (by decide +kernel)

theorem end2169 (h : Pending) : Excludes 13 6 29 0x1cbc277a7989672445022301 :=
  shadow 0x1cbc277a7989672445022301 true false 0x277a7989672445022301 0 0 true [12]
    h.p122 (by decide +kernel)

theorem end2170 (h : Pending) : Excludes 13 6 29 0x1cbc077a7989672445022301 :=
  shadow 0x1cbc077a7989672445022301 true false 0x77a7989672445022301 0 0 true [12]
    h.p121 (by decide +kernel)

theorem end2172 (h : Pending) : Excludes 13 6 29 0x496a166aacbc9a3868785614132301 :=
  shadow 0x496a166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x59155937 0xbcac9c78685848 true [9]
    h.p109 (by decide +kernel)

theorem end2173 (h : Pending) : Excludes 13 6 29 0x466a166aacbc9a3868785614132301 :=
  shadow 0x466a166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x59155937 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end2174 : Excludes 13 6 29 0x7b3aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b3aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x7b,4,4,false,[]) (by decide +kernel)

theorem end2176 : Excludes 13 6 29 0x7b4a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x7b,21,21,false,[]) (by decide +kernel)

theorem end2177 (h : Pending) : Excludes 13 6 29 0x15bc9a58576745022301 :=
  shadow 0x15bc9a58576745022301 true false 0x9a785624130201 0x15 0xbcab9c8b7c564b362501 true [7]
    h.p51 (by decide +kernel)

theorem end2178 (h : Pending) : Excludes 13 6 29 0x15bc9a0558576745022301 :=
  shadow 0x15bc9a0558576745022301 false false 0x4541132301 0xab8967 0xbcac9c8c4c3726140c false []
    h.p11 (by decide +kernel)

theorem end2179 (h : Pending) : Excludes 13 6 29 0x488c6b6a8a9a78462445022301 :=
  shadow 0x488c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x4b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end2180 (h : Pending) : Excludes 13 6 29 0x58288c6b6a8a9a78462445022301 :=
  shadow 0x58288c6b6a8a9a78462445022301 false false 0x4541132301 0xaba38a688967 0xac9c7a6a5848392c1706 false []
    h.p11 (by decide +kernel)

theorem end2181 (h : Pending) : Excludes 13 6 29 0x4734464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x4734464a6a6c36166aacbc9a3868785614132301 false true 0x201 0x677279292b6242299bab896047465634 0xbcac9c8c6c5c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end2182 : Excludes 13 6 29 0x4c288b6a8a9a78462445022301 :=
  shadow 0x4c288b6a8a9a78462445022301 false true 0x5414132301 0x377a19798967 0xab9b8b7b6b5c3c231b0c false [0]
    f12 (by decide +kernel)

theorem end2183 : Excludes 13 6 29 0x26344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2184 (h : Pending) : Excludes 13 6 29 0x6c7aab7989671445132301 :=
  shadow 0x6c7aab7989671445132301 false false 0x201 0x199a1878465634 0xbcac9c8c7c5b36251c03 false [1]
    h.p0 (by decide +kernel)

theorem end2185 : Excludes 13 6 29 0x7b6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0x7b,16,4,false,[]) (by decide +kernel)

theorem end2186 (h : Pending) : Excludes 13 6 29 0x458c6a166aacbc9a68785614132301 :=
  shadow 0x458c6a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b591559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end2187 (h : Pending) : Excludes 13 6 29 0x456a166aacbc9a68785614132301 :=
  shadow 0x456a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x591559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end2188 : Excludes 13 6 29 0x9b8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b8a688c6a166aacbc9a68785614132301 0x8a688c6a166aacbc9a68785614132301 0 (0x9b,4,4,false,[]) (by decide +kernel)

theorem end2189 : Excludes 13 6 29 0x9b3a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b3a8a688c6a166aacbc9a68785614132301 0x3a8a688c6a166aacbc9a68785614132301 0 (0x9b,4,4,false,[]) (by decide +kernel)

theorem end2190 : Excludes 13 6 29 0x7b688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x7b688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0x7b,4,4,false,[]) (by decide +kernel)

theorem end2191 : Excludes 13 6 29 0x9b4a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b4a8a688c6a166aacbc9a68785614132301 0x4a8a688c6a166aacbc9a68785614132301 0 (0x9b,4,4,false,[]) (by decide +kernel)

theorem end2192 : Excludes 13 6 29 0x9b6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b6a3a36166a3cacbc9a3868785614132301 0x6a3a36166a3cacbc9a3868785614132301 0 (0x9b,16,4,false,[]) (by decide +kernel)

theorem end2193 : Excludes 13 6 29 0x7b388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x7b388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (0x7b,16,4,false,[]) (by decide +kernel)

theorem end2194 : Excludes 13 6 29 0x4b4a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b4a8a688c6a166aacbc9a68785614132301 0x4a8a688c6a166aacbc9a68785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end2195 (h : Pending) : Excludes 13 6 29 0x4bbc8a9a78462445022301 :=
  shadow 0x4bbc8a9a78462445022301 false true 0x611545132301 0x8a9a78 0xbc5c4c35251303 false [4]
    h.p27 (by decide +kernel)

theorem end2196 (h : Pending) : Excludes 13 6 29 0x4bbc6a8a9a78462445022301 :=
  shadow 0x4bbc6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc5c4c35251303 false [4]
    h.p27 (by decide +kernel)

theorem end2197 (h : Pending) : Excludes 13 6 29 0x688c6b6a8a9a78462445022301 :=
  shadow 0x688c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0xb94b 0xac9c8c7c6c false [6]
    h.p88 (by decide +kernel)

theorem end2198 (h : Pending) : Excludes 13 6 29 0x58288b8a9a78462445022301 :=
  shadow 0x58288b8a9a78462445022301 false false 0x4541132301 0x8a688967 0xbcac9c7a6a5848392c1706 false []
    h.p11 (by decide +kernel)

theorem end2199 (h : Pending) : Excludes 13 6 29 0x58288b6a8a9a78462445022301 :=
  shadow 0x58288b6a8a9a78462445022301 false false 0x4541132301 0xa38a688967 0xbcac9c7a6a5848392c1706 false []
    h.p11 (by decide +kernel)

theorem end2200 (h : Pending) : Excludes 13 6 29 0x79bc8a9a784656340201 :=
  shadow 0x79bc8a9a784656340201 false false 0x201 0xab9878465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end2201 (h : Pending) : Excludes 13 6 29 0x13ab7989672445022301 :=
  shadow 0x13ab7989672445022301 true false 0x13340201 0x9a687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2202 : Excludes 13 6 29 0x7b38688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x7b38688c6a166aacbc9a68785614132301 0x38688c6a166aacbc9a68785614132301 0 (0x7b,4,4,false,[]) (by decide +kernel)

theorem end2203 : Excludes 13 6 29 0x6b36344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b36344a3a6a166a3cacbc9a3868785614132301 0x36344a3a6a166a3cacbc9a3868785614132301 0 (0x6b,20,20,true,[4]) (by decide +kernel)

theorem end2205 (h : Pending) : Excludes 13 6 29 0x478b6a8a9a78462445022301 :=
  shadow 0x478b6a8a9a78462445022301 false false 0x7a7989672445022301 0x49 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end2206 (h : Pending) : Excludes 13 6 29 0x488b6a8a9a78462445022301 :=
  shadow 0x488b6a8a9a78462445022301 false false 0x7a7989672445022301 0x49 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end2207 : Excludes 13 6 29 0x4aab8947672445022301 :=
  shadow 0x4aab8947672445022301 false true 0x37670335452301 0x89 0xbcac7c6a574735251a0c false [0]
    f44 (by decide +kernel)

theorem end2209 (h : Pending) : Excludes 13 6 29 0x466a166aacbc9a68785614132301 :=
  shadow 0x466a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x591559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end2210 (h : Pending) : Excludes 13 6 29 0x468c6a166aacbc9a68785614132301 :=
  shadow 0x468c6a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b591559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end2211 : Excludes 13 6 29 0x28464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x28464a8a688c6a166aacbc9a68785614132301 0x464a8a688c6a166aacbc9a68785614132301 0 (0x28,2,2,false,[2]) (by decide +kernel)

theorem end2212 : Excludes 13 6 29 0x26344a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26344a6a6c3a36166aacbc9a3868785614132301 0x344a6a6c3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2213 : Excludes 13 6 29 0x6b4a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b4a8a688c6a166aacbc9a68785614132301 0x4a8a688c6a166aacbc9a68785614132301 0 (0x6b,4,4,false,[]) (by decide +kernel)

theorem end2216 : Excludes 13 6 29 0x9b4a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b4a8a8c6a166aacbc9a68785614132301 0x4a8a8c6a166aacbc9a68785614132301 0 (0x9b,0,1,false,[0]) (by decide +kernel)

theorem end2217 : Excludes 13 6 29 0x6b4a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b4a8a8c6a166aacbc9a68785614132301 0x4a8a8c6a166aacbc9a68785614132301 0 (0x6b,0,1,false,[0]) (by decide +kernel)

theorem end2218 : Excludes 13 6 29 0x37464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37464a6a3a36166aacbc9a3868785614132301 0x464a6a3a36166aacbc9a3868785614132301 0 (0x37,20,20,true,[6]) (by decide +kernel)

theorem end2219 : Excludes 13 6 29 0x37464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x37,20,20,true,[6]) (by decide +kernel)

theorem end2220 : Excludes 13 6 29 0x47464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47464a6a3a36166aacbc9a3868785614132301 0x464a6a3a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[6]) (by decide +kernel)

theorem end2221 : Excludes 13 6 29 0x24464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end2222 : Excludes 13 6 29 0x47464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[6]) (by decide +kernel)

theorem end2223 : Excludes 13 6 29 0x67344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x67,20,20,true,[4]) (by decide +kernel)

theorem end2224 : Excludes 13 6 29 0x46a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46a166aacbc9a3868785614132301 0x6a166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2225 : Excludes 13 6 29 0x57464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x57464a6a3a36166aacbc9a3868785614132301 0x464a6a3a36166aacbc9a3868785614132301 0 (0x57,20,20,true,[6]) (by decide +kernel)

theorem end2227 : Excludes 13 6 29 0x23344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end2229 : Excludes 13 6 29 0x4688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end2230 : Excludes 13 6 29 0x4b3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b3a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (0x4b,16,4,false,[]) (by decide +kernel)

theorem end2231 : Excludes 13 6 29 0x4b388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (0x4b,16,4,false,[]) (by decide +kernel)

theorem end2232 : Excludes 13 6 29 0x47366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x47,16,4,false,[]) (by decide +kernel)

theorem end2233 : Excludes 13 6 29 0x4b366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x4b,16,4,false,[]) (by decide +kernel)

theorem end2234 (h : Pending) : Excludes 13 6 29 0x34363a166aacbc9a68785614132301 :=
  shadow 0x34363a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x35391559 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end2236 (h : Pending) : Excludes 13 6 29 0x348c363a166aacbc9a68785614132301 :=
  shadow 0x348c363a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b35391559 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end2237 : Excludes 13 6 29 0x4688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4688c166aacbc9a68785614132301 0x688c166aacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end2238 : Excludes 13 6 29 0x6b6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b6a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x6b,21,21,true,[10]) (by decide +kernel)

theorem end2239 (h : Pending) : Excludes 13 6 29 0x6b6a6c36166aacbc9a3868785614132301 :=
  shadow 0x6b6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x5a5b35155aab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end2240 (h : Pending) : Excludes 13 6 29 0x566a6c36166aacbc9a3868785614132301 :=
  shadow 0x566a6c36166aacbc9a3868785614132301 false true 0x201 0x292b6242299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end2241 : Excludes 13 6 29 0x48c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x48c6a166aacbc9a68785614132301 0x8c6a166aacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end2242 : Excludes 13 6 29 0x2436344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2436344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end2243 : Excludes 13 6 29 0x26344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2244 (h : Pending) : Excludes 13 6 29 0x13088b8a9a78462445022301 :=
  shadow 0x13088b8a9a78462445022301 true false 0x2445131201 0x177a798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end2245 : Excludes 13 6 29 0x37344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x37,20,20,true,[4]) (by decide +kernel)

theorem end2248 : Excludes 13 6 29 0x4736344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4736344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end2249 : Excludes 13 6 29 0x27344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2250 : Excludes 13 6 29 0x7b344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,true,[4]) (by decide +kernel)

theorem end2251 : Excludes 13 6 29 0x7b464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b464a6a3a36166aacbc9a3868785614132301 0x464a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[6]) (by decide +kernel)

theorem end2252 : Excludes 13 6 29 0x9b464a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b464a6a36166a3cacbc9a3868785614132301 0x464a6a36166a3cacbc9a3868785614132301 0 (0x9b,20,20,true,[6]) (by decide +kernel)

theorem end2253 : Excludes 13 6 29 0x6b34464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b34464a6a36166aacbc9a3868785614132301 0x34464a6a36166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end2254 : Excludes 13 6 29 0x27464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2255 : Excludes 13 6 29 0x4b36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b36344a3a6a166aacbc9a3868785614132301 0x36344a3a6a166aacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end2256 (h : Pending) : Excludes 13 6 29 0x9b464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x9b464a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x858b5b5a35155bba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end2258 : Excludes 13 6 29 0x4b464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[6]) (by decide +kernel)

theorem end2259 (h : Pending) : Excludes 13 6 29 0x79bc4a8a9a78144656340201 :=
  shadow 0x79bc4a8a9a78144656340201 false false 0x201 0xab48987814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end2263 (h : Pending) : Excludes 13 6 29 0x57bc9a78144656340201 :=
  shadow 0x57bc9a78144656340201 false false 0x201 0xab8967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2264 (h : Pending) : Excludes 13 6 29 0x4cab8915576745022301 :=
  shadow 0x4cab8915576745022301 false false 0x201 0xab8971165634 0x67574c3423170c false [0]
    h.p0 (by decide +kernel)

theorem end2265 (h : Pending) : Excludes 13 6 29 0x79bc8a9a78144656340201 :=
  shadow 0x79bc8a9a78144656340201 false false 0x201 0xab987814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end2266 : Excludes 13 6 29 0x4bbc9a1778155614132301 :=
  shadow 0x4bbc9a1778155614132301 false false 0x455614132301 0x9a78 0xbc6b5c1c false []
    f26 (by decide +kernel)

theorem end2267 (h : Pending) : Excludes 13 6 29 0x26ab8915576745022301 :=
  shadow 0x26ab8915576745022301 false true 0x201 0x9a7842355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end2268 : Excludes 13 6 29 0x47344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end2271 : Excludes 13 6 29 0x4b344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end2272 : Excludes 13 6 29 0x3b464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x3b,20,20,true,[6]) (by decide +kernel)

theorem end2273 : Excludes 13 6 29 0x7b464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[6]) (by decide +kernel)

theorem end2274 : Excludes 13 6 29 0x6b464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b464a8a688c6a166aacbc9a68785614132301 0x464a8a688c6a166aacbc9a68785614132301 0 (0x6b,4,4,false,[]) (by decide +kernel)

theorem end2275 : Excludes 13 6 29 0x3b464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b464a6a3a36166aacbc9a3868785614132301 0x464a6a3a36166aacbc9a3868785614132301 0 (0x3b,20,20,false,[3]) (by decide +kernel)

theorem end2276 : Excludes 13 6 29 0x26464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x26464a8a688c6a166aacbc9a68785614132301 0x464a8a688c6a166aacbc9a68785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2277 : Excludes 13 6 29 0x6b344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x6b,20,20,true,[4]) (by decide +kernel)

theorem end2278 : Excludes 13 6 29 0x4b464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b464a6a3a36166aacbc9a3868785614132301 0x464a6a3a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[6]) (by decide +kernel)

theorem end2279 : Excludes 13 6 29 0x24344a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24344a6a3a36166aacbc9a3868785614132301 0x344a6a3a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end2280 : Excludes 13 6 29 0x8b464a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b464a8a688c6a166aacbc9a68785614132301 0x464a8a688c6a166aacbc9a68785614132301 0 (0x8b,4,4,false,[]) (by decide +kernel)

theorem end2281 : Excludes 13 6 29 0x2b464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2282 : Excludes 13 6 29 0x4b464a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b464a6a36166a3cacbc9a3868785614132301 0x464a6a36166a3cacbc9a3868785614132301 0 (0x4b,20,20,true,[6]) (by decide +kernel)

theorem end2283 : Excludes 13 6 29 0x2b484a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b484a8a8c6a166aacbc9a68785614132301 0x484a8a8c6a166aacbc9a68785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2284 : Excludes 13 6 29 0x26484a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x26484a8a8c6a166aacbc9a68785614132301 0x484a8a8c6a166aacbc9a68785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2285 : Excludes 13 6 29 0x14288b8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x14288b8a9a78462445022301 0x288b8a9a78462445022301 0 (0x14,2,4,false,[0]) (by decide +kernel)

theorem end2286 (h : Pending) : Excludes 13 6 29 0x256a6c36166aacbc9a3868785614132301 :=
  shadow 0x256a6c36166aacbc9a3868785614132301 false true 0x32301 0x595b0535599bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2287 (h : Pending) : Excludes 13 6 29 0xb6a6c36166aacbc9a3868785614132301 :=
  shadow 0xb6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x5a5b35155aab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end2290 : Excludes 13 6 29 0x9b464a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b464a8a8c6a166aacbc9a68785614132301 0x464a8a8c6a166aacbc9a68785614132301 0 (0x9b,20,20,true,[6]) (by decide +kernel)

theorem end2291 : Excludes 13 6 29 0x276a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x276a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x27,21,21,true,[10]) (by decide +kernel)

theorem end2292 : Excludes 13 6 29 0x27ac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27ac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2293 : Excludes 13 6 29 0x274a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2294 : Excludes 13 6 29 0x27344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2295 : Excludes 13 6 29 0x46a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x46a166aacbc9a68785614132301 0x6a166aacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end2296 : Excludes 13 6 29 0x473aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x473aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x47,4,4,false,[]) (by decide +kernel)

theorem end2297 : Excludes 13 6 29 0x476a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x476a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[7,10]) (by decide +kernel)

theorem end2298 : Excludes 13 6 29 0x47ac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47ac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[7]) (by decide +kernel)

theorem end2299 : Excludes 13 6 29 0x474a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x474a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[7]) (by decide +kernel)

theorem end2300 : Excludes 13 6 29 0x67344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x67,20,20,true,[4]) (by decide +kernel)

theorem end2301 : Excludes 13 6 29 0x2b688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0x2b,4,4,false,[]) (by decide +kernel)

theorem end2302 : Excludes 13 6 29 0x14088b8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x14088b8a9a78462445022301 0x88b8a9a78462445022301 0 (0x14,2,4,false,[2]) (by decide +kernel)

theorem end2303 : Excludes 13 6 29 0x2b3aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b3aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2304 : Excludes 13 6 29 0x4b3aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b3aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end2305 : Excludes 13 6 29 0x274c36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274c36344a3a6a166aacbc9a3868785614132301 0x4c36344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2306 (h : Pending) : Excludes 13 6 29 0x57464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x57464a6a6c36166aacbc9a3868785614132301 false true 0x201 0x7279292b6242299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end2307 (h : Pending) : Excludes 13 6 29 0x5b464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x5b464a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x858a5a5b35155aab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end2308 : Excludes 13 6 29 0x7b4c36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4c36344a3a6a166aacbc9a3868785614132301 0x4c36344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end2310 : Excludes 13 6 29 0x9b344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b344a3a6a166a3cacbc9a3868785614132301 0x344a3a6a166a3cacbc9a3868785614132301 0 (0x9b,20,20,true,[4]) (by decide +kernel)

theorem end2311 : Excludes 13 6 29 0x576c464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x576c464a6a3a36166aacbc9a3868785614132301 0x6c464a6a3a36166aacbc9a3868785614132301 0 (0x57,20,20,false,[]) (by decide +kernel)

theorem end2312 : Excludes 13 6 29 0x2b344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2313 (h : Pending) : Excludes 13 6 29 0x35464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x35464a6a6c36166aacbc9a3868785614132301 false true 0x201 0x7279292b6242299bab896047465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end2314 : Excludes 13 6 29 0x6b344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x6b,20,20,true,[4]) (by decide +kernel)

theorem end2315 : Excludes 13 6 29 0x26344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2316 (h : Pending) : Excludes 13 6 29 0xcab89671445132301 :=
  shadow 0xcab89671445132301 false true 0x201 0x9a78562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2317 : Excludes 13 6 29 0x2cab89671514132301 :=
  early ThreeLayers.validThirteen 0x2cab89671514132301 0xab89671514132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end2318 (h : Pending) : Excludes 13 6 29 0x5cab89474656340201 :=
  shadow 0x5cab89474656340201 false false 0x201 0x8967454134 0xbc9c8a7c6a5c2b1a0c false [0]
    h.p0 (by decide +kernel)

theorem end2319 : Excludes 13 6 29 0x2b464a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b464a6a6c36166aacbc9a3868785614132301 0x464a6a6c36166aacbc9a3868785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end2320 : Excludes 13 6 29 0x2b344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b344a3a6a166a3cacbc9a3868785614132301 0x344a3a6a166a3cacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2321 : Excludes 13 6 29 0x4b363a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b363a8a688c6a166aacbc9a68785614132301 0x363a8a688c6a166aacbc9a68785614132301 0 (0x4b,16,16,false,[]) (by decide +kernel)

theorem end2322 : Excludes 13 6 29 0x4b6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b6a3a36166a3cacbc9a3868785614132301 0x6a3a36166a3cacbc9a3868785614132301 0 (0x4b,20,20,true,[10,11]) (by decide +kernel)

theorem end2323 : Excludes 13 6 29 0x9b4a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b4a6a3a36166a3cacbc9a3868785614132301 0x4a6a3a36166a3cacbc9a3868785614132301 0 (0x9b,0,1,false,[0]) (by decide +kernel)

theorem end2324 : Excludes 13 6 29 0x7b6c464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6c464a6a3a36166aacbc9a3868785614132301 0x6c464a6a3a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end2326 : Excludes 13 6 29 0x6b344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b344a3a6a166a3cacbc9a3868785614132301 0x344a3a6a166a3cacbc9a3868785614132301 0 (0x6b,20,20,true,[4]) (by decide +kernel)

theorem end2327 : Excludes 13 6 29 0x7b344a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b344a6a6c3a36166aacbc9a3868785614132301 0x344a6a6c3a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[4]) (by decide +kernel)

theorem end2328 : Excludes 13 6 29 0x2b363a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b363a8a688c6a166aacbc9a68785614132301 0x363a8a688c6a166aacbc9a68785614132301 0 (0x2b,16,16,false,[]) (by decide +kernel)

theorem end2329 : Excludes 13 6 29 0x2b8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b8a688c6a166aacbc9a68785614132301 0x8a688c6a166aacbc9a68785614132301 0 (0x2b,4,4,false,[]) (by decide +kernel)

theorem end2330 : Excludes 13 6 29 0x2b3a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b3a8a688c6a166aacbc9a68785614132301 0x3a8a688c6a166aacbc9a68785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2331 : Excludes 13 6 29 0x26344a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26344a6a36166a3cacbc9a3868785614132301 0x344a6a36166a3cacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2332 : Excludes 13 6 29 0x3b464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x3b,20,20,true,[6]) (by decide +kernel)

theorem end2333 : Excludes 13 6 29 0x6b344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x6b,20,20,true,[4]) (by decide +kernel)

theorem end2334 : Excludes 13 6 29 0x244a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x244a8a688c6a166aacbc9a68785614132301 0x4a8a688c6a166aacbc9a68785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end2335 : Excludes 13 6 29 0x48a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x48a688c6a166aacbc9a68785614132301 0x8a688c6a166aacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end2336 : Excludes 13 6 29 0x243a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x243a8a688c6a166aacbc9a68785614132301 0x3a8a688c6a166aacbc9a68785614132301 0 (0x24,16,16,false,[]) (by decide +kernel)

theorem end2337 : Excludes 13 6 29 0x4363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4363a166aacbc9a68785614132301 0x363a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2338 : Excludes 13 6 29 0x4388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2339 : Excludes 13 6 29 0x48c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x48c363a166aacbc9a68785614132301 0x8c363a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2340 : Excludes 13 6 29 0x243aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x243aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x24,16,16,false,[]) (by decide +kernel)

theorem end2341 : Excludes 13 6 29 0x244a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x244a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end2342 : Excludes 13 6 29 0x46a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2343 : Excludes 13 6 29 0x24ac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24ac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x24,16,16,false,[]) (by decide +kernel)

theorem end2344 : Excludes 13 6 29 0x8b464a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b464a8a8c6a166aacbc9a68785614132301 0x464a8a8c6a166aacbc9a68785614132301 0 (0x8b,20,20,true,[6]) (by decide +kernel)

theorem end2345 : Excludes 13 6 29 0x7b464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,true,[6]) (by decide +kernel)

theorem end2346 : Excludes 13 6 29 0x7b344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,true,[4]) (by decide +kernel)

theorem end2347 : Excludes 13 6 29 0x2b4a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2348 : Excludes 13 6 29 0x2b464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2349 : Excludes 13 6 29 0x2b344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2350 : Excludes 13 6 29 0x2b4a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b4a8a688c6a166aacbc9a68785614132301 0x4a8a688c6a166aacbc9a68785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2351 : Excludes 13 6 29 0x9b344a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b344a6a36166a3cacbc9a3868785614132301 0x344a6a36166a3cacbc9a3868785614132301 0 (0x9b,20,20,true,[4]) (by decide +kernel)

theorem end2352 : Excludes 13 6 29 0x254a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x254a6a3a36166a3cacbc9a3868785614132301 0x4a6a3a36166a3cacbc9a3868785614132301 0 (0x25,2,2,false,[2]) (by decide +kernel)

theorem end2353 : Excludes 13 6 29 0x46a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46a3a36166a3cacbc9a3868785614132301 0x6a3a36166a3cacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2354 : Excludes 13 6 29 0x4366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2355 : Excludes 13 6 29 0x12bc9a0558576745022301 :=
  early ThreeLayers.validThirteen 0x12bc9a0558576745022301 0xbc9a0558576745022301 0 (0x12,2,2,false,[]) (by decide +kernel)

theorem end2356 (h : Pending) : Excludes 13 6 29 0x13bc9a0558576745022301 :=
  shadow 0x13bc9a0558576745022301 false true 0x201 0xab8947465634 0xbcac9c8c7c6c5c4c3c120c false []
    h.p0 (by decide +kernel)

theorem end2357 (h : Pending) : Excludes 13 6 29 0x3bbc9a0558576745022301 :=
  shadow 0x3bbc9a0558576745022301 false true 0x32301 0x9a58576745 0xbc2b1b0c false []
    h.p1 (by decide +kernel)

theorem end2358 (h : Pending) : Excludes 13 6 29 0x46ab89576745130201 :=
  shadow 0x46ab89576745130201 false false 0x201 0x9a78654513 0xbcac9c8c7c6c564c false [4]
    h.p0 (by decide +kernel)

theorem end2359 (h : Pending) : Excludes 13 6 29 0x13ab896745022301 :=
  shadow 0x13ab896745022301 false true 0x201 0x9a785634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2361 : Excludes 13 6 29 0x12ab896745022301 :=
  early ThreeLayers.validThirteen 0x12ab896745022301 0xab896745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end2363 : Excludes 13 6 29 0x12bc9a78161545132301 :=
  early ThreeLayers.validThirteen 0x12bc9a78161545132301 0xbc9a78161545132301 0 (0x12,0,1,false,[0,1]) (by decide +kernel)

theorem end2364 : Excludes 13 6 29 0x46bc9a78155614132301 :=
  shadow 0x46bc9a78155614132301 false false 0x5414132301 0xab8967 0xbcac9c8c7c6c5c451c false [1]
    f12 (by decide +kernel)

theorem end2365 (h : Pending) : Excludes 13 6 29 0x35bc9a784656341201 :=
  shadow 0x35bc9a784656341201 false true 0x201 0xab89675434 0xbcac9c8c7c6c5c453c1201 false [3]
    h.p0 (by decide +kernel)

theorem end2366 (h : Pending) : Excludes 13 6 29 0x4bbc9a7856340201 :=
  shadow 0x4bbc9a7856340201 false false 0x201 0x9a785634 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end2367 (h : Pending) : Excludes 13 6 29 0xbbc9a7856341201 :=
  shadow 0xbbc9a7856341201 false true 0x201 0x9a785634 0xbc2c120c false [0]
    h.p0 (by decide +kernel)

theorem end2369 (h : Pending) : Excludes 13 6 29 0x1aab896745130201 :=
  shadow 0x1aab896745130201 false true 0x32301 0x896745 0xbcac1c03 false [1]
    h.p1 (by decide +kernel)

theorem end2370 (h : Pending) : Excludes 13 6 29 0x359a78044656341201 :=
  shadow 0x359a78044656341201 true false 0x13340201 0x896725 0xbcac9c8c7c6c45352512 true [6]
    h.p3 (by decide +kernel)

theorem end2372 : Excludes 13 6 29 0x159a7814465634120201 :=
  early ThreeLayers.validThirteen 0x159a7814465634120201 0x9a7814465634120201 0 (0x15,0,1,false,[0,1]) (by decide +kernel)

theorem end2373 : Excludes 13 6 29 0x25ab89671514132301 :=
  early ThreeLayers.validThirteen 0x25ab89671514132301 0xab89671514132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end2374 : Excludes 13 6 29 0x1c9a7814465634120201 :=
  early ThreeLayers.validThirteen 0x1c9a7814465634120201 0x9a7814465634120201 0 (0x1c,0,1,false,[0,1]) (by decide +kernel)

theorem end2375 (h : Pending) : Excludes 13 6 29 0x199a785634120201 :=
  shadow 0x199a785634120201 false false 0x201 0x78563412 0xbcac9c1c false [1]
    h.p0 (by decide +kernel)

theorem end2376 : Excludes 13 6 29 0x12ab8925576745022301 :=
  early ThreeLayers.validThirteen 0x12ab8925576745022301 0xab8925576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end2377 : Excludes 13 6 29 0x37344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x37,20,20,true,[4]) (by decide +kernel)

theorem end2378 (h : Pending) : Excludes 13 6 29 0x356a6c36166aacbc9a3868785614132301 :=
  shadow 0x356a6c36166aacbc9a3868785614132301 false true 0x201 0x292b6242299bab896047465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end2379 (h : Pending) : Excludes 13 6 29 0x26a36166a3cacbc9a3868785614132301 :=
  shadow 0x26a36166a3cacbc9a3868785614132301 true false 0x488a9a784656340201 0x4864246a2b 0xac9b8c7b6b564b3612 true []
    h.p84 (by decide +kernel)

theorem end2380 (h : Pending) : Excludes 13 6 29 0x26a6c36166aacbc9a3868785614132301 :=
  shadow 0x26a6c36166aacbc9a3868785614132301 true false 0x488a9a784656340201 0x484a64242b 0xac9b8c7b6b564b3612 true []
    h.p84 (by decide +kernel)

theorem end2384 : Excludes 13 6 29 0x3abc277a7989672445022301 :=
  shadow 0x3abc277a7989672445022301 false false 0x5414132301 0xab61688967 0xbcac8c6c59483526170c false [0]
    f12 (by decide +kernel)

theorem end2385 : Excludes 13 6 29 0x3abc077a7989672445022301 :=
  shadow 0x3abc077a7989672445022301 false false 0x5414132301 0xab688967 0xbcac8c6c59483526170c false []
    f12 (by decide +kernel)

theorem end2391 (h : Pending) : Excludes 13 6 29 0x3b6a6c36166aacbc9a3868785614132301 :=
  shadow 0x3b6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x5a5b35155aab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end2392 (h : Pending) : Excludes 13 6 29 0x47464a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x47464a6a6c36166aacbc9a3868785614132301 false true 0x201 0x7279292b6242299bab896047465634 0xbcac9c8c6c5c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end2393 : Excludes 13 6 29 0x3b344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x3b,20,20,true,[4]) (by decide +kernel)

theorem end2394 (h : Pending) : Excludes 13 6 29 0x13ab5889576745022301 :=
  shadow 0x13ab5889576745022301 false true 0x201 0x9a4778465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2395 : Excludes 13 6 29 0x12ab5889576745022301 :=
  early ThreeLayers.validThirteen 0x12ab5889576745022301 0xab5889576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end2396 : Excludes 13 6 29 0x24464a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24464a6a6c36166aacbc9a3868785614132301 0x464a6a6c36166aacbc9a3868785614132301 0 (0x24,2,3,false,[2]) (by decide +kernel)

theorem end2397 : Excludes 13 6 29 0x3b344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b344a3a6a166a3cacbc9a3868785614132301 0x344a3a6a166a3cacbc9a3868785614132301 0 (0x3b,20,20,true,[4]) (by decide +kernel)

theorem end2398 : Excludes 13 6 29 0x264c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2402 : Excludes 13 6 29 0x4b6c464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b6c464a6a3a36166aacbc9a3868785614132301 0x6c464a6a3a36166aacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end2403 : Excludes 13 6 29 0x4b6c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b6c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end2404 : Excludes 13 6 29 0x3b6c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b6c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x3b,20,20,false,[]) (by decide +kernel)

theorem end2406 (h : Pending) : Excludes 13 6 29 0x27ab89466745022301 :=
  shadow 0x27ab89466745022301 false true 0x32301 0x89674145 0xbc9c8a7c6a231a0c false [0]
    h.p1 (by decide +kernel)

theorem end2407 (h : Pending) : Excludes 13 6 29 0x27ab8904466745022301 :=
  shadow 0x27ab8904466745022301 false true 0x32301 0x89674145 0xbc9c8a7c6a231a0c false []
    h.p1 (by decide +kernel)

theorem end2408 (h : Pending) : Excludes 13 6 29 0x259c9bab89466745022301 :=
  shadow 0x259c9bab89466745022301 false false 0xa77989672545022301 0 0xbcac9a8c7b6c4c false [4]
    h.p93 (by decide +kernel)

theorem end2409 (h : Pending) : Excludes 13 6 29 0x259c9bab8904466745022301 :=
  shadow 0x259c9bab8904466745022301 false false 0xa77989672545022301 0 0xbcac9a8c7b6c4c0c false []
    h.p93 (by decide +kernel)

theorem end2410 (h : Pending) : Excludes 13 6 29 0x36099c9bab89466745022301 :=
  shadow 0x36099c9bab89466745022301 false false 0xa77989672545022301 0 0xab9a8b7c6b5b4c34241b0c false []
    h.p93 (by decide +kernel)

theorem end2411 (h : Pending) : Excludes 13 6 29 0x57299bab8904466745022301 :=
  shadow 0x57299bab8904466745022301 false true 0x201 0x588a9a78355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end2412 : Excludes 13 6 29 0x4aab477989672445022301 :=
  shadow 0x4aab477989672445022301 false false 0x288925576745022301 0 0xbcac9a8c7a6c5a4c3a2c1a0c false [0]
    f97 (by decide +kernel)

theorem end2413 : Excludes 13 6 29 0x56299bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x56299bab8904466745022301 0x299bab8904466745022301 0 (0x56,6,6,false,[]) (by decide +kernel)

theorem end2416 (h : Pending) : Excludes 13 6 29 0x6aab477989672445022301 :=
  shadow 0x6aab477989672445022301 false false 0x477989672445022301 0 0xbcac6c false [6]
    h.p92 (by decide +kernel)

theorem end2417 (h : Pending) : Excludes 13 6 29 0x499a78462445022301 :=
  shadow 0x499a78462445022301 false true 0x611545132301 0x78 0xbcac9c5c4c35251303 false [4]
    h.p27 (by decide +kernel)

theorem end2418 (h : Pending) : Excludes 13 6 29 0x5c299bab8904466745022301 :=
  shadow 0x5c299bab8904466745022301 false true 0x201 0x388a9a78155634 0xab9b8b7b6b5b4b34231b0c false []
    h.p0 (by decide +kernel)

theorem end2419 (h : Pending) : Excludes 13 6 29 0x56288b6a8a9a78462445022301 :=
  shadow 0x56288b6a8a9a78462445022301 true false 0x568978462445022301 0x28 0xbcac9a7a true []
    h.p90 (by decide +kernel)

theorem end2420 : Excludes 13 6 29 0x5b288b8a9a78462445022301 :=
  shadow 0x5b288b8a9a78462445022301 false false 0x5414132301 0x8a688967 0xbcac9c8a7a6a48392c1706 false []
    f12 (by decide +kernel)

theorem end2421 : Excludes 13 6 29 0x5b288b6a8a9a78462445022301 :=
  shadow 0x5b288b6a8a9a78462445022301 false false 0x5414132301 0xa38a688967 0xbcac9c8a7a6a48392c1706 false []
    f12 (by decide +kernel)

theorem end2424 : Excludes 13 6 29 0x3b4c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b4c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x3b,20,20,false,[]) (by decide +kernel)

theorem end2425 (h : Pending) : Excludes 13 6 29 0x4cbc277a7989672445022301 :=
  shadow 0x4cbc277a7989672445022301 true false 0x277a7989672445022301 0 0 true [12]
    h.p122 (by decide +kernel)

theorem end2426 (h : Pending) : Excludes 13 6 29 0x7b288c6b6a8a9a78462445022301 :=
  shadow 0x7b288c6b6a8a9a78462445022301 true false 0x277a7989672445022301 0xb94b 0xbcab9b8b7b6b true [11]
    h.p122 (by decide +kernel)

theorem end2427 : Excludes 13 6 29 0x4abc277a7989672445022301 :=
  shadow 0x4abc277a7989672445022301 false false 0x2858576745022301 0x9a05 0xac9b8c7b6c5b4c3b2c1b0c false [0]
    f77 (by decide +kernel)

theorem end2428 (h : Pending) : Excludes 13 6 29 0x56288b8a9a78462445022301 :=
  shadow 0x56288b8a9a78462445022301 true false 0x568978462445022301 0x28 0xbcac9a7a true [10]
    h.p90 (by decide +kernel)

theorem end2429 (h : Pending) : Excludes 13 6 29 0x6c288b8a9a78462445022301 :=
  shadow 0x6c288b8a9a78462445022301 true false 0x277a7989672445022301 0 0xab9b8b7b6b true [12]
    h.p122 (by decide +kernel)

#print axioms end2429
end Frontier
