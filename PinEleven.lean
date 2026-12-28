import PinNine

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Order11
open Packed

private def pairs : List Nat := [1,2,3,4,5,6,7,8,9,0xa,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x23,0x24,0x25,0x26,0x27,0x28,0x29,0x2a,0x34,0x35,0x36,0x37,0x38,0x39,0x3a,0x45,0x46,0x47,0x48,0x49,0x4a,0x56,0x57,0x58,0x59,0x5a,0x67,0x68,0x69,0x6a,0x78,0x79,0x7a,0x89,0x8a,0x9a]
private theorem full : Complete 11 pairs := by decide +kernel

private theorem d518 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4464a36346a3916694868785614132301 :=
  node lb full 0x4464a36346a3916694868785614132301 2 [] [] [(0x46,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d517 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x464a36346a3916694868785614132301 :=
  node lb full 0x464a36346a3916694868785614132301 0 [(4,0,0x4464a36346a3916694868785614132301),(0x24,0x1202,0x4464a36346a3916694868785614132301),(0x45,0x34241202,0x4464a36346a3916694868785614132301),(0x47,0x34241202,0x4464a36346a3916694868785614132301)] [] []
    (by decide +kernel) ⟨d518 lb,d518 lb,d518 lb,d518 lb,trivial⟩

private theorem d516 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7834383a5a59188915576745132301 :=
  node lb full 0x7834383a5a59188915576745132301 0 [] [] [(0x47,4,21,true,[9]),(0x79,10,10,false,[5])]
    (by decide +kernel) trivial

private theorem d515 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a04499a6a16694868785614132301 :=
  node lb full 0x9a04499a6a16694868785614132301 2 [] [(0x39,0x231301,0x4a36346a3916694868785614132301)] [(0x49,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d514 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3904499a6a16694868785614132301 :=
  node lb full 0x3904499a6a16694868785614132301 2 [] [(0x3a,0x231301,0x4a36346a3916694868785614132301)] [(0x34,0,18,false,[])]
    (by decide +kernel) trivial

private theorem d513 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39493a9a6a16694868785614132301 :=
  node lb full 0x39493a9a6a16694868785614132301 0 [] [(4,0x231301,0x4a36346a3916694868785614132301),(0x24,0x23,0x4a36346a3916694868785614132301)] [(0x34,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d512 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4493a9a6a16694868785614132301 :=
  node lb full 0x4493a9a6a16694868785614132301 2 [] [(0x39,0x231301,0x4a36346a3916694868785614132301)] [(0x34,0,18,false,[]),(0x49,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d511 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a6a04464916694868785614132301 :=
  node lb full 0x3a6a04464916694868785614132301 2 [] [] [(0x34,0,18,false,[]),(0x39,21,10,false,[6])]
    (by decide +kernel) trivial

private theorem d510 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a3a346a3916694868785614132301 :=
  node lb full 0x4a3a346a3916694868785614132301 0 [] [(3,0x231301,0x4a36346a3916694868785614132301),(0x23,0x23,0x4a36346a3916694868785614132301),(0x35,0,0x4a36346a3916694868785614132301),(0x36,0,0x4a36346a3916694868785614132301),(0x37,0,0x4a36346a3916694868785614132301)] []
    (by decide +kernel) trivial

private theorem d509 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a36346a3916694868785614132301 :=
  node lb full 0x6a36346a3916694868785614132301 0 [] [(0x4a,0,0x4a36346a3916694868785614132301)] [(0x46,10,10,false,[])]
    (by decide +kernel) trivial

private theorem d508 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a36346a3916694868785614132301 :=
  node lb full 0x4a36346a3916694868785614132301 0 [(0x46,0,0x464a36346a3916694868785614132301)] [] []
    (by decide +kernel) ⟨d517 lb,trivial⟩

private theorem d507 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x79593a5a8a188915576745132301 :=
  node lb full 0x79593a5a8a188915576745132301 0 [] [(0x37,0x896701,0x482404482a8a9a78264656341201)] [(0x35,16,16,false,[]),(0x57,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d506 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x78383a5a59188915576745132301 :=
  node lb full 0x78383a5a59188915576745132301 0 [(0x34,0,0x7834383a5a59188915576745132301),(0x36,0,0x7834383a5a59188915576745132301)] [] [(0x37,20,20,false,[]),(0x79,10,10,false,[5])]
    (by decide +kernel) ⟨d516 lb,d516 lb,trivial⟩

private theorem d505 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x34383a5a59188915576745132301 :=
  node lb full 0x34383a5a59188915576745132301 0 [(0x78,0,0x7834383a5a59188915576745132301)] [] [(0x48,4,4,false,[]),(0x79,10,10,false,[5]),(0x89,10,10,false,[5])]
    (by decide +kernel) ⟨d516 lb,trivial⟩

private theorem d504 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x393a9a8a18893715576745132301 :=
  node lb full 0x393a9a8a18893715576745132301 0 [] [(0x59,0x896701,0x482404482a8a9a78264656341201)] [(0x35,8,9,false,[3])]
    (by decide +kernel) trivial

private theorem d503 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x355a8a3918893715576745132301 :=
  node lb full 0x355a8a3918893715576745132301 0 [] [] [(3,0,17,true,[9,10]),(0x23,16,2,true,[9]),(0x34,4,21,true,[9,10]),(0x36,20,6,true,[9]),(0x38,10,10,true,[9]),(0x59,10,10,false,[8]),(0x5a,8,9,false,[3]),(0x9a,10,10,false,[8])]
    (by decide +kernel) trivial

private theorem d502 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x899a494a6a166968785614132301 :=
  node lb full 0x899a494a6a166968785614132301 0 [] [(0x38,0x89796701,0x482404482a8a9a78264656341201)] [(0x48,21,21,false,[])]
    (by decide +kernel) trivial

private theorem d501 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a39494a6a166968785614132301 :=
  node lb full 0x8a39494a6a166968785614132301 0 [] [(0x38,0x89796701,0x482404482a8a9a78264656341201)] [(0x34,16,16,false,[]),(0x48,21,21,false,[])]
    (by decide +kernel) trivial

private theorem d500 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x89493a4a6a166968785614132301 :=
  node lb full 0x89493a4a6a166968785614132301 0 [] [(0x38,0x89796701,0x482404482a8a9a78264656341201)] [(0x34,16,16,false,[]),(0x48,21,21,false,[])]
    (by decide +kernel) trivial

private theorem d499 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x16033a3439694868785614132301 :=
  node lb full 0x16033a3439694868785614132301 2 [(0x6a,0x231301,0x6a36346a3916694868785614132301)] [] [(0x34,0,0,false,[]),(0x36,0,0,false,[3]),(0x3a,0,0,false,[]),(0x46,10,10,true,[6]),(0x4a,10,10,false,[])]
    (by decide +kernel) ⟨d509 lb,trivial⟩

private theorem d498 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a499a6a16694868785614132301 :=
  node lb full 0x9a499a6a16694868785614132301 0 [(4,0,0x9a04499a6a16694868785614132301),(0x24,0x1202,0x9a04499a6a16694868785614132301),(0x39,0,0x39493a9a6a16694868785614132301)] [] []
    (by decide +kernel) ⟨d515 lb,d515 lb,d513 lb,trivial⟩

private theorem d497 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39499a6a16694868785614132301 :=
  node lb full 0x39499a6a16694868785614132301 0 [(4,0,0x3904499a6a16694868785614132301),(0x24,0x1202,0x3904499a6a16694868785614132301),(0x3a,0,0x39493a9a6a16694868785614132301)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d514 lb,d514 lb,d513 lb,trivial⟩

private theorem d496 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4499a6a16694868785614132301 :=
  node lb full 0x4499a6a16694868785614132301 2 [(0x39,0,0x3904499a6a16694868785614132301),(0x3a,0,0x4493a9a6a16694868785614132301),(0x9a,0,0x9a04499a6a16694868785614132301)] [] [(0x49,0,0,false,[])]
    (by decide +kernel) ⟨d514 lb,d512 lb,d515 lb,trivial⟩

private theorem d495 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x493a9a6a16694868785614132301 :=
  node lb full 0x493a9a6a16694868785614132301 0 [(4,0,0x4493a9a6a16694868785614132301),(0x24,0x1202,0x4493a9a6a16694868785614132301),(0x39,0,0x39493a9a6a16694868785614132301)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d512 lb,d512 lb,d513 lb,trivial⟩

private theorem d494 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a6a464916694868785614132301 :=
  node lb full 0x3a6a464916694868785614132301 0 [(4,0,0x3a6a04464916694868785614132301),(0x24,0x1202,0x3a6a04464916694868785614132301)] [] [(0x34,16,16,false,[]),(0x39,21,10,false,[6])]
    (by decide +kernel) ⟨d511 lb,d511 lb,trivial⟩

private theorem d493 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a04464916694868785614132301 :=
  node lb full 0x6a04464916694868785614132301 2 [(0x3a,0,0x3a6a04464916694868785614132301)] [] [(0x39,21,10,false,[6]),(0x4a,0,0,false,[]),(0x9a,21,10,false,[6])]
    (by decide +kernel) ⟨d511 lb,trivial⟩

private theorem d492 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a04464916694868785614132301 :=
  node lb full 0x4a04464916694868785614132301 2 [] [] [(0x39,0,18,false,[4]),(0x6a,4,26,true,[10]),(0x9a,21,10,false,[4])]
    (by decide +kernel) trivial

private theorem d491 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3904464916694868785614132301 :=
  node lb full 0x3904464916694868785614132301 2 [] [] [(0x34,0,18,false,[]),(0x36,25,25,true,[6]),(0x3a,0,18,true,[10]),(0x46,0,0,false,[]),(0x4a,0,18,false,[4]),(0x6a,21,10,false,[6])]
    (by decide +kernel) trivial

private theorem d490 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a346a3916694868785614132301 :=
  node lb full 0x4a346a3916694868785614132301 0 [(0x34,0,0x4a3a346a3916694868785614132301),(0x36,0,0x4a36346a3916694868785614132301)] [] []
    (by decide +kernel) ⟨d510 lb,d508 lb,trivial⟩

private theorem d489 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a346a3916694868785614132301 :=
  node lb full 0x3a346a3916694868785614132301 0 [(3,0x231301,0x6a36346a3916694868785614132301),(0x23,0x23,0x6a36346a3916694868785614132301),(0x35,0,0x6a36346a3916694868785614132301),(0x36,0,0x6a36346a3916694868785614132301),(0x37,0,0x6a36346a3916694868785614132301),(0x4a,0,0x4a3a346a3916694868785614132301)] [] []
    (by decide +kernel) ⟨d509 lb,d509 lb,d509 lb,d509 lb,d509 lb,d510 lb,trivial⟩

private theorem d488 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x36346a3916694868785614132301 :=
  node lb full 0x36346a3916694868785614132301 0 [(0x4a,0,0x4a36346a3916694868785614132301),(0x6a,0,0x6a36346a3916694868785614132301)] [] [(0x46,10,10,false,[])]
    (by decide +kernel) ⟨d508 lb,d509 lb,trivial⟩

private theorem d487 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a494a6a16693868785614132301 :=
  node lb full 0x9a494a6a16693868785614132301 0 [] [(0x39,0x89796701,0x482404482a8a9a78264656341201)] [(0x34,4,21,false,[])]
    (by decide +kernel) trivial

private theorem d486 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x493a4a6a16693868785614132301 :=
  node lb full 0x493a4a6a16693868785614132301 0 [] [(0x39,0x89796701,0x482404482a8a9a78264656341201)] [(0x34,4,21,false,[])]
    (by decide +kernel) trivial

private theorem d485 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x482404482a8a9a78264656341201 :=
  node lb full 0x482404482a8a9a78264656341201 1 [] [] [(0x24,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d484 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x599a5a8a188915576745132301 :=
  node lb full 0x599a5a8a188915576745132301 0 [(0x37,0x786745,0x9a494a6a16693868785614132301),(0x39,0x8979,0x9a494a6a16693868785614132301),(0x79,0x78,0x899a494a6a166968785614132301)] [] []
    (by decide +kernel) ⟨d487 lb,d487 lb,d502 lb,trivial⟩

private theorem d483 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x593a5a8a188915576745132301 :=
  node lb full 0x593a5a8a188915576745132301 0 [(0x39,0x8979,0x9a494a6a16693868785614132301),(0x79,0,0x79593a5a8a188915576745132301)] [(0x37,0x9a78674534,0x3a6a3916694868785614132301)] [(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d487 lb,d507 lb,trivial⟩

private theorem d482 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x383a5a59188915576745132301 :=
  node lb full 0x383a5a59188915576745132301 0 [(0x34,0,0x34383a5a59188915576745132301),(0x36,0x46,0x34383a5a59188915576745132301),(0x78,0,0x78383a5a59188915576745132301)] [] [(0x79,10,10,false,[5]),(0x89,10,10,false,[5])]
    (by decide +kernel) ⟨d505 lb,d505 lb,d506 lb,trivial⟩

private theorem d481 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a9a8a18893715576745132301 :=
  node lb full 0x5a9a8a18893715576745132301 0 [(0x59,0x786745,0x9a494a6a16693868785614132301)] [(0x39,0x9a89,0x3a199a38583715576745132301)] [(0x35,8,8,true,[5])]
    (by decide +kernel) ⟨d487 lb,trivial⟩

private theorem d480 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a9a8a18893715576745132301 :=
  node lb full 0x3a9a8a18893715576745132301 0 [(0x39,0,0x393a9a8a18893715576745132301)] [(0x59,0x9a89,0x5a199a58383715576745132301)] [(0x35,8,8,true,[5])]
    (by decide +kernel) ⟨d504 lb,trivial⟩

private theorem d479 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a5a8a18893715576745132301 :=
  node lb full 0x9a5a8a18893715576745132301 0 [(0x59,0x786745,0x9a494a6a16693868785614132301)] [(0x39,0x9a89,0x3a199a38583715576745132301)] [(0x35,8,26,true,[5])]
    (by decide +kernel) ⟨d487 lb,trivial⟩

private theorem d478 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a5a8a18893715576745132301 :=
  node lb full 0x3a5a8a18893715576745132301 0 [] [(0x39,0x9a89,0x3a199a38583715576745132301),(0x59,0x9a78674534,0x3a6a3916694868785614132301)] [(0x35,8,26,true,[5])]
    (by decide +kernel) trivial

private theorem d477 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a355918893715576745132301 :=
  node lb full 0x9a355918893715576745132301 0 [] [] [(0x38,8,25,true,[5]),(0x58,24,24,true,[8])]
    (by decide +kernel) trivial

private theorem d476 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x59355918893715576745132301 :=
  node lb full 0x59355918893715576745132301 0 [] [] [(0x38,8,25,true,[5]),(0x3a,10,10,false,[3]),(0x58,24,24,true,[8]),(0x5a,10,10,false,[5]),(0x8a,10,10,false,[8])]
    (by decide +kernel) trivial

private theorem d475 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a8a3918893715576745132301 :=
  node lb full 0x5a8a3918893715576745132301 0 [(0x35,0,0x355a8a3918893715576745132301)] [(0x3a,0x9a89,0x3a199a38583715576745132301)] [(0x59,10,10,false,[8]),(0x9a,10,10,false,[8])]
    (by decide +kernel) ⟨d503 lb,trivial⟩

private theorem d474 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a383918893715576745132301 :=
  node lb full 0x8a383918893715576745132301 0 [] [(0x5a,0x9a89,0x3a199a38583715576745132301)] [(0x35,8,8,false,[]),(0x59,10,10,false,[8]),(0x9a,10,10,false,[8])]
    (by decide +kernel) trivial

private theorem d473 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x393a199a583715576745132301 :=
  node lb full 0x393a199a583715576745132301 0 [] [] [(0x35,8,8,true,[10]),(0x38,9,9,false,[]),(0x89,9,10,false,[3]),(0x8a,8,8,false,[5])]
    (by decide +kernel) trivial

private theorem d472 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a199a38583715576745132301 :=
  node lb full 0x3a199a38583715576745132301 0 [] [] [(0x39,9,10,false,[3])]
    (by decide +kernel) trivial

private theorem d471 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x898a199a383715576745132301 :=
  node lb full 0x898a199a383715576745132301 0 [] [] [(0x58,9,9,false,[]),(0x59,9,10,false,[8])]
    (by decide +kernel) trivial

private theorem d470 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a199a58383715576745132301 :=
  node lb full 0x5a199a58383715576745132301 0 [] [] [(0x59,9,10,false,[5])]
    (by decide +kernel) trivial

private theorem d469 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a494a6a166968785614132301 :=
  node lb full 0x9a494a6a166968785614132301 0 [(0x38,0,0x9a494a6a16693868785614132301),(0x39,0x896745,0x9a494a6a16693868785614132301),(0x89,0,0x899a494a6a166968785614132301)] [] []
    (by decide +kernel) ⟨d487 lb,d487 lb,d502 lb,trivial⟩

private theorem d468 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39494a6a166968785614132301 :=
  node lb full 0x39494a6a166968785614132301 0 [(0x38,0x9a2705,0x493a4a6a16693868785614132301),(0x3a,0x896745,0x9a494a6a16693868785614132301),(0x8a,0,0x8a39494a6a166968785614132301)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d486 lb,d487 lb,d501 lb,trivial⟩

private theorem d467 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x493a4a6a166968785614132301 :=
  node lb full 0x493a4a6a166968785614132301 0 [(0x38,0,0x493a4a6a16693868785614132301),(0x39,0x896745,0x9a494a6a16693868785614132301),(0x89,0,0x89493a4a6a166968785614132301)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d486 lb,d487 lb,d500 lb,trivial⟩

private theorem d466 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a6a4649166968785614132301 :=
  node lb full 0x3a6a4649166968785614132301 0 [] [(0x38,0x9a89796945,0x5a199a58383715576745132301)] [(0x34,16,16,false,[]),(0x39,10,10,false,[6]),(0x89,10,10,false,[6])]
    (by decide +kernel) trivial

private theorem d465 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a46166a9a4868785614132301 :=
  node lb full 0x6a46166a9a4868785614132301 0 [(0x36,1,0x482404482a8a9a78264656341201)] [] [(0x46,4,4,false,[])]
    (by decide +kernel) ⟨d485 lb,trivial⟩

private theorem d464 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3646166a9a4868785614132301 :=
  node lb full 0x3646166a9a4868785614132301 0 [(0x3a,1,0x482404482a8a9a78264656341201)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d485 lb,trivial⟩

private theorem d463 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x463a166a9a4868785614132301 :=
  node lb full 0x463a166a9a4868785614132301 0 [(0x36,1,0x482404482a8a9a78264656341201)] [] [(0x34,4,4,false,[])]
    (by decide +kernel) ⟨d485 lb,trivial⟩

private theorem d462 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x163a3439694868785614132301 :=
  node lb full 0x163a3439694868785614132301 0 [(3,0,0x16033a3439694868785614132301),(0x23,0x1202,0x16033a3439694868785614132301),(0x35,0x231202,0x16033a3439694868785614132301),(0x36,0x231202,0x16033a3439694868785614132301),(0x37,0x231202,0x16033a3439694868785614132301),(0x6a,0,0x3a346a3916694868785614132301)] [] [(0x46,16,4,false,[]),(0x4a,10,10,false,[3])]
    (by decide +kernel) ⟨d499 lb,d499 lb,d499 lb,d499 lb,d499 lb,d489 lb,trivial⟩

private theorem d461 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x33a3439694868785614132301 :=
  node lb full 0x33a3439694868785614132301 1 [(0x16,0,0x16033a3439694868785614132301)] [] [(0x34,0,0,false,[]),(0x3a,0,0,false,[]),(0x4a,10,10,false,[])]
    (by decide +kernel) ⟨d499 lb,trivial⟩

private theorem d460 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x499a6a16694868785614132301 :=
  node lb full 0x499a6a16694868785614132301 0 [(4,0,0x4499a6a16694868785614132301),(0x24,0x1202,0x4499a6a16694868785614132301),(0x39,0,0x39499a6a16694868785614132301),(0x3a,0,0x493a9a6a16694868785614132301),(0x9a,0,0x9a499a6a16694868785614132301)] [] []
    (by decide +kernel) ⟨d496 lb,d496 lb,d497 lb,d495 lb,d498 lb,trivial⟩

private theorem d459 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a9a6a16694868785614132301 :=
  node lb full 0x3a9a6a16694868785614132301 0 [(0x49,0,0x493a9a6a16694868785614132301)] [] [(0x34,16,16,true,[4]),(0x39,16,16,false,[])]
    (by decide +kernel) ⟨d495 lb,trivial⟩

private theorem d458 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a4a6a16694868785614132301 :=
  node lb full 0x3a4a6a16694868785614132301 0 [(0x39,0x89796701,0x482404482a8a9a78264656341201),(0x49,0,0x3a6a464916694868785614132301)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d485 lb,d494 lb,trivial⟩

private theorem d457 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a464916694868785614132301 :=
  node lb full 0x6a464916694868785614132301 0 [(4,0,0x6a04464916694868785614132301),(0x24,0x1202,0x6a04464916694868785614132301),(0x3a,0,0x3a6a464916694868785614132301)] [] [(0x39,21,10,false,[6]),(0x9a,21,10,false,[6])]
    (by decide +kernel) ⟨d493 lb,d493 lb,d494 lb,trivial⟩

private theorem d456 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39464916694868785614132301 :=
  node lb full 0x39464916694868785614132301 0 [(4,0,0x3904464916694868785614132301),(0x24,0x1202,0x3904464916694868785614132301)] [] [(0x34,16,16,false,[]),(0x36,25,25,true,[6]),(0x3a,16,4,true,[10]),(0x4a,16,16,false,[4]),(0x6a,21,10,false,[6])]
    (by decide +kernel) ⟨d491 lb,d491 lb,trivial⟩

private theorem d455 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4464916694868785614132301 :=
  node lb full 0x4464916694868785614132301 2 [(0x39,0,0x3904464916694868785614132301),(0x4a,0,0x4a04464916694868785614132301),(0x6a,0,0x6a04464916694868785614132301)] [] [(0x46,0,0,false,[])]
    (by decide +kernel) ⟨d491 lb,d492 lb,d493 lb,trivial⟩

private theorem d454 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a6a3916694868785614132301 :=
  node lb full 0x3a6a3916694868785614132301 0 [(0x34,0,0x3a346a3916694868785614132301),(0x4a,0x89796701,0x482404482a8a9a78264656341201)] [] []
    (by decide +kernel) ⟨d489 lb,d485 lb,trivial⟩

private theorem d453 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x346a3916694868785614132301 :=
  node lb full 0x346a3916694868785614132301 0 [(0x36,0,0x36346a3916694868785614132301),(0x3a,0,0x3a346a3916694868785614132301),(0x4a,0,0x4a346a3916694868785614132301)] [] []
    (by decide +kernel) ⟨d488 lb,d489 lb,d490 lb,trivial⟩

private theorem d452 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a4a6a16693868785614132301 :=
  node lb full 0x9a4a6a16693868785614132301 0 [(0x49,0,0x9a494a6a16693868785614132301)] [] [(0x34,4,21,false,[]),(0x39,21,21,true,[9])]
    (by decide +kernel) ⟨d487 lb,trivial⟩

private theorem d451 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x494a6a16693868785614132301 :=
  node lb full 0x494a6a16693868785614132301 0 [(0x39,0x9a2705,0x493a4a6a16693868785614132301),(0x3a,0,0x493a4a6a16693868785614132301),(0x9a,0,0x9a494a6a16693868785614132301)] [] [(0x34,4,21,false,[])]
    (by decide +kernel) ⟨d486 lb,d486 lb,d487 lb,trivial⟩

private theorem d450 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a4a6a16693868785614132301 :=
  node lb full 0x3a4a6a16693868785614132301 0 [(0x49,0,0x493a4a6a16693868785614132301)] [] [(0x34,4,21,false,[]),(0x39,21,21,true,[9])]
    (by decide +kernel) ⟨d486 lb,trivial⟩

private theorem d449 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a464916693868785614132301 :=
  node lb full 0x9a464916693868785614132301 0 [] [] [(0x34,4,4,false,[]),(0x36,20,20,true,[6])]
    (by decide +kernel) trivial

private theorem d448 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a464916693868785614132301 :=
  node lb full 0x6a464916693868785614132301 0 [] [(0x3a,0x9a89796945,0x5a199a58383715576745132301)] [(0x34,4,4,false,[]),(0x39,10,10,false,[6]),(0x9a,10,10,false,[6])]
    (by decide +kernel) trivial

private theorem d447 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x46394916693868785614132301 :=
  node lb full 0x46394916693868785614132301 0 [] [] [(0x34,4,4,false,[]),(0x36,20,20,true,[6]),(0x3a,10,10,false,[3]),(0x4a,4,4,false,[4]),(0x6a,10,10,false,[6])]
    (by decide +kernel) trivial

private theorem d446 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x464a166a393868785614132301 :=
  node lb full 0x464a166a393868785614132301 0 [] [] [(0x34,9,9,true,[10]),(0x49,4,4,false,[]),(0x69,4,10,false,[4]),(0x9a,9,9,false,[3])]
    (by decide +kernel) trivial

private theorem d445 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x37575a177a7989674514132301 :=
  node lb full 0x37575a177a7989674514132301 0 [] [] [(0x35,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d444 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x575a177a397989674514132301 :=
  node lb full 0x575a177a397989674514132301 0 [] [] [(0x35,10,10,false,[]),(0x37,20,20,true,[7])]
    (by decide +kernel) trivial

private theorem d443 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a242804488a9a784656341201 :=
  node lb full 0x6a242804488a9a784656341201 1 [(0x46,0,0x482404482a8a9a78264656341201)] [] [(0x26,0,0,false,[])]
    (by decide +kernel) ⟨d485 lb,trivial⟩

private theorem d442 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x46242804488a9a784656341201 :=
  node lb full 0x46242804488a9a784656341201 1 [(0x4a,0,0x482404482a8a9a78264656341201)] [] [(0x24,0,0,false,[])]
    (by decide +kernel) ⟨d485 lb,trivial⟩

private theorem d441 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a2404488a9a78264656341201 :=
  node lb full 0x4a2404488a9a78264656341201 1 [] [] [(0x24,0,0,false,[]),(0x28,0,0,false,[]),(0x48,0,0,true,[8])]
    (by decide +kernel) trivial

private theorem d440 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x482404488a9a78264656341201 :=
  node lb full 0x482404488a9a78264656341201 1 [] [] [(0x24,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d439 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2404482a8a9a78264656341201 :=
  node lb full 0x2404482a8a9a78264656341201 1 [(0x48,0,0x482404482a8a9a78264656341201)] [] [(0x28,0,0,false,[])]
    (by decide +kernel) ⟨d485 lb,trivial⟩

private theorem d438 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a9a8a188915576745132301 :=
  node lb full 0x5a9a8a188915576745132301 0 [(0x37,0,0x5a9a8a18893715576745132301),(0x59,0,0x599a5a8a188915576745132301)] [] []
    (by decide +kernel) ⟨d481 lb,d484 lb,trivial⟩

private theorem d437 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a9a8a188915576745132301 :=
  node lb full 0x3a9a8a188915576745132301 0 [(0x37,0,0x3a9a8a18893715576745132301),(0x59,0x786745,0x3a6a4649166968785614132301)] [] [(0x35,16,16,true,[5]),(0x39,16,16,false,[])]
    (by decide +kernel) ⟨d480 lb,d466 lb,trivial⟩

private theorem d436 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a5a8a188915576745132301 :=
  node lb full 0x9a5a8a188915576745132301 0 [(0x37,0,0x9a5a8a18893715576745132301),(0x59,0,0x599a5a8a188915576745132301)] [] []
    (by decide +kernel) ⟨d479 lb,d484 lb,trivial⟩

private theorem d435 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a5a8a188915576745132301 :=
  node lb full 0x3a5a8a188915576745132301 0 [(0x37,0,0x3a5a8a18893715576745132301),(0x59,0,0x593a5a8a188915576745132301)] [] [(0x35,16,16,false,[]),(0x39,16,16,true,[9])]
    (by decide +kernel) ⟨d478 lb,d483 lb,trivial⟩

private theorem d434 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a5a59188915576745132301 :=
  node lb full 0x3a5a59188915576745132301 0 [(0x37,0x9a89,0x5a199a58383715576745132301),(0x38,0,0x383a5a59188915576745132301)] [] [(0x39,10,10,false,[5]),(0x79,10,10,false,[5])]
    (by decide +kernel) ⟨d470 lb,d482 lb,trivial⟩

private theorem d433 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a5a59893715576745132301 :=
  node lb full 0x3a5a59893715576745132301 0 [(0x18,0x9a89,0x5a199a58383715576745132301)] [] [(0x13,24,24,true,[9]),(0x15,10,10,true,[9]),(0x39,10,10,false,[5])]
    (by decide +kernel) ⟨d470 lb,trivial⟩

private theorem d432 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a3559893715576745132301 :=
  node lb full 0x9a3559893715576745132301 0 [(0x18,0,0x9a355918893715576745132301)] [] [(0x13,24,24,false,[])]
    (by decide +kernel) ⟨d477 lb,trivial⟩

private theorem d431 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x593559893715576745132301 :=
  node lb full 0x593559893715576745132301 0 [(0x18,0,0x59355918893715576745132301)] [] [(0x13,24,24,false,[]),(0x1a,24,24,false,[1]),(0x3a,10,10,false,[3]),(0x5a,10,10,false,[5])]
    (by decide +kernel) ⟨d476 lb,trivial⟩

private theorem d430 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a3a39893715576745132301 :=
  node lb full 0x5a3a39893715576745132301 0 [(0x18,0x9a89,0x3a199a38583715576745132301)] [] [(0x13,10,10,true,[9]),(0x15,24,24,true,[9]),(0x59,10,10,false,[3])]
    (by decide +kernel) ⟨d472 lb,trivial⟩

private theorem d429 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a8a18893715576745132301 :=
  node lb full 0x9a8a18893715576745132301 0 [(0x39,0,0x8a383918893715576745132301),(0x3a,0,0x3a9a8a18893715576745132301),(0x59,0x786745,0x6a464916693868785614132301),(0x5a,0,0x5a9a8a18893715576745132301)] [] [(0x35,8,8,true,[5])]
    (by decide +kernel) ⟨d474 lb,d480 lb,d448 lb,d481 lb,trivial⟩

private theorem d428 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a8a18893715576745132301 :=
  node lb full 0x5a8a18893715576745132301 0 [(0x39,0,0x5a8a3918893715576745132301),(0x3a,0,0x3a5a8a18893715576745132301),(0x59,0x9a786745,0x6a464916693868785614132301),(0x9a,0,0x9a5a8a18893715576745132301)] [] [(0x35,8,26,true,[5,10])]
    (by decide +kernel) ⟨d475 lb,d478 lb,d448 lb,d479 lb,trivial⟩

private theorem d427 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a8a18893715576745132301 :=
  node lb full 0x3a8a18893715576745132301 0 [(0x39,0x9a,0x8a383918893715576745132301),(0x59,0x9a,0x5a8a3918893715576745132301)] [] [(0x35,8,26,true,[5,10]),(0x5a,0,18,false,[0]),(0x9a,0,18,false,[0])]
    (by decide +kernel) ⟨d474 lb,d475 lb,trivial⟩

private theorem d426 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a5918893715576745132301 :=
  node lb full 0x9a5918893715576745132301 0 [(0x35,0,0x9a355918893715576745132301),(0x58,0x786745,0x9a464916693868785614132301)] [] [(0x38,8,8,false,[])]
    (by decide +kernel) ⟨d477 lb,d449 lb,trivial⟩

private theorem d425 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a5918893715576745132301 :=
  node lb full 0x5a5918893715576745132301 0 [(0x3a,0x9a89,0x5a199a58383715576745132301),(0x8a,0x786745,0x6a464916693868785614132301)] [] [(0x38,8,8,false,[]),(0x39,10,10,false,[5]),(0x9a,10,10,false,[5])]
    (by decide +kernel) ⟨d470 lb,d448 lb,trivial⟩

private theorem d424 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x395918893715576745132301 :=
  node lb full 0x395918893715576745132301 0 [(0x35,0,0x59355918893715576745132301),(0x58,0x786745,0x46394916693868785614132301)] [] [(0x38,8,8,false,[]),(0x3a,10,10,false,[3]),(0x5a,10,10,false,[5]),(0x8a,10,10,false,[8])]
    (by decide +kernel) ⟨d476 lb,d447 lb,trivial⟩

private theorem d423 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x355918893715576745132301 :=
  node lb full 0x355918893715576745132301 0 [(0x59,0,0x59355918893715576745132301),(0x5a,0x9a8935,0x5a199a58383715576745132301),(0x9a,0,0x9a355918893715576745132301)] [] [(0x38,8,25,true,[5,9]),(0x3a,10,10,true,[5,9]),(0x58,24,24,true,[8,9]),(0x8a,10,10,true,[5,9])]
    (by decide +kernel) ⟨d476 lb,d470 lb,d477 lb,trivial⟩

private theorem d422 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a3918893715576745132301 :=
  node lb full 0x8a3918893715576745132301 0 [(0x3a,0,0x8a383918893715576745132301),(0x5a,0,0x5a8a3918893715576745132301)] [] [(0x35,10,10,true,[5,9]),(0x59,10,10,false,[8]),(0x9a,10,10,false,[8])]
    (by decide +kernel) ⟨d474 lb,d475 lb,trivial⟩

private theorem d421 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a3918893715576745132301 :=
  node lb full 0x3a3918893715576745132301 0 [(0x5a,0x9a89,0x3a199a38583715576745132301),(0x8a,0,0x8a383918893715576745132301)] [] [(0x58,8,8,false,[]),(0x59,10,10,false,[3]),(0x9a,10,10,false,[3])]
    (by decide +kernel) ⟨d472 lb,d474 lb,trivial⟩

private theorem d420 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x383918893715576745132301 :=
  node lb full 0x383918893715576745132301 0 [(0x5a,0x9a89,0x393a199a583715576745132301),(0x8a,0,0x8a383918893715576745132301)] [] [(0x35,8,8,false,[]),(0x3a,8,8,false,[3]),(0x58,24,24,true,[8,9]),(0x59,0,18,false,[0]),(0x9a,0,18,false,[0])]
    (by decide +kernel) ⟨d473 lb,d474 lb,trivial⟩

private theorem d419 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x353918893715576745132301 :=
  node lb full 0x353918893715576745132301 0 [(0x5a,0x9a89,0x3a199a38583715576745132301)] [] [(0x38,8,25,true,[5,9]),(0x3a,10,10,true,[5,9]),(0x58,24,24,true,[8,9]),(0x59,0,18,false,[0]),(0x8a,10,10,true,[5,9]),(0x9a,0,18,false,[0])]
    (by decide +kernel) ⟨d472 lb,trivial⟩

private theorem d418 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a199a583715576745132301 :=
  node lb full 0x8a199a583715576745132301 0 [(0x38,0x8a,0x3a199a38583715576745132301),(0x89,0x8978675945,0x9a464916693868785614132301)] [] [(0x39,9,9,false,[])]
    (by decide +kernel) ⟨d472 lb,d449 lb,trivial⟩

private theorem d417 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a199a583715576745132301 :=
  node lb full 0x3a199a583715576745132301 0 [(0x38,0,0x3a199a38583715576745132301),(0x39,0,0x393a199a583715576745132301)] [] [(0x89,9,9,false,[]),(0x8a,8,8,false,[5])]
    (by decide +kernel) ⟨d472 lb,d473 lb,trivial⟩

private theorem d416 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a9a38583715576745132301 :=
  node lb full 0x3a9a38583715576745132301 0 [(0x19,0,0x3a199a38583715576745132301)] [] [(0x13,25,25,true,[10])]
    (by decide +kernel) ⟨d472 lb,trivial⟩

private theorem d415 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x199a38583715576745132301 :=
  node lb full 0x199a38583715576745132301 0 [(0x3a,0,0x3a199a38583715576745132301)] [] [(0x39,9,9,false,[]),(0x9a,0,1,false,[0])]
    (by decide +kernel) ⟨d472 lb,trivial⟩

private theorem d414 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a3938583715576745132301 :=
  node lb full 0x9a3938583715576745132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d413 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a199a383715576745132301 :=
  node lb full 0x8a199a383715576745132301 0 [(0x58,0x8a,0x5a199a58383715576745132301),(0x89,0,0x898a199a383715576745132301)] [] [(0x59,9,9,false,[])]
    (by decide +kernel) ⟨d470 lb,d471 lb,trivial⟩

private theorem d412 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a199a383715576745132301 :=
  node lb full 0x5a199a383715576745132301 0 [(0x58,0,0x5a199a58383715576745132301),(0x59,0x89786745,0x464a166a393868785614132301)] [] [(0x89,9,9,false,[]),(0x8a,8,8,false,[3])]
    (by decide +kernel) ⟨d470 lb,d446 lb,trivial⟩

private theorem d411 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a8959383715576745132301 :=
  node lb full 0x8a8959383715576745132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d410 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a9a58383715576745132301 :=
  node lb full 0x5a9a58383715576745132301 0 [(0x19,0,0x5a199a58383715576745132301)] [] [(0x15,25,25,true,[10])]
    (by decide +kernel) ⟨d470 lb,trivial⟩

private theorem d409 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x199a58383715576745132301 :=
  node lb full 0x199a58383715576745132301 0 [(0x5a,0,0x5a199a58383715576745132301)] [] [(0x59,9,9,false,[]),(0x9a,0,1,false,[0])]
    (by decide +kernel) ⟨d470 lb,trivial⟩

private theorem d408 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a5958383715576745132301 :=
  node lb full 0x9a5958383715576745132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d407 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a3989353715576745132301 :=
  node lb full 0x9a3989353715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x18,8,8,true,[5])]
    (by decide +kernel) trivial

private theorem d406 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a9a38353715576745132301 :=
  node lb full 0x8a9a38353715576745132301 0 [] [] [(0x18,0,1,false,[0,1]),(0x19,9,9,true,[5]),(0x39,8,8,true,[5]),(0x58,8,8,false,[3])]
    (by decide +kernel) trivial

private theorem d405 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x373a5a597989671545132301 :=
  node lb full 0x373a5a597989671545132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x17,16,16,true,[7])]
    (by decide +kernel) trivial

private theorem d404 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x575a3a397989671545132301 :=
  node lb full 0x575a3a397989671545132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x17,20,20,true,[7])]
    (by decide +kernel) trivial

private theorem d403 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a4a6a166968785614132301 :=
  node lb full 0x9a4a6a166968785614132301 0 [(0x38,0,0x9a4a6a16693868785614132301),(0x39,0x89785634,0x37575a177a7989674514132301),(0x49,0,0x9a494a6a166968785614132301)] [] []
    (by decide +kernel) ⟨d452 lb,d445 lb,d469 lb,trivial⟩

private theorem d402 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a4a6a166968785614132301 :=
  node lb full 0x8a4a6a166968785614132301 0 [(0x38,0,0x3a4a6a16693868785614132301),(0x39,0x8949342705,0x3a9a6a16694868785614132301),(0x49,0x9a382705,0x39494a6a166968785614132301)] [] [(0x48,20,20,true,[8]),(0x89,21,21,true,[9])]
    (by decide +kernel) ⟨d450 lb,d459 lb,d468 lb,trivial⟩

private theorem d401 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x494a6a166968785614132301 :=
  node lb full 0x494a6a166968785614132301 0 [(0x38,0,0x494a6a16693868785614132301),(0x39,0,0x39494a6a166968785614132301),(0x3a,0,0x493a4a6a166968785614132301),(0x89,0x9a382705,0x493a4a6a166968785614132301),(0x8a,0x9a382705,0x39494a6a166968785614132301),(0x9a,0,0x9a494a6a166968785614132301)] [] []
    (by decide +kernel) ⟨d451 lb,d468 lb,d467 lb,d467 lb,d468 lb,d469 lb,trivial⟩

private theorem d400 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a4a6a166968785614132301 :=
  node lb full 0x3a4a6a166968785614132301 0 [(0x38,0,0x3a4a6a16693868785614132301),(0x39,0x89785634,0x37575a177a7989674514132301),(0x49,0,0x493a4a6a166968785614132301)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d450 lb,d445 lb,d467 lb,trivial⟩

private theorem d399 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a4649166968785614132301 :=
  node lb full 0x9a4649166968785614132301 0 [(0x38,0,0x9a464916693868785614132301)] [] []
    (by decide +kernel) ⟨d449 lb,trivial⟩

private theorem d398 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a4649166968785614132301 :=
  node lb full 0x6a4649166968785614132301 0 [(0x38,0,0x6a464916693868785614132301),(0x3a,0,0x3a6a4649166968785614132301),(0x8a,0x382705,0x3a6a4649166968785614132301)] [] [(0x39,10,10,false,[6]),(0x89,10,10,false,[6]),(0x9a,10,10,false,[6])]
    (by decide +kernel) ⟨d448 lb,d466 lb,d466 lb,trivial⟩

private theorem d397 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x463949166968785614132301 :=
  node lb full 0x463949166968785614132301 0 [(0x38,0,0x46394916693868785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3a,16,16,true,[10]),(0x4a,4,4,false,[4]),(0x6a,10,10,false,[6])]
    (by decide +kernel) ⟨d447 lb,trivial⟩

private theorem d396 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x46166a9a4868785614132301 :=
  node lb full 0x46166a9a4868785614132301 0 [(0x36,0,0x3646166a9a4868785614132301),(0x3a,0,0x463a166a9a4868785614132301),(0x6a,0,0x6a46166a9a4868785614132301)] [] []
    (by decide +kernel) ⟨d464 lb,d463 lb,d465 lb,trivial⟩

private theorem d395 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a166a9a4868785614132301 :=
  node lb full 0x3a166a9a4868785614132301 0 [(0x46,0,0x463a166a9a4868785614132301)] [] [(0x34,16,4,true,[4]),(0x36,16,4,false,[])]
    (by decide +kernel) ⟨d463 lb,trivial⟩

private theorem d394 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a3439694868785614132301 :=
  node lb full 0x3a3439694868785614132301 0 [(3,0,0x33a3439694868785614132301),(0x13,0x231202,0x33a3439694868785614132301),(0x16,0,0x163a3439694868785614132301),(0x23,2,0x33a3439694868785614132301),(0x35,0x2302,0x33a3439694868785614132301),(0x36,0x2302,0x33a3439694868785614132301),(0x37,0x2302,0x33a3439694868785614132301)] [] [(0x4a,10,10,false,[3])]
    (by decide +kernel) ⟨d461 lb,d461 lb,d462 lb,d461 lb,d461 lb,d461 lb,d461 lb,trivial⟩

private theorem d393 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a6a16694868785614132301 :=
  node lb full 0x9a6a16694868785614132301 0 [(0x3a,0,0x3a9a6a16694868785614132301),(0x49,0,0x499a6a16694868785614132301),(0x4a,0x7856392806,0x37575a177a7989674514132301)] [] []
    (by decide +kernel) ⟨d459 lb,d460 lb,d445 lb,trivial⟩

private theorem d392 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a6a16694868785614132301 :=
  node lb full 0x4a6a16694868785614132301 0 [(0x39,0x34,0x3a6a3916694868785614132301),(0x3a,0,0x3a4a6a16694868785614132301),(0x49,0,0x6a464916694868785614132301),(0x9a,0x9a897a695a473a291707,0x46242804488a9a784656341201)] [] []
    (by decide +kernel) ⟨d454 lb,d458 lb,d457 lb,d442 lb,trivial⟩

private theorem d391 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a4916694868785614132301 :=
  node lb full 0x6a4916694868785614132301 0 [(0x4a,0,0x6a464916694868785614132301)] [] [(0x39,21,10,false,[6]),(0x9a,21,10,false,[6])]
    (by decide +kernel) ⟨d457 lb,trivial⟩

private theorem d390 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a4916694868785614132301 :=
  node lb full 0x4a4916694868785614132301 0 [(0x6a,0,0x6a464916694868785614132301)] [] [(4,21,10,true,[9]),(0x24,21,10,true,[9]),(0x39,21,10,false,[4])]
    (by decide +kernel) ⟨d457 lb,trivial⟩

private theorem d389 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x464916694868785614132301 :=
  node lb full 0x464916694868785614132301 0 [(4,0,0x4464916694868785614132301),(0x24,0x1202,0x4464916694868785614132301),(0x39,0,0x39464916694868785614132301),(0x6a,0,0x6a464916694868785614132301)] [] [(0x4a,4,4,false,[4])]
    (by decide +kernel) ⟨d455 lb,d455 lb,d456 lb,d457 lb,trivial⟩

private theorem d388 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a3916694868785614132301 :=
  node lb full 0x6a3916694868785614132301 0 [(0x34,0,0x346a3916694868785614132301),(0x3a,0,0x3a6a3916694868785614132301),(0x4a,0x34,0x3a6a3916694868785614132301)] [] []
    (by decide +kernel) ⟨d453 lb,d454 lb,d454 lb,trivial⟩

private theorem d387 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x363a9a494868785614132301 :=
  node lb full 0x363a9a494868785614132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d386 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x393a6a494868785614132301 :=
  node lb full 0x393a6a494868785614132301 0 [] [] [(0x16,16,4,true,[9])]
    (by decide +kernel) trivial

private theorem d385 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a166a494868785614132301 :=
  node lb full 0x3a166a494868785614132301 0 [] [] [(0x36,16,4,false,[]),(0x39,16,4,true,[9]),(0x69,21,10,false,[])]
    (by decide +kernel) trivial

private theorem d384 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a166a9a3868785614132301 :=
  node lb full 0x4a166a9a3868785614132301 0 [(0x46,0x7967574536251303,0x6a242804488a9a784656341201)] [] [(0x34,16,4,true,[4]),(0x36,16,4,false,[])]
    (by decide +kernel) ⟨d443 lb,trivial⟩

private theorem d383 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x46363a9a3868785614132301 :=
  node lb full 0x46363a9a3868785614132301 0 [] [] [(0x13,4,4,true,[10]),(0x34,5,6,false,[3,5])]
    (by decide +kernel) trivial

private theorem d382 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a4a49693868785614132301 :=
  node lb full 0x3a4a49693868785614132301 0 [] [] [(0x16,16,4,true,[10]),(0x39,10,10,false,[4]),(0x9a,10,10,false,[4])]
    (by decide +kernel) trivial

private theorem d381 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a6a16693868785614132301 :=
  node lb full 0x4a6a16693868785614132301 0 [(0x3a,0,0x3a4a6a16693868785614132301),(0x49,0,0x494a6a16693868785614132301),(0x9a,0,0x9a4a6a16693868785614132301)] [] [(0x34,4,21,false,[]),(0x39,21,21,true,[9])]
    (by decide +kernel) ⟨d450 lb,d451 lb,d452 lb,trivial⟩

private theorem d380 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a4916693868785614132301 :=
  node lb full 0x9a4916693868785614132301 0 [(0x46,0,0x9a464916693868785614132301)] [] [(0x34,4,21,false,[]),(0x36,16,4,false,[])]
    (by decide +kernel) ⟨d449 lb,trivial⟩

private theorem d379 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a4916693868785614132301 :=
  node lb full 0x4a4916693868785614132301 0 [(0x6a,0,0x6a464916693868785614132301)] [] [(0x36,16,4,false,[]),(0x39,10,10,false,[4]),(0x3a,16,4,true,[10]),(0x9a,10,10,false,[4])]
    (by decide +kernel) ⟨d448 lb,trivial⟩

private theorem d378 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x464916693868785614132301 :=
  node lb full 0x464916693868785614132301 0 [(0x39,0,0x46394916693868785614132301),(0x3a,0x9a,0x464a166a393868785614132301),(0x6a,0,0x6a464916693868785614132301),(0x9a,0,0x9a464916693868785614132301)] [] [(0x34,4,4,false,[]),(0x36,20,20,true,[6,9]),(0x4a,4,4,false,[4])]
    (by decide +kernel) ⟨d447 lb,d446 lb,d448 lb,d449 lb,trivial⟩

private theorem d377 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x394916693868785614132301 :=
  node lb full 0x394916693868785614132301 0 [(0x46,0,0x46394916693868785614132301)] [] [(0x34,4,21,false,[]),(0x36,16,4,false,[]),(0x3a,10,10,false,[3]),(0x4a,10,10,false,[4]),(0x6a,10,10,false,[6])]
    (by decide +kernel) ⟨d447 lb,trivial⟩

private theorem d376 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a166a393868785614132301 :=
  node lb full 0x4a166a393868785614132301 0 [(0x46,0,0x464a166a393868785614132301)] [] [(0x49,16,4,true,[9]),(0x69,16,4,false,[]),(0x9a,9,9,false,[3])]
    (by decide +kernel) ⟨d446 lb,trivial⟩

private theorem d375 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a6946393868785614132301 :=
  node lb full 0x6a6946393868785614132301 0 [] [] [(0x4a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d374 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3814488a9a78465614132301 :=
  node lb full 0x3814488a9a78465614132301 0 [] [] [(0x34,4,4,false,[]),(0x36,7,8,false,[7]),(0x6a,7,8,false,[7])]
    (by decide +kernel) trivial

private theorem d373 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3804488a9a78465614132301 :=
  node lb full 0x3804488a9a78465614132301 1 [] [] [(0x34,0,18,false,[]),(0x36,7,8,false,[7]),(0x6a,7,8,false,[7])]
    (by decide +kernel) trivial

private theorem d372 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x14483a8a9a78465614132301 :=
  node lb full 0x14483a8a9a78465614132301 0 [] [] [(0x34,4,4,false,[]),(0x36,7,8,false,[7]),(0x38,4,4,true,[8]),(0x48,4,4,false,[]),(0x68,7,8,false,[7])]
    (by decide +kernel) trivial

private theorem d371 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4483a8a9a78465614132301 :=
  node lb full 0x4483a8a9a78465614132301 1 [] [] [(0x34,0,18,false,[]),(0x36,7,8,false,[7]),(0x38,0,0,true,[8]),(0x48,0,0,false,[]),(0x68,7,8,false,[7])]
    (by decide +kernel) trivial

private theorem d370 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a6939387847465614132301 :=
  node lb full 0x6a6939387847465614132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d369 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a3938784736465614132301 :=
  node lb full 0x9a3938784736465614132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d368 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x575a177a7989674514132301 :=
  node lb full 0x575a177a7989674514132301 0 [(0x37,0,0x37575a177a7989674514132301),(0x39,0,0x575a177a397989674514132301)] [] []
    (by decide +kernel) ⟨d445 lb,d444 lb,trivial⟩

private theorem d367 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a177a597989674514132301 :=
  node lb full 0x3a177a597989674514132301 0 [] [] [(0x35,20,10,false,[]),(0x37,16,4,false,[]),(0x57,20,10,true,[7])]
    (by decide +kernel) trivial

private theorem d366 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a177a397989674514132301 :=
  node lb full 0x5a177a397989674514132301 0 [(0x57,0,0x575a177a397989674514132301)] [] [(0x35,16,10,false,[]),(0x37,16,4,false,[])]
    (by decide +kernel) ⟨d444 lb,trivial⟩

private theorem d365 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a2804488a9a784656341201 :=
  node lb full 0x6a2804488a9a784656341201 1 [(0x24,0,0x6a242804488a9a784656341201)] [] [(0x26,0,0,true,[6]),(0x46,0,0,false,[])]
    (by decide +kernel) ⟨d443 lb,trivial⟩

private theorem d364 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x242804488a9a784656341201 :=
  node lb full 0x242804488a9a784656341201 1 [(0x46,0,0x46242804488a9a784656341201),(0x4a,0x8a6a5937,0x46242804488a9a784656341201),(0x6a,0,0x6a242804488a9a784656341201)] [] []
    (by decide +kernel) ⟨d442 lb,d442 lb,d443 lb,trivial⟩

private theorem d363 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2404488a9a78264656341201 :=
  node lb full 0x2404488a9a78264656341201 1 [(0x48,0,0x482404488a9a78264656341201),(0x4a,0,0x4a2404488a9a78264656341201)] [] [(0x28,0,0,false,[])]
    (by decide +kernel) ⟨d440 lb,d441 lb,trivial⟩

private theorem d362 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x28482a8a9a78264656341201 :=
  node lb full 0x28482a8a9a78264656341201 0 [] [] [(4,0,0,true,[8]),(0x14,2,2,true,[8]),(0x24,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d361 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4482a8a9a78264656341201 :=
  node lb full 0x4482a8a9a78264656341201 1 [(0x24,0,0x2404482a8a9a78264656341201)] [] [(0x28,0,0,true,[8]),(0x48,0,0,false,[])]
    (by decide +kernel) ⟨d439 lb,trivial⟩

private theorem d360 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x488a288a9a78264656341201 :=
  node lb full 0x488a288a9a78264656341201 0 [] [] [(0x24,3,4,false,[2,3])]
    (by decide +kernel) trivial

private theorem d359 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2a7a29798947264656341201 :=
  node lb full 0x2a7a29798947264656341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d358 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3513398937576745132301 :=
  node lb full 0x3513398937576745132301 0 [(0x5a,0x9a89,0x9a3938583715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x1a,10,10,true,[5,9]),(0x3a,10,10,true,[5,9]),(0x59,0,18,false,[0]),(0x9a,0,18,false,[0])]
    (by decide +kernel) ⟨d414 lb,trivial⟩

private theorem d357 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x188a9a3837576745132301 :=
  node lb full 0x188a9a3837576745132301 0 [(0x58,0x8a,0x9a5958383715576745132301)] [] [(0x15,0,1,false,[0,1])]
    (by decide +kernel) ⟨d408 lb,trivial⟩

private theorem d356 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a5a598915576745132301 :=
  node lb full 0x3a5a598915576745132301 0 [(0x18,0,0x3a5a59188915576745132301),(0x37,0,0x3a5a59893715576745132301)] [] [(0x13,24,24,true,[9]),(0x15,10,10,true,[9]),(0x39,10,10,false,[5]),(0x79,10,10,false,[5])]
    (by decide +kernel) ⟨d434 lb,d433 lb,trivial⟩

private theorem d355 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a8a188915576745132301 :=
  node lb full 0x9a8a188915576745132301 0 [(0x37,0,0x9a8a18893715576745132301),(0x3a,0,0x3a9a8a188915576745132301),(0x59,0x786745,0x6a4649166968785614132301),(0x5a,0,0x5a9a8a188915576745132301),(0x7a,0x372604,0x3a9a8a188915576745132301)] [] []
    (by decide +kernel) ⟨d429 lb,d437 lb,d398 lb,d438 lb,d437 lb,trivial⟩

private theorem d354 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a8a188915576745132301 :=
  node lb full 0x5a8a188915576745132301 0 [(0x37,0,0x5a8a18893715576745132301),(0x3a,0,0x3a5a8a188915576745132301),(0x59,0x9a786745,0x6a4649166968785614132301),(0x7a,0x372604,0x3a5a8a188915576745132301),(0x9a,0,0x9a5a8a188915576745132301)] [] []
    (by decide +kernel) ⟨d428 lb,d435 lb,d398 lb,d435 lb,d436 lb,trivial⟩

private theorem d353 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a59188915576745132301 :=
  node lb full 0x9a59188915576745132301 0 [(0x37,0,0x9a5918893715576745132301),(0x58,0x786745,0x9a4649166968785614132301)] [] []
    (by decide +kernel) ⟨d426 lb,d399 lb,trivial⟩

private theorem d352 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a59188915576745132301 :=
  node lb full 0x5a59188915576745132301 0 [(0x37,0,0x5a5918893715576745132301),(0x3a,0,0x3a5a59188915576745132301),(0x7a,0x372604,0x3a5a59188915576745132301),(0x8a,0x786745,0x6a4649166968785614132301)] [] [(0x39,10,10,false,[5]),(0x79,10,10,false,[5]),(0x9a,10,10,false,[5])]
    (by decide +kernel) ⟨d425 lb,d434 lb,d434 lb,d398 lb,trivial⟩

private theorem d351 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3959188915576745132301 :=
  node lb full 0x3959188915576745132301 0 [(0x37,0,0x395918893715576745132301),(0x58,0x786745,0x463949166968785614132301)] [] [(0x35,16,16,false,[]),(0x38,16,16,false,[]),(0x3a,16,16,true,[10]),(0x5a,10,10,false,[5]),(0x8a,10,10,false,[8])]
    (by decide +kernel) ⟨d424 lb,d397 lb,trivial⟩

private theorem d350 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a199a5815576745132301 :=
  node lb full 0x8a199a5815576745132301 0 [(0x37,0,0x8a199a583715576745132301),(0x89,0x8978675945,0x9a4649166968785614132301)] [] []
    (by decide +kernel) ⟨d418 lb,d399 lb,trivial⟩

private theorem d349 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x199a385815576745132301 :=
  node lb full 0x199a385815576745132301 0 [(0x37,0,0x199a38583715576745132301)] [] [(0x39,9,9,false,[]),(0x3a,16,16,true,[10]),(0x9a,0,1,false,[0])]
    (by decide +kernel) ⟨d415 lb,trivial⟩

private theorem d348 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a59893715576745132301 :=
  node lb full 0x9a59893715576745132301 0 [(0x18,0,0x9a5918893715576745132301),(0x35,0,0x9a3559893715576745132301)] [] [(0x15,24,24,false,[])]
    (by decide +kernel) ⟨d426 lb,d432 lb,trivial⟩

private theorem d347 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a59893715576745132301 :=
  node lb full 0x5a59893715576745132301 0 [(0x18,0,0x5a5918893715576745132301),(0x3a,0,0x3a5a59893715576745132301)] [] [(0x15,10,10,true,[9]),(0x1a,24,24,true,[9]),(0x39,10,10,false,[5]),(0x9a,10,10,false,[5])]
    (by decide +kernel) ⟨d425 lb,d433 lb,trivial⟩

private theorem d346 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3959893715576745132301 :=
  node lb full 0x3959893715576745132301 0 [(0x18,0,0x395918893715576745132301),(0x35,0,0x593559893715576745132301)] [] [(0x15,24,24,false,[]),(0x1a,24,24,false,[1]),(0x3a,10,10,false,[3]),(0x5a,10,10,false,[5])]
    (by decide +kernel) ⟨d424 lb,d431 lb,trivial⟩

private theorem d345 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3559893715576745132301 :=
  node lb full 0x3559893715576745132301 0 [(0x18,0,0x355918893715576745132301),(0x59,0,0x593559893715576745132301),(0x5a,0x9a8935,0x5a9a58383715576745132301),(0x9a,0,0x9a3559893715576745132301)] [] [(0x13,24,24,true,[9]),(0x1a,10,10,true,[5,9]),(0x3a,10,10,true,[5,9])]
    (by decide +kernel) ⟨d423 lb,d431 lb,d410 lb,d432 lb,trivial⟩

private theorem d344 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a39893715576745132301 :=
  node lb full 0x3a39893715576745132301 0 [(0x18,0,0x3a3918893715576745132301),(0x5a,0,0x5a3a39893715576745132301)] [] [(0x13,10,10,true,[9]),(0x1a,24,24,true,[9]),(0x59,10,10,false,[3]),(0x9a,10,10,false,[3])]
    (by decide +kernel) ⟨d421 lb,d430 lb,trivial⟩

private theorem d343 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3539893715576745132301 :=
  node lb full 0x3539893715576745132301 0 [(0x18,0,0x353918893715576745132301),(0x5a,0x9a89,0x3a9a38583715576745132301)] [] [(0x13,24,24,true,[9]),(0x1a,10,10,true,[5,9]),(0x3a,10,10,true,[5,9]),(0x59,0,18,false,[0]),(0x9a,0,18,false,[0])]
    (by decide +kernel) ⟨d419 lb,d416 lb,trivial⟩

private theorem d342 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a18893715576745132301 :=
  node lb full 0x8a18893715576745132301 0 [(0x39,0,0x8a3918893715576745132301),(0x3a,0,0x3a8a18893715576745132301),(0x59,0x78675645,0x4a4916693868785614132301),(0x5a,0,0x5a8a18893715576745132301),(0x9a,0,0x9a8a18893715576745132301)] [] [(0x35,8,8,true,[5])]
    (by decide +kernel) ⟨d422 lb,d427 lb,d379 lb,d428 lb,d429 lb,trivial⟩

private theorem d341 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5918893715576745132301 :=
  node lb full 0x5918893715576745132301 0 [(0x35,0,0x355918893715576745132301),(0x39,0,0x395918893715576745132301),(0x3a,0x9a89,0x5a199a383715576745132301),(0x58,0x786745,0x464916693868785614132301),(0x5a,0,0x5a5918893715576745132301),(0x8a,0x78675645,0x4a4916693868785614132301),(0x9a,0,0x9a5918893715576745132301)] [] [(0x38,8,8,false,[])]
    (by decide +kernel) ⟨d423 lb,d424 lb,d412 lb,d378 lb,d425 lb,d379 lb,d426 lb,trivial⟩

private theorem d340 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3918893715576745132301 :=
  node lb full 0x3918893715576745132301 0 [(0x35,0,0x353918893715576745132301),(0x38,0,0x383918893715576745132301),(0x3a,0,0x3a3918893715576745132301),(0x5a,0x9a89,0x3a199a583715576745132301),(0x8a,0,0x8a3918893715576745132301)] [] [(0x58,8,8,false,[]),(0x59,0,18,false,[0]),(0x9a,0,18,false,[0])]
    (by decide +kernel) ⟨d419 lb,d420 lb,d421 lb,d417 lb,d422 lb,trivial⟩

private theorem d339 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a9a583715576745132301 :=
  node lb full 0x8a9a583715576745132301 0 [(0x19,0,0x8a199a583715576745132301),(0x38,0x8a,0x3a9a38583715576745132301)] [] [(0x18,0,1,false,[0,1])]
    (by decide +kernel) ⟨d418 lb,d416 lb,trivial⟩

private theorem d338 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a9a583715576745132301 :=
  node lb full 0x3a9a583715576745132301 0 [(0x19,0,0x3a199a583715576745132301),(0x38,0,0x3a9a38583715576745132301)] [] [(0x13,25,25,true,[10]),(0x8a,8,8,false,[5])]
    (by decide +kernel) ⟨d417 lb,d416 lb,trivial⟩

private theorem d337 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x199a583715576745132301 :=
  node lb full 0x199a583715576745132301 0 [(0x38,0,0x199a38583715576745132301),(0x3a,0,0x3a199a583715576745132301),(0x8a,0,0x8a199a583715576745132301)] [] [(0x39,9,9,false,[]),(0x89,9,9,false,[]),(0x9a,0,1,false,[0])]
    (by decide +kernel) ⟨d415 lb,d417 lb,d418 lb,trivial⟩

private theorem d336 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a38583715576745132301 :=
  node lb full 0x9a38583715576745132301 0 [(0x19,0,0x199a38583715576745132301),(0x3a,0,0x3a9a38583715576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d415 lb,d416 lb,trivial⟩

private theorem d335 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3938583715576745132301 :=
  node lb full 0x3938583715576745132301 0 [(0x9a,0,0x9a3938583715576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d414 lb,trivial⟩

private theorem d334 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a9a383715576745132301 :=
  node lb full 0x8a9a383715576745132301 0 [(0x19,0,0x8a199a383715576745132301),(0x58,0x8a,0x5a9a58383715576745132301)] [] [(0x18,0,1,false,[0,1])]
    (by decide +kernel) ⟨d413 lb,d410 lb,trivial⟩

private theorem d333 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a9a383715576745132301 :=
  node lb full 0x5a9a383715576745132301 0 [(0x19,0,0x5a199a383715576745132301),(0x58,0,0x5a9a58383715576745132301)] [] [(0x15,25,25,true,[10]),(0x8a,8,8,false,[3])]
    (by decide +kernel) ⟨d412 lb,d410 lb,trivial⟩

private theorem d332 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x199a383715576745132301 :=
  node lb full 0x199a383715576745132301 0 [(0x58,0,0x199a58383715576745132301),(0x5a,0,0x5a199a383715576745132301),(0x8a,0,0x8a199a383715576745132301)] [] [(0x59,9,9,false,[]),(0x89,9,9,false,[]),(0x9a,0,1,false,[0])]
    (by decide +kernel) ⟨d409 lb,d412 lb,d413 lb,trivial⟩

private theorem d331 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8959383715576745132301 :=
  node lb full 0x8959383715576745132301 0 [(0x8a,0,0x8a8959383715576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d411 lb,trivial⟩

private theorem d330 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a58383715576745132301 :=
  node lb full 0x9a58383715576745132301 0 [(0x19,0,0x199a58383715576745132301),(0x5a,0,0x5a9a58383715576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d409 lb,d410 lb,trivial⟩

private theorem d329 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5958383715576745132301 :=
  node lb full 0x5958383715576745132301 0 [(0x9a,0,0x9a5958383715576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d408 lb,trivial⟩

private theorem d328 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3989353715576745132301 :=
  node lb full 0x3989353715576745132301 0 [(0x9a,0,0x9a3989353715576745132301)] [] [(0x13,24,24,true,[9]),(0x18,8,8,true,[5]),(0x1a,10,10,true,[5,9]),(0x3a,10,10,true,[5,9]),(0x59,8,8,false,[8]),(0x5a,8,8,false,[8])]
    (by decide +kernel) ⟨d407 lb,trivial⟩

private theorem d327 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a38353715576745132301 :=
  node lb full 0x9a38353715576745132301 0 [(0x8a,0,0x8a9a38353715576745132301)] [] [(0x19,9,9,true,[5]),(0x1a,0,1,false,[0,1]),(0x39,8,8,true,[5]),(0x58,8,8,false,[3]),(0x5a,8,8,false,[3])]
    (by decide +kernel) ⟨d406 lb,trivial⟩

private theorem d326 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8938353715576745132301 :=
  node lb full 0x8938353715576745132301 0 [(0x9a,0x897969584734251203,0x488a288a9a78264656341201)] [] [(0x1a,10,10,true,[5,9]),(0x59,8,8,false,[3]),(0x5a,8,8,false,[3])]
    (by decide +kernel) ⟨d360 lb,trivial⟩

private theorem d325 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a5a597989671545132301 :=
  node lb full 0x3a5a597989671545132301 0 [(0x37,0,0x373a5a597989671545132301)] [] [(0x13,22,22,false,[]),(0x17,0,1,false,[0,1])]
    (by decide +kernel) ⟨d405 lb,trivial⟩

private theorem d324 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a3a397989671545132301 :=
  node lb full 0x5a3a397989671545132301 0 [(0x57,0,0x575a3a397989671545132301)] [] [(0x15,22,22,false,[]),(0x17,0,1,false,[0,1])]
    (by decide +kernel) ⟨d404 lb,trivial⟩

private theorem d323 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a166a9a68785614132301 :=
  node lb full 0x4a166a9a68785614132301 0 [(0x38,0,0x4a166a9a3868785614132301),(0x46,0x8a7967574536251303,0x242804488a9a784656341201)] [] []
    (by decide +kernel) ⟨d384 lb,d364 lb,trivial⟩

private theorem d322 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a166a9a68785614132301 :=
  node lb full 0x3a166a9a68785614132301 0 [(0x48,0,0x3a166a9a4868785614132301)] [] [(0x34,16,16,true,[4]),(0x36,16,4,false,[]),(0x46,5,6,false,[5])]
    (by decide +kernel) ⟨d395 lb,trivial⟩

private theorem d321 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a6a166968785614132301 :=
  node lb full 0x4a6a166968785614132301 0 [(0x38,0,0x4a6a16693868785614132301),(0x39,0x8949342705,0x9a6a16694868785614132301),(0x3a,0,0x3a4a6a166968785614132301),(0x49,0,0x494a6a166968785614132301),(0x8a,0,0x8a4a6a166968785614132301),(0x9a,0,0x9a4a6a166968785614132301)] [] []
    (by decide +kernel) ⟨d381 lb,d393 lb,d400 lb,d401 lb,d402 lb,d403 lb,trivial⟩

private theorem d320 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a49166968785614132301 :=
  node lb full 0x9a49166968785614132301 0 [(0x38,0,0x9a4916693868785614132301),(0x46,0,0x9a4649166968785614132301)] [] []
    (by decide +kernel) ⟨d380 lb,d399 lb,trivial⟩

private theorem d319 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a49166968785614132301 :=
  node lb full 0x4a49166968785614132301 0 [(0x38,0,0x4a4916693868785614132301),(0x6a,0,0x6a4649166968785614132301)] [] [(0x39,10,10,false,[4]),(0x89,10,10,false,[4]),(0x9a,10,10,false,[4])]
    (by decide +kernel) ⟨d379 lb,d398 lb,trivial⟩

private theorem d318 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4649166968785614132301 :=
  node lb full 0x4649166968785614132301 0 [(0x38,0,0x464916693868785614132301),(0x39,0,0x463949166968785614132301),(0x6a,0,0x6a4649166968785614132301),(0x89,0x382705,0x463949166968785614132301),(0x9a,0,0x9a4649166968785614132301)] [] [(0x4a,4,4,false,[4])]
    (by decide +kernel) ⟨d378 lb,d397 lb,d398 lb,d397 lb,d399 lb,trivial⟩

private theorem d317 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3949166968785614132301 :=
  node lb full 0x3949166968785614132301 0 [(0x38,0,0x394916693868785614132301),(0x46,0,0x463949166968785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3a,16,16,true,[10]),(0x4a,10,10,false,[4]),(0x6a,10,10,false,[6])]
    (by decide +kernel) ⟨d377 lb,d397 lb,trivial⟩

private theorem d316 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a6a9a4868785614132301 :=
  node lb full 0x3a6a9a4868785614132301 0 [(0x16,0,0x3a166a9a4868785614132301)] [] [(0x34,4,25,false,[1]),(0x36,16,16,false,[]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d395 lb,trivial⟩

private theorem d315 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x166a9a4868785614132301 :=
  node lb full 0x166a9a4868785614132301 0 [(0x3a,0,0x3a166a9a4868785614132301),(0x46,0,0x46166a9a4868785614132301)] [] []
    (by decide +kernel) ⟨d395 lb,d396 lb,trivial⟩

private theorem d314 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a49694868785614132301 :=
  node lb full 0x4a49694868785614132301 0 [(0x16,0,0x4a4916694868785614132301)] [] [(4,21,10,true,[9]),(0x14,21,10,true,[9]),(0x24,21,10,true,[9]),(0x39,21,10,false,[4])]
    (by decide +kernel) ⟨d390 lb,trivial⟩

private theorem d313 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3949694868785614132301 :=
  node lb full 0x3949694868785614132301 0 [(0x16,0x9a89786756352806,0x3a177a597989674514132301)] [] [(0x34,16,16,false,[]),(0x3a,21,10,false,[3]),(0x4a,21,10,false,[4])]
    (by decide +kernel) ⟨d367 lb,trivial⟩

private theorem d312 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3439694868785614132301 :=
  node lb full 0x3439694868785614132301 0 [(0x16,0x9a4934,0x3a166a494868785614132301),(0x3a,0,0x3a3439694868785614132301),(0x4a,0x9a,0x393a6a494868785614132301)] [] []
    (by decide +kernel) ⟨d385 lb,d394 lb,d386 lb,trivial⟩

private theorem d311 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a16694868785614132301 :=
  node lb full 0x6a16694868785614132301 0 [(0x39,0,0x6a3916694868785614132301),(0x49,0,0x6a4916694868785614132301),(0x4a,0,0x4a6a16694868785614132301),(0x9a,0,0x9a6a16694868785614132301)] [] []
    (by decide +kernel) ⟨d388 lb,d391 lb,d392 lb,d393 lb,trivial⟩

private theorem d310 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4916694868785614132301 :=
  node lb full 0x4916694868785614132301 0 [(0x39,0x9a89786756352806,0x3a177a597989674514132301),(0x46,0,0x464916694868785614132301),(0x4a,0,0x4a4916694868785614132301),(0x6a,0,0x6a4916694868785614132301)] [] []
    (by decide +kernel) ⟨d367 lb,d389 lb,d390 lb,d391 lb,trivial⟩

private theorem d309 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3916694868785614132301 :=
  node lb full 0x3916694868785614132301 0 [(0x34,0x9a4934,0x3a166a494868785614132301),(0x3a,0x9a34,0x3a166a494868785614132301),(0x4a,0x9a,0x3a166a494868785614132301),(0x6a,0,0x6a3916694868785614132301)] [] [(0x36,16,4,false,[]),(0x46,21,9,false,[])]
    (by decide +kernel) ⟨d385 lb,d385 lb,d385 lb,d388 lb,trivial⟩

private theorem d308 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a9a494868785614132301 :=
  node lb full 0x3a9a494868785614132301 0 [(0x36,0,0x363a9a494868785614132301)] [] []
    (by decide +kernel) ⟨d387 lb,trivial⟩

private theorem d307 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a6a494868785614132301 :=
  node lb full 0x3a6a494868785614132301 0 [(0x16,0,0x3a166a494868785614132301),(0x39,0,0x393a6a494868785614132301)] [] []
    (by decide +kernel) ⟨d385 lb,d386 lb,trivial⟩

private theorem d306 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x166a494868785614132301 :=
  node lb full 0x166a494868785614132301 0 [(0x3a,0,0x3a166a494868785614132301)] [] [(0x69,21,10,false,[]),(0x6a,4,4,false,[]),(0x9a,4,4,true,[10])]
    (by decide +kernel) ⟨d385 lb,trivial⟩

private theorem d305 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3969494868785614132301 :=
  node lb full 0x3969494868785614132301 0 [] [] [(0x36,16,16,false,[]),(0x3a,21,10,false,[3]),(0x6a,5,6,false,[5,6])]
    (by decide +kernel) trivial

private theorem d304 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a6a9a3868785614132301 :=
  node lb full 0x4a6a9a3868785614132301 0 [(0x16,0,0x4a166a9a3868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d384 lb,trivial⟩

private theorem d303 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x166a9a3868785614132301 :=
  node lb full 0x166a9a3868785614132301 0 [(0x4a,0,0x4a166a9a3868785614132301)] [] [(0x34,16,16,true,[4]),(0x36,16,4,false,[]),(0x46,5,6,false,[5])]
    (by decide +kernel) ⟨d384 lb,trivial⟩

private theorem d302 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x363a9a3868785614132301 :=
  node lb full 0x363a9a3868785614132301 0 [(0x46,0,0x46363a9a3868785614132301)] [] [(0x13,4,4,true,[10]),(0x34,5,6,false,[3,5]),(0x4a,4,4,false,[1])]
    (by decide +kernel) ⟨d383 lb,trivial⟩

private theorem d301 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x343a9a3868785614132301 :=
  node lb full 0x343a9a3868785614132301 0 [(0x46,0,0x9a3938784736465614132301)] [] [(0x36,9,10,false,[3,9]),(0x4a,4,4,false,[1])]
    (by decide +kernel) ⟨d369 lb,trivial⟩

private theorem d300 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a49693868785614132301 :=
  node lb full 0x9a49693868785614132301 0 [(0x16,0,0x9a4916693868785614132301)] [] [(0x34,4,21,false,[1])]
    (by decide +kernel) ⟨d380 lb,trivial⟩

private theorem d299 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a49693868785614132301 :=
  node lb full 0x4a49693868785614132301 0 [(0x16,0,0x4a4916693868785614132301),(0x3a,0,0x3a4a49693868785614132301)] [] [(0x39,10,10,false,[4]),(0x9a,10,10,false,[4])]
    (by decide +kernel) ⟨d379 lb,d382 lb,trivial⟩

private theorem d298 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3949693868785614132301 :=
  node lb full 0x3949693868785614132301 0 [(0x16,0,0x394916693868785614132301)] [] [(0x34,4,21,false,[1]),(0x3a,10,10,false,[3]),(0x4a,10,10,false,[4])]
    (by decide +kernel) ⟨d377 lb,trivial⟩

private theorem d297 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a16693868785614132301 :=
  node lb full 0x6a16693868785614132301 0 [(0x49,0x46,0x4a4916693868785614132301),(0x4a,0,0x4a6a16693868785614132301),(0x9a,0x492705,0x4a6a16693868785614132301)] [] [(0x34,16,16,true,[4]),(0x39,21,21,true,[9]),(0x3a,4,21,true,[10])]
    (by decide +kernel) ⟨d379 lb,d381 lb,d381 lb,trivial⟩

private theorem d296 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4916693868785614132301 :=
  node lb full 0x4916693868785614132301 0 [(0x39,0,0x394916693868785614132301),(0x3a,0x9a,0x4a166a393868785614132301),(0x46,0,0x464916693868785614132301),(0x4a,0,0x4a4916693868785614132301),(0x6a,0x46,0x4a4916693868785614132301),(0x9a,0,0x9a4916693868785614132301)] [] [(0x34,4,21,false,[]),(0x36,16,4,false,[])]
    (by decide +kernel) ⟨d377 lb,d376 lb,d378 lb,d379 lb,d379 lb,d380 lb,trivial⟩

private theorem d295 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a9a463868785614132301 :=
  node lb full 0x6a9a463868785614132301 0 [(0x36,0x8a6a,0x9a3938784736465614132301)] [] [(0x34,16,16,false,[]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d369 lb,trivial⟩

private theorem d294 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a9a463868785614132301 :=
  node lb full 0x3a9a463868785614132301 0 [(0x36,0,0x9a3938784736465614132301)] [] [(0x34,5,6,false,[3,5]),(0x6a,4,4,false,[1])]
    (by decide +kernel) ⟨d369 lb,trivial⟩

private theorem d293 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a6a393868785614132301 :=
  node lb full 0x4a6a393868785614132301 0 [(0x16,0,0x4a166a393868785614132301)] [] [(0x49,16,21,true,[9]),(0x9a,9,9,false,[3])]
    (by decide +kernel) ⟨d376 lb,trivial⟩

private theorem d292 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x166a393868785614132301 :=
  node lb full 0x166a393868785614132301 0 [(0x4a,0,0x4a166a393868785614132301)] [] [(0x46,10,10,false,[]),(0x49,16,16,true,[9]),(0x69,16,4,false,[]),(0x6a,4,4,false,[]),(0x9a,4,4,true,[10])]
    (by decide +kernel) ⟨d376 lb,trivial⟩

private theorem d291 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6946393868785614132301 :=
  node lb full 0x6946393868785614132301 0 [(0x6a,0,0x6a6946393868785614132301)] [] [(0x46,16,16,false,[]),(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d375 lb,trivial⟩

private theorem d290 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x38488a9a78465614132301 :=
  node lb full 0x38488a9a78465614132301 0 [(4,0,0x3804488a9a78465614132301),(0x14,0,0x3814488a9a78465614132301),(0x24,2,0x3804488a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x36,7,8,false,[4,7]),(0x6a,7,8,false,[4,7])]
    (by decide +kernel) ⟨d373 lb,d374 lb,d373 lb,trivial⟩

private theorem d289 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x14488a9a78465614132301 :=
  node lb full 0x14488a9a78465614132301 0 [(0x38,0,0x3814488a9a78465614132301),(0x3a,0,0x14483a8a9a78465614132301)] [] [(0x36,7,8,false,[7]),(0x48,4,4,false,[]),(0x68,7,8,false,[7]),(0x6a,7,8,false,[7])]
    (by decide +kernel) ⟨d374 lb,d372 lb,trivial⟩

private theorem d288 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4488a9a78465614132301 :=
  node lb full 0x4488a9a78465614132301 1 [(0x38,0,0x3804488a9a78465614132301),(0x3a,0,0x4483a8a9a78465614132301)] [] [(0x36,7,8,false,[7]),(0x48,0,0,false,[]),(0x68,7,8,false,[7]),(0x6a,7,8,false,[7])]
    (by decide +kernel) ⟨d373 lb,d371 lb,trivial⟩

private theorem d287 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x483a8a9a78465614132301 :=
  node lb full 0x483a8a9a78465614132301 0 [(4,0,0x4483a8a9a78465614132301),(0x14,0,0x14483a8a9a78465614132301),(0x24,2,0x4483a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x36,7,8,false,[4,7]),(0x38,21,21,true,[6,8]),(0x68,7,8,false,[4,7])]
    (by decide +kernel) ⟨d371 lb,d372 lb,d371 lb,trivial⟩

private theorem d286 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a6a9a6878465614132301 :=
  node lb full 0x3a6a9a6878465614132301 0 [] [] [(0x34,4,23,false,[1]),(0x36,16,16,false,[]),(0x46,7,8,false,[4,7])]
    (by decide +kernel) trivial

private theorem d285 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a9a696878465614132301 :=
  node lb full 0x3a9a696878465614132301 0 [] [] [(0x34,4,23,false,[1])]
    (by decide +kernel) trivial

private theorem d284 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3949696878465614132301 :=
  node lb full 0x3949696878465614132301 0 [] [] [(0x34,16,16,false,[]),(0x3a,21,10,false,[3]),(0x4a,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d283 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a39696878465614132301 :=
  node lb full 0x3a39696878465614132301 0 [(0x4a,0x89695949,0x9a3938784736465614132301)] [] []
    (by decide +kernel) ⟨d369 lb,trivial⟩

private theorem d282 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a7a798947465614132301 :=
  node lb full 0x3a7a798947465614132301 0 [] [] [(0x17,21,10,true,[6,9]),(0x36,8,9,false,[7,8]),(0x69,8,9,false,[7,8])]
    (by decide +kernel) trivial

private theorem d281 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a39798947465614132301 :=
  node lb full 0x7a39798947465614132301 0 [] [] [(0x17,21,10,true,[6]),(0x36,8,9,false,[7,8]),(0x3a,21,21,true,[6,10]),(0x6a,8,9,false,[7,8])]
    (by decide +kernel) trivial

private theorem d280 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a39798947465614132301 :=
  node lb full 0x3a39798947465614132301 0 [] [] [(0x6a,0,18,false,[0]),(0x7a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d279 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a6a698947465614132301 :=
  node lb full 0x3a6a698947465614132301 0 [(0x37,0x8a7a695949,0x9a3938784736465614132301)] [] []
    (by decide +kernel) ⟨d369 lb,trivial⟩

private theorem d278 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3767698947465614132301 :=
  node lb full 0x3767698947465614132301 0 [] [] [(0x36,16,16,false,[]),(0x3a,21,10,false,[3]),(0x6a,8,9,false,[6,8])]
    (by decide +kernel) trivial

private theorem d277 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a9a387847465614132301 :=
  node lb full 0x6a9a387847465614132301 0 [(0x36,0x8a6a,0x9a3938784736465614132301)] [] []
    (by decide +kernel) ⟨d369 lb,trivial⟩

private theorem d276 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a9a387847465614132301 :=
  node lb full 0x3a9a387847465614132301 0 [(0x36,0,0x9a3938784736465614132301)] [] [(0x6a,4,4,false,[1])]
    (by decide +kernel) ⟨d369 lb,trivial⟩

private theorem d275 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6939387847465614132301 :=
  node lb full 0x6939387847465614132301 0 [(0x6a,0,0x6a6939387847465614132301)] [] []
    (by decide +kernel) ⟨d370 lb,trivial⟩

private theorem d274 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a8a9a7836465614132301 :=
  node lb full 0x3a8a9a7836465614132301 0 [] [] [(0x34,4,23,false,[1]),(0x38,16,18,false,[]),(0x48,7,8,false,[4,7])]
    (by decide +kernel) trivial

private theorem d273 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3979894736465614132301 :=
  node lb full 0x3979894736465614132301 0 [] [] [(0x37,16,18,false,[]),(0x3a,21,10,false,[3]),(0x7a,8,9,false,[7,8])]
    (by decide +kernel) trivial

private theorem d272 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a38784736465614132301 :=
  node lb full 0x9a38784736465614132301 0 [(0x3a,0,0x9a3938784736465614132301)] [] []
    (by decide +kernel) ⟨d369 lb,trivial⟩

private theorem d271 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3938784736465614132301 :=
  node lb full 0x3938784736465614132301 0 [(0x9a,0,0x9a3938784736465614132301)] [] []
    (by decide +kernel) ⟨d369 lb,trivial⟩

private theorem d270 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a177a7989674514132301 :=
  node lb full 0x5a177a7989674514132301 0 [(0x39,0,0x5a177a397989674514132301),(0x57,0,0x575a177a7989674514132301)] [] []
    (by decide +kernel) ⟨d366 lb,d368 lb,trivial⟩

private theorem d269 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a177a7989674514132301 :=
  node lb full 0x3a177a7989674514132301 0 [(0x59,0,0x3a177a597989674514132301)] [] [(0x37,16,4,false,[])]
    (by decide +kernel) ⟨d367 lb,trivial⟩

private theorem d268 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a7a597989674514132301 :=
  node lb full 0x3a7a597989674514132301 0 [(0x17,0,0x3a177a597989674514132301)] [] [(0x35,20,10,false,[7])]
    (by decide +kernel) ⟨d367 lb,trivial⟩

private theorem d267 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x177a597989674514132301 :=
  node lb full 0x177a597989674514132301 0 [(0x3a,0,0x3a177a597989674514132301)] [] [(0x57,20,10,true,[7]),(0x5a,22,22,true,[10]),(0x7a,4,4,false,[])]
    (by decide +kernel) ⟨d367 lb,trivial⟩

private theorem d266 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a5a597989674514132301 :=
  node lb full 0x3a5a597989674514132301 0 [] [] [(0x37,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d265 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a7a397989674514132301 :=
  node lb full 0x5a7a397989674514132301 0 [(0x17,0,0x5a177a397989674514132301)] [] [(0x35,16,10,false,[7])]
    (by decide +kernel) ⟨d366 lb,trivial⟩

private theorem d264 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x177a397989674514132301 :=
  node lb full 0x177a397989674514132301 0 [(0x5a,0,0x5a177a397989674514132301)] [] [(0x37,16,4,false,[]),(0x3a,22,22,true,[10]),(0x7a,4,4,false,[])]
    (by decide +kernel) ⟨d366 lb,trivial⟩

private theorem d263 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a3a397989674514132301 :=
  node lb full 0x5a3a397989674514132301 0 [] [] [(0x57,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d262 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x686a488a9a784656341201 :=
  node lb full 0x686a488a9a784656341201 0 [(0x26,0,0x28482a8a9a78264656341201)] [] [(4,0,0,true,[8]),(0x14,2,2,true,[8]),(0x28,0,0,false,[0])]
    (by decide +kernel) ⟨d362 lb,trivial⟩

private theorem d261 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a28488a9a784656341201 :=
  node lb full 0x6a28488a9a784656341201 0 [(4,0,0x6a2804488a9a784656341201),(0x14,1,0x6a2804488a9a784656341201),(0x26,0x68,0x28482a8a9a78264656341201)] [] [(0x24,16,16,false,[])]
    (by decide +kernel) ⟨d365 lb,d365 lb,d362 lb,trivial⟩

private theorem d260 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a04488a9a784656341201 :=
  node lb full 0x6a04488a9a784656341201 1 [(0x26,0,0x4482a8a9a78264656341201),(0x28,0,0x6a2804488a9a784656341201)] [] [(0x46,0,0,false,[]),(0x48,0,0,false,[]),(0x68,0,0,true,[8])]
    (by decide +kernel) ⟨d361 lb,d365 lb,trivial⟩

private theorem d259 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2804488a9a784656341201 :=
  node lb full 0x2804488a9a784656341201 1 [(0x24,0,0x242804488a9a784656341201),(0x6a,0,0x6a2804488a9a784656341201)] [] []
    (by decide +kernel) ⟨d364 lb,d365 lb,trivial⟩

private theorem d258 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a2a9a2848784656341201 :=
  node lb full 0x6a2a9a2848784656341201 0 [] [] [(0x24,3,4,false,[2,3]),(0x26,19,19,false,[]),(0x46,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d257 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a69292848784656341201 :=
  node lb full 0x6a69292848784656341201 0 [] [] [(0x4a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d256 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a2a297989474656341201 :=
  node lb full 0x6a2a297989474656341201 0 [] [] [(0x67,16,7,false,[4])]
    (by decide +kernel) trivial

private theorem d255 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a2a9a2878474656341201 :=
  node lb full 0x6a2a9a2878474656341201 0 [] [] [(0x26,19,19,false,[])]
    (by decide +kernel) trivial

private theorem d254 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a69292878474656341201 :=
  node lb full 0x6a69292878474656341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d253 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4488a9a78264656341201 :=
  node lb full 0x4488a9a78264656341201 1 [(0x24,0,0x2404488a9a78264656341201),(0x2a,0,0x4482a8a9a78264656341201)] [] [(0x28,0,0,true,[8]),(0x48,0,0,false,[])]
    (by decide +kernel) ⟨d363 lb,d361 lb,trivial⟩

private theorem d252 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x482a8a9a78264656341201 :=
  node lb full 0x482a8a9a78264656341201 0 [(4,0,0x4482a8a9a78264656341201),(0x14,1,0x4482a8a9a78264656341201),(0x28,0,0x28482a8a9a78264656341201)] [] [(0x24,16,16,false,[])]
    (by decide +kernel) ⟨d361 lb,d361 lb,d362 lb,trivial⟩

private theorem d251 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a288a9a78264656341201 :=
  node lb full 0x8a288a9a78264656341201 0 [(0x48,0,0x488a288a9a78264656341201)] [] [(0x24,7,8,false,[2,7])]
    (by decide +kernel) ⟨d360 lb,trivial⟩

private theorem d250 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a9a242878264656341201 :=
  node lb full 0x4a9a242878264656341201 0 [] [] [(0x24,25,25,true,[10]),(0x29,16,9,true,[8]),(0x8a,0,0,false,[0])]
    (by decide +kernel) trivial

private theorem d249 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2a7a798947264656341201 :=
  node lb full 0x2a7a798947264656341201 0 [] [] [(0x9a,3,21,false,[3])]
    (by decide +kernel) trivial

private theorem d248 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a29798947264656341201 :=
  node lb full 0x7a29798947264656341201 0 [(0x2a,0,0x2a7a29798947264656341201)] [] []
    (by decide +kernel) ⟨d359 lb,trivial⟩

private theorem d247 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2a29798947264656341201 :=
  node lb full 0x2a29798947264656341201 0 [] [] [(0x7a,16,7,false,[4])]
    (by decide +kernel) trivial

private theorem d246 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a2a298947264656341201 :=
  node lb full 0x7a2a298947264656341201 0 [] [] [(0x24,16,7,true,[9]),(0x9a,0,0,false,[0])]
    (by decide +kernel) trivial

private theorem d245 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a79498927264656341201 :=
  node lb full 0x7a79498927264656341201 0 [] [] [(0x4a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d244 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a8a9a4827264656341201 :=
  node lb full 0x7a8a9a4827264656341201 0 [] [] [(0x78,16,19,false,[])]
    (by decide +kernel) trivial

private theorem d243 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a79894827264656341201 :=
  node lb full 0x7a79894827264656341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d242 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x575a2a2979896745341201 :=
  node lb full 0x575a2a2979896745341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d241 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a398937576745132301 :=
  node lb full 0x3a398937576745132301 0 [(0x15,0,0x3a39893715576745132301),(0x1a,0x9a8978675645,0x343a9a3868785614132301),(0x5a,0x9a8978675645271605,0x343a9a3868785614132301)] [] [(0x9a,10,10,false,[3])]
    (by decide +kernel) ⟨d344 lb,d301 lb,d301 lb,trivial⟩

private theorem d240 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x13398937576745132301 :=
  node lb full 0x13398937576745132301 0 [(0x35,0,0x3513398937576745132301),(0x3a,0x9a897867564513,0x343a9a3868785614132301),(0x5a,0x9a897867564536271305,0x363a9a3868785614132301)] [] [(0x15,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x9a,0,18,false,[0])]
    (by decide +kernel) ⟨d358 lb,d301 lb,d302 lb,trivial⟩

private theorem d239 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a9a3837576745132301 :=
  node lb full 0x8a9a3837576745132301 0 [(0x15,0,0x8a9a383715576745132301),(0x18,0,0x188a9a3837576745132301),(0x58,0x261504,0x188a9a3837576745132301)] [] []
    (by decide +kernel) ⟨d334 lb,d357 lb,d357 lb,trivial⟩

private theorem d238 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a598915576745132301 :=
  node lb full 0x9a598915576745132301 0 [(0x18,0,0x9a59188915576745132301),(0x37,0,0x9a59893715576745132301)] [] [(0x15,24,24,false,[])]
    (by decide +kernel) ⟨d353 lb,d348 lb,trivial⟩

private theorem d237 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a598915576745132301 :=
  node lb full 0x5a598915576745132301 0 [(0x18,0,0x5a59188915576745132301),(0x37,0,0x5a59893715576745132301),(0x3a,0,0x3a5a598915576745132301),(0x7a,0x372604,0x3a5a598915576745132301)] [] [(0x15,10,10,true,[9]),(0x1a,24,24,true,[9]),(0x39,10,10,false,[5]),(0x79,10,10,false,[5]),(0x9a,10,10,false,[5])]
    (by decide +kernel) ⟨d352 lb,d347 lb,d356 lb,d356 lb,trivial⟩

private theorem d236 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39598915576745132301 :=
  node lb full 0x39598915576745132301 0 [(0x18,0,0x3959188915576745132301),(0x37,0,0x3959893715576745132301)] [] [(0x15,24,24,false,[]),(0x1a,24,24,false,[1]),(0x35,16,16,false,[]),(0x3a,16,16,true,[10]),(0x5a,10,10,false,[5])]
    (by decide +kernel) ⟨d351 lb,d346 lb,trivial⟩

private theorem d235 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a188915576745132301 :=
  node lb full 0x8a188915576745132301 0 [(0x37,0,0x8a18893715576745132301),(0x59,0x78675645,0x4a49166968785614132301),(0x5a,0,0x5a8a188915576745132301),(0x9a,0,0x9a8a188915576745132301)] [] []
    (by decide +kernel) ⟨d342 lb,d319 lb,d354 lb,d355 lb,trivial⟩

private theorem d234 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x59188915576745132301 :=
  node lb full 0x59188915576745132301 0 [(0x37,0,0x5918893715576745132301),(0x39,0,0x3959188915576745132301),(0x58,0x786745,0x4649166968785614132301),(0x5a,0,0x5a59188915576745132301),(0x79,0x372604,0x3959188915576745132301),(0x8a,0x78675645,0x4a49166968785614132301),(0x9a,0,0x9a59188915576745132301)] [] []
    (by decide +kernel) ⟨d341 lb,d351 lb,d318 lb,d352 lb,d351 lb,d319 lb,d353 lb,trivial⟩

private theorem d233 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a9a5815576745132301 :=
  node lb full 0x8a9a5815576745132301 0 [(0x19,0,0x8a199a5815576745132301),(0x37,0,0x8a9a583715576745132301)] [] [(0x18,0,1,false,[0,1])]
    (by decide +kernel) ⟨d350 lb,d339 lb,trivial⟩

private theorem d232 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x199a5815576745132301 :=
  node lb full 0x199a5815576745132301 0 [(0x37,0,0x199a583715576745132301),(0x38,0,0x199a385815576745132301),(0x78,0x372604,0x199a385815576745132301),(0x8a,0,0x8a199a5815576745132301)] [] [(0x89,9,9,false,[]),(0x9a,0,1,false,[0])]
    (by decide +kernel) ⟨d337 lb,d349 lb,d349 lb,d350 lb,trivial⟩

private theorem d231 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a385815576745132301 :=
  node lb full 0x9a385815576745132301 0 [(0x19,0,0x199a385815576745132301),(0x37,0,0x9a38583715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x3a,16,16,true,[10])]
    (by decide +kernel) ⟨d349 lb,d336 lb,trivial⟩

private theorem d230 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x59893715576745132301 :=
  node lb full 0x59893715576745132301 0 [(0x18,0,0x5918893715576745132301),(0x35,0,0x3559893715576745132301),(0x39,0,0x3959893715576745132301),(0x3a,0x9a89,0x5a9a383715576745132301),(0x5a,0,0x5a59893715576745132301),(0x9a,0,0x9a59893715576745132301)] [] [(0x15,24,24,true,[9]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d341 lb,d345 lb,d346 lb,d333 lb,d347 lb,d348 lb,trivial⟩

private theorem d229 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39893715576745132301 :=
  node lb full 0x39893715576745132301 0 [(0x18,0,0x3918893715576745132301),(0x35,0,0x3539893715576745132301),(0x3a,0,0x3a39893715576745132301),(0x5a,0x9a89,0x3a9a583715576745132301)] [] [(0x13,24,24,true,[9]),(0x1a,0,1,false,[0,1]),(0x59,0,18,false,[0]),(0x9a,0,18,false,[0])]
    (by decide +kernel) ⟨d340 lb,d343 lb,d344 lb,d338 lb,trivial⟩

private theorem d228 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x18893715576745132301 :=
  node lb full 0x18893715576745132301 0 [(0x39,0,0x3918893715576745132301),(0x3a,0x9a89,0x199a383715576745132301),(0x59,0,0x5918893715576745132301),(0x5a,0x9a89,0x199a583715576745132301),(0x8a,0,0x8a18893715576745132301),(0x9a,0x8a7a69584736251303,0x6a04488a9a784656341201)] [] [(0x35,8,8,true,[5]),(0x38,8,8,false,[]),(0x58,8,8,false,[]),(0x89,0,1,false,[0])]
    (by decide +kernel) ⟨d340 lb,d332 lb,d341 lb,d337 lb,d342 lb,d260 lb,trivial⟩

private theorem d227 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a583715576745132301 :=
  node lb full 0x9a583715576745132301 0 [(0x19,0,0x199a583715576745132301),(0x38,0,0x9a38583715576745132301),(0x3a,0,0x3a9a583715576745132301),(0x8a,0,0x8a9a583715576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d337 lb,d336 lb,d338 lb,d339 lb,trivial⟩

private theorem d226 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x38583715576745132301 :=
  node lb full 0x38583715576745132301 0 [(0x39,0,0x3938583715576745132301),(0x3a,0x9a,0x3938583715576745132301),(0x9a,0,0x9a38583715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d335 lb,d335 lb,d336 lb,trivial⟩

private theorem d225 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a383715576745132301 :=
  node lb full 0x9a383715576745132301 0 [(0x19,0,0x199a383715576745132301),(0x58,0,0x9a58383715576745132301),(0x5a,0,0x5a9a383715576745132301),(0x8a,0,0x8a9a383715576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d332 lb,d330 lb,d333 lb,d334 lb,trivial⟩

private theorem d224 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x59383715576745132301 :=
  node lb full 0x59383715576745132301 0 [(0x89,0,0x8959383715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x8a,16,20,true,[10]),(0x9a,16,18,true,[10])]
    (by decide +kernel) ⟨d331 lb,trivial⟩

private theorem d223 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x58383715576745132301 :=
  node lb full 0x58383715576745132301 0 [(0x59,0,0x5958383715576745132301),(0x5a,0x9a,0x5958383715576745132301),(0x9a,0,0x9a58383715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d329 lb,d329 lb,d330 lb,trivial⟩

private theorem d222 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x89353715576745132301 :=
  node lb full 0x89353715576745132301 0 [(0x39,0,0x3989353715576745132301),(0x3a,0x9a89,0x9a38353715576745132301),(0x9a,0x9a897a69584736251403,0x686a488a9a784656341201)] [] [(0x18,8,8,true,[5]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x59,8,8,false,[8]),(0x5a,8,8,false,[8])]
    (by decide +kernel) ⟨d328 lb,d327 lb,d262 lb,trivial⟩

private theorem d221 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x58353715576745132301 :=
  node lb full 0x58353715576745132301 0 [] [] [(0x19,9,9,false,[1]),(0x1a,10,10,false,[1]),(0x39,9,9,false,[3]),(0x3a,10,10,false,[3]),(0x9a,9,9,false,[9])]
    (by decide +kernel) trivial

private theorem d220 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x38353715576745132301 :=
  node lb full 0x38353715576745132301 0 [(0x89,0,0x8938353715576745132301),(0x8a,0x9a,0x8938353715576745132301),(0x9a,0,0x9a38353715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x58,8,8,false,[3]),(0x59,8,8,false,[3]),(0x5a,8,8,false,[3])]
    (by decide +kernel) ⟨d326 lb,d326 lb,d327 lb,trivial⟩

private theorem d219 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a597989671545132301 :=
  node lb full 0x5a597989671545132301 0 [(0x3a,0,0x3a5a597989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1a,20,20,true,[10]),(0x7a,20,20,false,[])]
    (by decide +kernel) ⟨d325 lb,trivial⟩

private theorem d218 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a397989671545132301 :=
  node lb full 0x3a397989671545132301 0 [(0x5a,0,0x5a3a397989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1a,16,16,true,[10]),(0x7a,16,16,false,[])]
    (by decide +kernel) ⟨d324 lb,trivial⟩

private theorem d217 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a6a9a68785614132301 :=
  node lb full 0x4a6a9a68785614132301 0 [(0x16,0,0x4a166a9a68785614132301),(0x38,0,0x4a6a9a3868785614132301)] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d323 lb,d304 lb,trivial⟩

private theorem d216 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a6a9a68785614132301 :=
  node lb full 0x3a6a9a68785614132301 0 [(0x16,0,0x3a166a9a68785614132301),(0x48,0,0x3a6a9a4868785614132301)] [] [(0x34,16,16,true,[4]),(0x36,16,16,false,[]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d322 lb,d316 lb,trivial⟩

private theorem d215 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x166a9a68785614132301 :=
  node lb full 0x166a9a68785614132301 0 [(0x38,0,0x166a9a3868785614132301),(0x3a,0,0x3a166a9a68785614132301),(0x48,0,0x166a9a4868785614132301),(0x4a,0,0x4a166a9a68785614132301)] [] [(0x46,5,6,false,[5])]
    (by decide +kernel) ⟨d303 lb,d322 lb,d315 lb,d323 lb,trivial⟩

private theorem d214 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a496968785614132301 :=
  node lb full 0x9a496968785614132301 0 [(0x16,0,0x9a49166968785614132301),(0x38,0,0x9a49693868785614132301)] [] []
    (by decide +kernel) ⟨d320 lb,d300 lb,trivial⟩

private theorem d213 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a496968785614132301 :=
  node lb full 0x4a496968785614132301 0 [(0x16,0,0x4a49166968785614132301),(0x38,0,0x4a49693868785614132301)] [] [(0x39,10,10,false,[4]),(0x89,10,10,false,[4]),(0x9a,10,10,false,[4])]
    (by decide +kernel) ⟨d319 lb,d299 lb,trivial⟩

private theorem d212 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39496968785614132301 :=
  node lb full 0x39496968785614132301 0 [(0x16,0,0x3949166968785614132301),(0x38,0,0x3949693868785614132301)] [] [(0x34,16,16,false,[]),(0x3a,16,16,true,[10]),(0x4a,10,10,false,[4])]
    (by decide +kernel) ⟨d317 lb,d298 lb,trivial⟩

private theorem d211 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a166968785614132301 :=
  node lb full 0x6a166968785614132301 0 [(0x38,0,0x6a16693868785614132301),(0x39,0x8949342705,0x6a16694868785614132301),(0x48,0,0x6a16694868785614132301),(0x49,0x46,0x4a49166968785614132301),(0x4a,0,0x4a6a166968785614132301),(0x9a,0x49382705,0x4a6a166968785614132301)] [] []
    (by decide +kernel) ⟨d297 lb,d311 lb,d311 lb,d319 lb,d321 lb,d321 lb,trivial⟩

private theorem d210 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x49166968785614132301 :=
  node lb full 0x49166968785614132301 0 [(0x38,0,0x4916693868785614132301),(0x39,0,0x3949166968785614132301),(0x46,0,0x4649166968785614132301),(0x4a,0,0x4a49166968785614132301),(0x6a,0x46,0x4a49166968785614132301),(0x89,0x382705,0x3949166968785614132301),(0x9a,0,0x9a49166968785614132301)] [] []
    (by decide +kernel) ⟨d296 lb,d317 lb,d318 lb,d319 lb,d319 lb,d317 lb,d320 lb,trivial⟩

private theorem d209 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a9a4868785614132301 :=
  node lb full 0x6a9a4868785614132301 0 [(0x16,0,0x166a9a4868785614132301),(0x3a,0,0x3a6a9a4868785614132301)] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d315 lb,d316 lb,trivial⟩

private theorem d208 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x49694868785614132301 :=
  node lb full 0x49694868785614132301 0 [(0x16,0,0x4916694868785614132301),(0x39,0,0x3949694868785614132301),(0x4a,0,0x4a49694868785614132301)] [] []
    (by decide +kernel) ⟨d310 lb,d313 lb,d314 lb,trivial⟩

private theorem d207 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39694868785614132301 :=
  node lb full 0x39694868785614132301 0 [(0x16,0,0x3916694868785614132301),(0x34,0,0x3439694868785614132301),(0x3a,0x9a34271605,0x3a6a494868785614132301),(0x4a,0x9a,0x3a6a494868785614132301)] [] []
    (by decide +kernel) ⟨d309 lb,d312 lb,d307 lb,d307 lb,trivial⟩

private theorem d206 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x16694868785614132301 :=
  node lb full 0x16694868785614132301 0 [(0x39,0,0x3916694868785614132301),(0x49,0,0x4916694868785614132301),(0x4a,0x9a,0x166a494868785614132301),(0x6a,0,0x6a16694868785614132301),(0x9a,0x8a78675649392806,0x3a177a7989674514132301)] [] [(0x46,21,9,false,[]),(0x69,4,4,false,[])]
    (by decide +kernel) ⟨d309 lb,d310 lb,d306 lb,d311 lb,d269 lb,trivial⟩

private theorem d205 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a494868785614132301 :=
  node lb full 0x9a494868785614132301 0 [(0x3a,0,0x3a9a494868785614132301)] [] []
    (by decide +kernel) ⟨d308 lb,trivial⟩

private theorem d204 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a494868785614132301 :=
  node lb full 0x6a494868785614132301 0 [(0x16,0,0x166a494868785614132301),(0x3a,0,0x3a6a494868785614132301)] [] [(0x9a,21,21,true,[10])]
    (by decide +kernel) ⟨d306 lb,d307 lb,trivial⟩

private theorem d203 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x69494868785614132301 :=
  node lb full 0x69494868785614132301 0 [(0x39,0,0x3969494868785614132301)] [] [(0x6a,5,6,false,[5,6])]
    (by decide +kernel) ⟨d305 lb,trivial⟩

private theorem d202 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a9a4668785614132301 :=
  node lb full 0x6a9a4668785614132301 0 [(0x38,0,0x6a9a463868785614132301)] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d295 lb,trivial⟩

private theorem d201 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a9a3868785614132301 :=
  node lb full 0x6a9a3868785614132301 0 [(0x16,0,0x166a9a3868785614132301),(0x4a,0,0x4a6a9a3868785614132301)] [] [(0x34,16,16,true,[4]),(0x36,16,16,false,[]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d303 lb,d304 lb,trivial⟩

private theorem d200 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a9a3868785614132301 :=
  node lb full 0x3a9a3868785614132301 0 [(0x34,0,0x343a9a3868785614132301),(0x36,0,0x363a9a3868785614132301),(0x46,0,0x3a9a463868785614132301)] [] [(0x4a,4,4,false,[1])]
    (by decide +kernel) ⟨d301 lb,d302 lb,d294 lb,trivial⟩

private theorem d199 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x49693868785614132301 :=
  node lb full 0x49693868785614132301 0 [(0x16,0,0x4916693868785614132301),(0x39,0,0x3949693868785614132301),(0x3a,0x9a,0x4a6a393868785614132301),(0x4a,0,0x4a49693868785614132301),(0x9a,0,0x9a49693868785614132301)] [] [(0x34,4,21,false,[1])]
    (by decide +kernel) ⟨d296 lb,d298 lb,d293 lb,d299 lb,d300 lb,trivial⟩

private theorem d198 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x16693868785614132301 :=
  node lb full 0x16693868785614132301 0 [(0x3a,0x9a,0x166a393868785614132301),(0x49,0,0x4916693868785614132301),(0x4a,0x9a89786756,0x177a397989674514132301),(0x6a,0,0x6a16693868785614132301),(0x9a,0x9a897867564a2806,0x177a397989674514132301)] [] [(0x34,16,16,true,[4]),(0x36,16,4,false,[]),(0x39,21,21,true,[9]),(0x46,9,9,false,[]),(0x69,4,4,false,[])]
    (by decide +kernel) ⟨d292 lb,d296 lb,d264 lb,d297 lb,d264 lb,trivial⟩

private theorem d197 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a463868785614132301 :=
  node lb full 0x9a463868785614132301 0 [(0x36,0,0x9a38784736465614132301),(0x3a,0,0x3a9a463868785614132301),(0x6a,0,0x6a9a463868785614132301)] [] [(0x34,16,16,false,[]),(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d272 lb,d294 lb,d295 lb,trivial⟩

private theorem d196 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a393868785614132301 :=
  node lb full 0x6a393868785614132301 0 [(0x16,0,0x166a393868785614132301),(0x4a,0,0x4a6a393868785614132301)] [] [(0x49,16,16,true,[9]),(0x9a,21,21,true,[10])]
    (by decide +kernel) ⟨d292 lb,d293 lb,trivial⟩

private theorem d195 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x46393868785614132301 :=
  node lb full 0x46393868785614132301 0 [(0x69,0,0x6946393868785614132301)] [] [(0x49,16,16,false,[]),(0x4a,5,6,false,[4,5]),(0x9a,16,21,true,[10])]
    (by decide +kernel) ⟨d291 lb,trivial⟩

private theorem d194 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a8a9a78465614132301 :=
  node lb full 0x6a8a9a78465614132301 0 [(0x36,0,0x3a8a9a7836465614132301)] [] [(0x46,21,21,true,[6]),(0x48,7,8,false,[4,7]),(0x68,20,20,false,[])]
    (by decide +kernel) ⟨d274 lb,trivial⟩

private theorem d193 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x488a9a78465614132301 :=
  node lb full 0x488a9a78465614132301 0 [(4,0,0x4488a9a78465614132301),(0x14,0,0x14488a9a78465614132301),(0x24,2,0x4488a9a78465614132301),(0x38,0,0x38488a9a78465614132301),(0x3a,0,0x483a8a9a78465614132301)] [] [(0x36,7,8,false,[4,7]),(0x68,7,8,false,[4,7]),(0x6a,7,8,false,[4,7])]
    (by decide +kernel) ⟨d288 lb,d289 lb,d288 lb,d290 lb,d287 lb,trivial⟩

private theorem d192 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a8a9a78465614132301 :=
  node lb full 0x3a8a9a78465614132301 0 [(0x36,0,0x3a8a9a7836465614132301),(0x48,0,0x483a8a9a78465614132301),(0x68,0,0x3a6a9a6878465614132301)] [] [(0x34,4,23,false,[1]),(0x38,16,16,false,[])]
    (by decide +kernel) ⟨d274 lb,d287 lb,d286 lb,trivial⟩

private theorem d191 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a9a6878465614132301 :=
  node lb full 0x6a9a6878465614132301 0 [(0x3a,0,0x3a6a9a6878465614132301)] [] [(0x46,7,8,false,[4,7])]
    (by decide +kernel) ⟨d286 lb,trivial⟩

private theorem d190 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a696878465614132301 :=
  node lb full 0x9a696878465614132301 0 [(0x3a,0,0x3a9a696878465614132301)] [] []
    (by decide +kernel) ⟨d285 lb,trivial⟩

private theorem d189 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x49696878465614132301 :=
  node lb full 0x49696878465614132301 0 [(0x39,0,0x3949696878465614132301)] [] [(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d284 lb,trivial⟩

private theorem d188 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39696878465614132301 :=
  node lb full 0x39696878465614132301 0 [(0x34,0x896949,0x3938784736465614132301),(0x3a,0,0x3a39696878465614132301),(0x4a,0x9a8978,0x3a6a698947465614132301)] [] []
    (by decide +kernel) ⟨d271 lb,d283 lb,d279 lb,trivial⟩

private theorem d187 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a798947465614132301 :=
  node lb full 0x7a798947465614132301 0 [(0x39,0,0x7a39798947465614132301),(0x3a,0,0x3a7a798947465614132301)] [] [(0x17,21,10,true,[6,9]),(0x36,8,9,false,[7,8]),(0x69,8,9,false,[7,8]),(0x6a,8,9,false,[7,8])]
    (by decide +kernel) ⟨d281 lb,d282 lb,trivial⟩

private theorem d186 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x69798947465614132301 :=
  node lb full 0x69798947465614132301 0 [(0x36,0,0x3979894736465614132301)] [] [(0x67,20,20,false,[]),(0x6a,21,21,true,[10]),(0x7a,8,9,false,[7,8])]
    (by decide +kernel) ⟨d273 lb,trivial⟩

private theorem d185 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39798947465614132301 :=
  node lb full 0x39798947465614132301 0 [(0x36,0,0x3979894736465614132301),(0x3a,0,0x3a39798947465614132301),(0x7a,0,0x7a39798947465614132301)] [] [(0x37,16,16,false,[])]
    (by decide +kernel) ⟨d273 lb,d280 lb,d281 lb,trivial⟩

private theorem d184 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a698947465614132301 :=
  node lb full 0x6a698947465614132301 0 [(0x3a,0,0x3a6a698947465614132301)] [] [(0x7a,21,21,true,[10])]
    (by decide +kernel) ⟨d279 lb,trivial⟩

private theorem d183 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x67698947465614132301 :=
  node lb full 0x67698947465614132301 0 [(0x37,0,0x3767698947465614132301)] [] [(0x6a,8,9,false,[6,8])]
    (by decide +kernel) ⟨d278 lb,trivial⟩

private theorem d182 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a9a7847465614132301 :=
  node lb full 0x6a9a7847465614132301 0 [(0x38,0,0x6a9a387847465614132301)] [] []
    (by decide +kernel) ⟨d277 lb,trivial⟩

private theorem d181 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a687847465614132301 :=
  node lb full 0x9a687847465614132301 0 [(0x36,0,0x9a38784736465614132301)] [] [(0x6a,21,21,true,[10])]
    (by decide +kernel) ⟨d272 lb,trivial⟩

private theorem d180 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a387847465614132301 :=
  node lb full 0x9a387847465614132301 0 [(0x36,0,0x9a38784736465614132301),(0x3a,0,0x3a9a387847465614132301),(0x6a,0,0x6a9a387847465614132301)] [] []
    (by decide +kernel) ⟨d272 lb,d276 lb,d277 lb,trivial⟩

private theorem d179 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x39387847465614132301 :=
  node lb full 0x39387847465614132301 0 [(0x69,0,0x6939387847465614132301)] [] [(0x9a,16,23,true,[10])]
    (by decide +kernel) ⟨d275 lb,trivial⟩

private theorem d178 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a9a7836465614132301 :=
  node lb full 0x8a9a7836465614132301 0 [(0x3a,0,0x3a8a9a7836465614132301)] [] [(0x34,16,16,false,[]),(0x38,16,16,true,[8]),(0x48,7,8,false,[4,7])]
    (by decide +kernel) ⟨d274 lb,trivial⟩

private theorem d177 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x79894736465614132301 :=
  node lb full 0x79894736465614132301 0 [(0x39,0,0x3979894736465614132301)] [] [(0x37,16,18,true,[7]),(0x3a,16,18,true,[10]),(0x7a,8,9,false,[7,8])]
    (by decide +kernel) ⟨d273 lb,trivial⟩

private theorem d176 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a784736465614132301 :=
  node lb full 0x9a784736465614132301 0 [(0x38,0,0x9a38784736465614132301)] [] [(0x3a,16,16,true,[10])]
    (by decide +kernel) ⟨d272 lb,trivial⟩

private theorem d175 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x38784736465614132301 :=
  node lb full 0x38784736465614132301 0 [(0x39,0,0x3938784736465614132301),(0x3a,0x9a,0x3938784736465614132301),(0x9a,0,0x9a38784736465614132301)] [] []
    (by decide +kernel) ⟨d271 lb,d271 lb,d272 lb,trivial⟩

private theorem d174 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a7a7989674514132301 :=
  node lb full 0x5a7a7989674514132301 0 [(0x17,0,0x5a177a7989674514132301),(0x39,0,0x5a7a397989674514132301)] [] []
    (by decide +kernel) ⟨d270 lb,d265 lb,trivial⟩

private theorem d173 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a7a7989674514132301 :=
  node lb full 0x3a7a7989674514132301 0 [(0x17,0,0x3a177a7989674514132301),(0x59,0,0x3a7a597989674514132301)] [] []
    (by decide +kernel) ⟨d269 lb,d268 lb,trivial⟩

private theorem d172 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x177a7989674514132301 :=
  node lb full 0x177a7989674514132301 0 [(0x39,0,0x177a397989674514132301),(0x3a,0,0x3a177a7989674514132301),(0x59,0,0x177a597989674514132301),(0x5a,0,0x5a177a7989674514132301)] [] [(0x7a,4,4,false,[])]
    (by decide +kernel) ⟨d264 lb,d269 lb,d267 lb,d270 lb,trivial⟩

private theorem d171 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a597989674514132301 :=
  node lb full 0x7a597989674514132301 0 [(0x17,0,0x177a597989674514132301),(0x3a,0,0x3a7a597989674514132301)] [] [(0x5a,22,22,true,[10])]
    (by decide +kernel) ⟨d267 lb,d268 lb,trivial⟩

private theorem d170 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a597989674514132301 :=
  node lb full 0x5a597989674514132301 0 [(0x3a,0,0x3a5a597989674514132301)] [] [(0x7a,20,20,false,[])]
    (by decide +kernel) ⟨d266 lb,trivial⟩

private theorem d169 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a397989674514132301 :=
  node lb full 0x7a397989674514132301 0 [(0x17,0,0x177a397989674514132301),(0x5a,0,0x5a7a397989674514132301)] [] [(0x3a,22,22,true,[10])]
    (by decide +kernel) ⟨d264 lb,d265 lb,trivial⟩

private theorem d168 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3a397989674514132301 :=
  node lb full 0x3a397989674514132301 0 [(0x5a,0,0x5a3a397989674514132301)] [] [(0x7a,16,16,false,[])]
    (by decide +kernel) ⟨d263 lb,trivial⟩

private theorem d167 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a488a9a784656341201 :=
  node lb full 0x6a488a9a784656341201 0 [(4,0,0x6a04488a9a784656341201),(0x14,1,0x6a04488a9a784656341201),(0x26,0,0x482a8a9a78264656341201),(0x28,0,0x6a28488a9a784656341201),(0x68,0,0x686a488a9a784656341201)] [] []
    (by decide +kernel) ⟨d260 lb,d260 lb,d252 lb,d261 lb,d262 lb,trivial⟩

private theorem d166 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x28488a9a784656341201 :=
  node lb full 0x28488a9a784656341201 0 [(4,0,0x2804488a9a784656341201),(0x14,1,0x2804488a9a784656341201),(0x6a,0,0x6a28488a9a784656341201)] [] [(0x24,16,16,false,[])]
    (by decide +kernel) ⟨d259 lb,d259 lb,d261 lb,trivial⟩

private theorem d165 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4488a9a784656341201 :=
  node lb full 0x4488a9a784656341201 1 [(0x26,0,0x4488a9a78264656341201),(0x28,0,0x2804488a9a784656341201),(0x2a,0x6a5937,0x4488a9a78264656341201),(0x6a,0,0x6a04488a9a784656341201)] [] [(0x48,0,0,false,[])]
    (by decide +kernel) ⟨d253 lb,d259 lb,d253 lb,d260 lb,trivial⟩

private theorem d164 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2a9a2848784656341201 :=
  node lb full 0x2a9a2848784656341201 0 [(0x6a,0,0x6a2a9a2848784656341201)] [] [(0x24,3,4,false,[2,3])]
    (by decide +kernel) ⟨d258 lb,trivial⟩

private theorem d163 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x69292848784656341201 :=
  node lb full 0x69292848784656341201 0 [(0x6a,0,0x6a69292848784656341201)] [] [(0x46,16,16,false,[]),(0x4a,3,4,false,[3,4])]
    (by decide +kernel) ⟨d257 lb,trivial⟩

private theorem d162 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a697989474656341201 :=
  node lb full 0x7a697989474656341201 0 [(0x26,0,0x7a29798947264656341201)] [] [(0x6a,23,23,true,[10])]
    (by decide +kernel) ⟨d248 lb,trivial⟩

private theorem d161 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a297989474656341201 :=
  node lb full 0x7a297989474656341201 0 [(0x26,0,0x7a29798947264656341201)] [] [(0x2a,24,24,true,[10])]
    (by decide +kernel) ⟨d248 lb,trivial⟩

private theorem d160 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2a297989474656341201 :=
  node lb full 0x2a297989474656341201 0 [(0x6a,0,0x6a2a297989474656341201)] [] [(0x7a,16,16,false,[])]
    (by decide +kernel) ⟨d256 lb,trivial⟩

private theorem d159 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2a9a2878474656341201 :=
  node lb full 0x2a9a2878474656341201 0 [(0x6a,0,0x6a2a9a2878474656341201)] [] []
    (by decide +kernel) ⟨d255 lb,trivial⟩

private theorem d158 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x69292878474656341201 :=
  node lb full 0x69292878474656341201 0 [(0x6a,0,0x6a69292878474656341201)] [] []
    (by decide +kernel) ⟨d254 lb,trivial⟩

private theorem d157 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x488a9a78264656341201 :=
  node lb full 0x488a9a78264656341201 0 [(4,0,0x4488a9a78264656341201),(0x14,1,0x4488a9a78264656341201),(0x2a,0,0x482a8a9a78264656341201)] [] [(0x24,16,16,false,[]),(0x28,19,19,true,[8])]
    (by decide +kernel) ⟨d253 lb,d253 lb,d252 lb,trivial⟩

private theorem d156 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2a8a9a78264656341201 :=
  node lb full 0x2a8a9a78264656341201 0 [(0x24,0x594837,0x8a288a9a78264656341201),(0x28,0,0x8a288a9a78264656341201),(0x48,0,0x482a8a9a78264656341201)] [] []
    (by decide +kernel) ⟨d251 lb,d251 lb,d252 lb,trivial⟩

private theorem d155 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x288a9a78264656341201 :=
  node lb full 0x288a9a78264656341201 0 [(0x8a,0,0x8a288a9a78264656341201)] [] [(0x24,7,8,false,[2,7]),(0x48,16,16,false,[])]
    (by decide +kernel) ⟨d251 lb,trivial⟩

private theorem d154 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4a9a2878264656341201 :=
  node lb full 0x4a9a2878264656341201 0 [] [] [(0x24,3,4,false,[2,3]),(0x8a,16,9,false,[9])]
    (by decide +kernel) trivial

private theorem d153 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a292878264656341201 :=
  node lb full 0x9a292878264656341201 0 [] [] [(0x8a,16,9,false,[2])]
    (by decide +kernel) trivial

private theorem d152 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a242878264656341201 :=
  node lb full 0x9a242878264656341201 0 [(0x4a,0,0x4a9a242878264656341201)] [] [(0x29,16,9,true,[8]),(0x2a,3,4,false,[2,3]),(0x8a,16,9,false,[9])]
    (by decide +kernel) ⟨d250 lb,trivial⟩

private theorem d151 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a798947264656341201 :=
  node lb full 0x7a798947264656341201 0 [(0x29,0,0x7a29798947264656341201),(0x2a,0,0x2a7a798947264656341201)] [] []
    (by decide +kernel) ⟨d248 lb,d249 lb,trivial⟩

private theorem d150 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x29798947264656341201 :=
  node lb full 0x29798947264656341201 0 [(0x2a,0,0x2a29798947264656341201),(0x7a,0,0x7a29798947264656341201)] [] [(0x27,16,7,false,[4])]
    (by decide +kernel) ⟨d247 lb,d248 lb,trivial⟩

private theorem d149 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2a298947264656341201 :=
  node lb full 0x2a298947264656341201 0 [(0x7a,0,0x7a2a298947264656341201)] [] [(0x24,16,7,true,[9]),(0x79,16,7,false,[4])]
    (by decide +kernel) ⟨d246 lb,trivial⟩

private theorem d148 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x27298947264656341201 :=
  node lb full 0x27298947264656341201 0 [] [] [(0x2a,8,9,false,[2,8]),(0x79,16,7,false,[4])]
    (by decide +kernel) trivial

private theorem d147 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2a9a7847264656341201 :=
  node lb full 0x2a9a7847264656341201 0 [] [] [(0x8a,16,7,false,[4])]
    (by decide +kernel) trivial

private theorem d146 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x79498927264656341201 :=
  node lb full 0x79498927264656341201 0 [(0x7a,0,0x7a79498927264656341201)] [] [(0x47,16,16,false,[]),(0x4a,3,4,false,[3,4])]
    (by decide +kernel) ⟨d245 lb,trivial⟩

private theorem d145 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a9a4827264656341201 :=
  node lb full 0x8a9a4827264656341201 0 [(0x7a,0,0x7a8a9a4827264656341201)] [] [(0x78,16,19,true,[8])]
    (by decide +kernel) ⟨d244 lb,trivial⟩

private theorem d144 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x79894827264656341201 :=
  node lb full 0x79894827264656341201 0 [(0x7a,0,0x7a79894827264656341201)] [] []
    (by decide +kernel) ⟨d243 lb,trivial⟩

private theorem d143 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5a2a2979896745341201 :=
  node lb full 0x5a2a2979896745341201 0 [(0x57,0,0x575a2a2979896745341201)] [] []
    (by decide +kernel) ⟨d242 lb,trivial⟩

private theorem d142 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x398937576745132301 :=
  node lb full 0x398937576745132301 0 [(0x13,0,0x13398937576745132301),(0x15,0,0x39893715576745132301),(0x1a,0x9a8978675645,0x3a9a3868785614132301),(0x35,0x35261504,0x13398937576745132301),(0x3a,0,0x3a398937576745132301),(0x5a,0x9a8978675645271605,0x3a9a3868785614132301)] [] [(0x9a,0,18,false,[0])]
    (by decide +kernel) ⟨d240 lb,d229 lb,d200 lb,d240 lb,d241 lb,d200 lb,trivial⟩

private theorem d141 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a3837576745132301 :=
  node lb full 0x9a3837576745132301 0 [(0x15,0,0x9a383715576745132301),(0x1a,0x9a8a79685746,0x3a397989671545132301),(0x5a,0x9a8a79685746281706,0x3a397989671545132301),(0x8a,0,0x8a9a3837576745132301)] [] [(0x18,16,16,true,[8]),(0x58,16,16,false,[])]
    (by decide +kernel) ⟨d225 lb,d218 lb,d218 lb,d239 lb,trivial⟩

private theorem d140 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x598915576745132301 :=
  node lb full 0x598915576745132301 0 [(0x18,0,0x59188915576745132301),(0x37,0,0x59893715576745132301),(0x39,0,0x39598915576745132301),(0x5a,0,0x5a598915576745132301),(0x79,0x372604,0x39598915576745132301),(0x9a,0,0x9a598915576745132301)] [] [(0x15,24,24,true,[9]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d234 lb,d230 lb,d236 lb,d237 lb,d236 lb,d238 lb,trivial⟩

private theorem d139 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x188915576745132301 :=
  node lb full 0x188915576745132301 0 [(0x37,0,0x18893715576745132301),(0x59,0,0x59188915576745132301),(0x5a,0x9a89,0x199a5815576745132301),(0x8a,0,0x8a188915576745132301),(0x9a,0x8a7a69584736251303,0x4488a9a784656341201)] [] [(0x58,8,8,false,[]),(0x89,0,1,false,[0])]
    (by decide +kernel) ⟨d228 lb,d234 lb,d232 lb,d235 lb,d165 lb,trivial⟩

private theorem d138 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a5815576745132301 :=
  node lb full 0x9a5815576745132301 0 [(0x19,0,0x199a5815576745132301),(0x37,0,0x9a583715576745132301),(0x38,0,0x9a385815576745132301),(0x78,0x372604,0x9a385815576745132301),(0x8a,0,0x8a9a5815576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d232 lb,d227 lb,d231 lb,d231 lb,d233 lb,trivial⟩

private theorem d137 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x385815576745132301 :=
  node lb full 0x385815576745132301 0 [(0x37,0,0x38583715576745132301),(0x9a,0,0x9a385815576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x39,16,18,true,[9]),(0x3a,16,18,true,[10])]
    (by decide +kernel) ⟨d226 lb,d231 lb,trivial⟩

private theorem d136 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x893715576745132301 :=
  node lb full 0x893715576745132301 0 [(0x18,0,0x18893715576745132301),(0x35,0,0x89353715576745132301),(0x39,0,0x39893715576745132301),(0x3a,0x9a89,0x9a383715576745132301),(0x59,0,0x59893715576745132301),(0x5a,0x9a89,0x9a583715576745132301),(0x9a,0x9a897a69584736251403,0x6a488a9a784656341201)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d228 lb,d222 lb,d229 lb,d225 lb,d230 lb,d227 lb,d167 lb,trivial⟩

private theorem d135 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x583715576745132301 :=
  node lb full 0x583715576745132301 0 [(0x38,0,0x38583715576745132301),(0x39,0x89,0x59383715576745132301),(0x3a,0x9a89,0x59383715576745132301),(0x9a,0,0x9a583715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x89,16,18,true,[9]),(0x8a,16,18,true,[10])]
    (by decide +kernel) ⟨d226 lb,d224 lb,d224 lb,d227 lb,trivial⟩

private theorem d134 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x383715576745132301 :=
  node lb full 0x383715576745132301 0 [(0x58,0,0x58383715576745132301),(0x59,0,0x59383715576745132301),(0x5a,0x9a,0x59383715576745132301),(0x9a,0,0x9a383715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x89,16,20,true,[9]),(0x8a,16,20,true,[10])]
    (by decide +kernel) ⟨d223 lb,d224 lb,d224 lb,d225 lb,trivial⟩

private theorem d133 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x353715576745132301 :=
  node lb full 0x353715576745132301 0 [(0x38,0,0x38353715576745132301),(0x39,0x89,0x38353715576745132301),(0x3a,0x9a89,0x38353715576745132301),(0x58,0,0x58353715576745132301),(0x59,0x89,0x58353715576745132301),(0x5a,0x9a89,0x58353715576745132301),(0x89,0,0x89353715576745132301),(0x8a,0x9a,0x89353715576745132301),(0x9a,0x9a8a,0x89353715576745132301)] [] [(0x18,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d220 lb,d220 lb,d220 lb,d221 lb,d221 lb,d221 lb,d222 lb,d222 lb,d222 lb,trivial⟩

private theorem d132 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x597989671545132301 :=
  node lb full 0x597989671545132301 0 [(0x5a,0,0x5a597989671545132301),(0x7a,0x9a7868584938271605,0x3a6a9a68785614132301)] [] [(0x15,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x57,20,20,false,[])]
    (by decide +kernel) ⟨d219 lb,d216 lb,trivial⟩

private theorem d131 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x397989671545132301 :=
  node lb full 0x397989671545132301 0 [(0x3a,0,0x3a397989671545132301),(0x7a,0x9a8a7a6a5a49271605,0x6a9a3868785614132301)] [] [(0x13,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x37,16,16,false,[])]
    (by decide +kernel) ⟨d218 lb,d201 lb,trivial⟩

private theorem d130 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a9a68785614132301 :=
  node lb full 0x6a9a68785614132301 0 [(0x16,0,0x166a9a68785614132301),(0x38,0,0x6a9a3868785614132301),(0x3a,0,0x3a6a9a68785614132301),(0x48,0,0x6a9a4868785614132301),(0x4a,0,0x4a6a9a68785614132301)] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d215 lb,d201 lb,d216 lb,d209 lb,d217 lb,trivial⟩

private theorem d129 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x496968785614132301 :=
  node lb full 0x496968785614132301 0 [(0x16,0,0x49166968785614132301),(0x38,0,0x49693868785614132301),(0x39,0,0x39496968785614132301),(0x4a,0,0x4a496968785614132301),(0x89,0x38271605,0x39496968785614132301),(0x9a,0,0x9a496968785614132301)] [] []
    (by decide +kernel) ⟨d210 lb,d199 lb,d212 lb,d213 lb,d212 lb,d214 lb,trivial⟩

private theorem d128 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x166968785614132301 :=
  node lb full 0x166968785614132301 0 [(0x38,0,0x16693868785614132301),(0x39,0x8949342705,0x16694868785614132301),(0x48,0,0x16694868785614132301),(0x49,0,0x49166968785614132301),(0x4a,0x9a89786756,0x177a7989674514132301),(0x6a,0,0x6a166968785614132301),(0x9a,0x9a897867564a392806,0x177a7989674514132301)] [] [(0x46,9,9,false,[]),(0x69,4,4,false,[])]
    (by decide +kernel) ⟨d198 lb,d206 lb,d206 lb,d210 lb,d172 lb,d211 lb,d172 lb,trivial⟩

private theorem d127 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a4868785614132301 :=
  node lb full 0x9a4868785614132301 0 [(0x46,0,0x9a687847465614132301),(0x4a,0,0x9a494868785614132301),(0x6a,0,0x6a9a4868785614132301)] [] []
    (by decide +kernel) ⟨d181 lb,d205 lb,d209 lb,trivial⟩

private theorem d126 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x694868785614132301 :=
  node lb full 0x694868785614132301 0 [(0x16,0,0x16694868785614132301),(0x39,0,0x39694868785614132301),(0x49,0,0x49694868785614132301),(0x4a,0x9a,0x6a494868785614132301),(0x9a,0x8a7867564939281706,0x3a7a7989674514132301)] [] []
    (by decide +kernel) ⟨d206 lb,d207 lb,d208 lb,d204 lb,d173 lb,trivial⟩

private theorem d125 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x494868785614132301 :=
  node lb full 0x494868785614132301 0 [(0x69,0,0x69494868785614132301),(0x6a,0,0x6a494868785614132301),(0x9a,0,0x9a494868785614132301)] [] []
    (by decide +kernel) ⟨d203 lb,d204 lb,d205 lb,trivial⟩

private theorem d124 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a4668785614132301 :=
  node lb full 0x9a4668785614132301 0 [(0x36,0x6836271405,0x9a687847465614132301),(0x38,0,0x9a463868785614132301),(0x68,0,0x9a687847465614132301),(0x6a,0,0x6a9a4668785614132301)] [] [(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d181 lb,d197 lb,d181 lb,d202 lb,trivial⟩

private theorem d123 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a3868785614132301 :=
  node lb full 0x9a3868785614132301 0 [(0x3a,0,0x3a9a3868785614132301),(0x46,0,0x9a463868785614132301),(0x4a,0x8a796857,0x3a8a9a78465614132301),(0x6a,0,0x6a9a3868785614132301)] [] [(0x34,16,16,true,[4]),(0x36,16,16,false,[])]
    (by decide +kernel) ⟨d200 lb,d197 lb,d192 lb,d201 lb,trivial⟩

private theorem d122 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x693868785614132301 :=
  node lb full 0x693868785614132301 0 [(0x16,0,0x16693868785614132301),(0x3a,0x9a,0x6a393868785614132301),(0x49,0,0x49693868785614132301),(0x4a,0x9a89786756,0x7a397989674514132301),(0x9a,0x9a897867564a281706,0x7a397989674514132301)] [] [(0x34,16,16,true,[4]),(0x39,21,21,true,[9])]
    (by decide +kernel) ⟨d198 lb,d196 lb,d199 lb,d169 lb,d169 lb,trivial⟩

private theorem d121 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x463868785614132301 :=
  node lb full 0x463868785614132301 0 [(0x36,0,0x38784736465614132301),(0x39,0,0x46393868785614132301),(0x3a,0x9a,0x46393868785614132301),(0x9a,0,0x9a463868785614132301)] [] [(0x34,16,16,false,[]),(0x49,5,6,false,[4,5]),(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d175 lb,d195 lb,d195 lb,d197 lb,trivial⟩

private theorem d120 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x393868785614132301 :=
  node lb full 0x393868785614132301 0 [(0x46,0,0x46393868785614132301),(0x4a,0x9a89786756,0x3a397989674514132301),(0x6a,0,0x6a393868785614132301)] [] [(0x49,16,16,true,[9]),(0x69,16,16,false,[]),(0x9a,16,21,true,[10])]
    (by decide +kernel) ⟨d195 lb,d168 lb,d196 lb,trivial⟩

private theorem d119 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a9a78465614132301 :=
  node lb full 0x8a9a78465614132301 0 [(0x36,0,0x8a9a7836465614132301),(0x3a,0,0x3a8a9a78465614132301),(0x48,0,0x488a9a78465614132301),(0x68,0,0x6a9a6878465614132301),(0x6a,0,0x6a8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d178 lb,d192 lb,d193 lb,d191 lb,d194 lb,trivial⟩

private theorem d118 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a6878465614132301 :=
  node lb full 0x9a6878465614132301 0 [(0x46,0,0x9a687847465614132301),(0x4a,0x8a79,0x6a9a7847465614132301),(0x6a,0,0x6a9a6878465614132301)] [] []
    (by decide +kernel) ⟨d181 lb,d182 lb,d191 lb,trivial⟩

private theorem d117 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x696878465614132301 :=
  node lb full 0x696878465614132301 0 [(0x39,0,0x39696878465614132301),(0x49,0,0x49696878465614132301),(0x4a,0x9a8978,0x6a698947465614132301),(0x9a,0,0x9a696878465614132301)] [] []
    (by decide +kernel) ⟨d188 lb,d189 lb,d184 lb,d190 lb,trivial⟩

private theorem d116 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x798947465614132301 :=
  node lb full 0x798947465614132301 0 [(0x36,0,0x79894736465614132301),(0x39,0,0x39798947465614132301),(0x69,0,0x69798947465614132301),(0x7a,0,0x7a798947465614132301)] [] []
    (by decide +kernel) ⟨d177 lb,d185 lb,d186 lb,d187 lb,trivial⟩

private theorem d115 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x698947465614132301 :=
  node lb full 0x698947465614132301 0 [(0x67,0,0x67698947465614132301),(0x6a,0,0x6a698947465614132301),(0x7a,0x9a89,0x6a9a7847465614132301)] [] []
    (by decide +kernel) ⟨d183 lb,d184 lb,d182 lb,trivial⟩

private theorem d114 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a7847465614132301 :=
  node lb full 0x9a7847465614132301 0 [(0x36,0,0x9a784736465614132301),(0x38,0,0x9a387847465614132301),(0x68,0,0x9a687847465614132301),(0x6a,0,0x6a9a7847465614132301)] [] []
    (by decide +kernel) ⟨d176 lb,d180 lb,d181 lb,d182 lb,trivial⟩

private theorem d113 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x687847465614132301 :=
  node lb full 0x687847465614132301 0 [(0x36,0,0x38784736465614132301),(0x9a,0,0x9a687847465614132301)] [] [(0x69,20,21,true,[9]),(0x6a,20,21,true,[10])]
    (by decide +kernel) ⟨d175 lb,d181 lb,trivial⟩

private theorem d112 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x387847465614132301 :=
  node lb full 0x387847465614132301 0 [(0x36,0,0x38784736465614132301),(0x39,0,0x39387847465614132301),(0x3a,0x9a,0x39387847465614132301),(0x9a,0,0x9a387847465614132301)] [] []
    (by decide +kernel) ⟨d175 lb,d179 lb,d179 lb,d180 lb,trivial⟩

private theorem d111 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a7836465614132301 :=
  node lb full 0x9a7836465614132301 0 [(0x48,0,0x9a784736465614132301),(0x4a,0x8a79,0x9a784736465614132301),(0x8a,0,0x8a9a7836465614132301)] [] [(0x34,16,16,false,[]),(0x38,16,16,true,[8]),(0x3a,16,16,true,[10])]
    (by decide +kernel) ⟨d176 lb,d176 lb,d178 lb,trivial⟩

private theorem d110 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x894736465614132301 :=
  node lb full 0x894736465614132301 0 [(0x79,0,0x79894736465614132301),(0x7a,0x9a89,0x9a784736465614132301),(0x9a,0x9a897a69584736251403,0x7a697989474656341201)] [] [(0x37,20,20,true,[7]),(0x39,16,16,true,[9]),(0x3a,16,18,true,[10])]
    (by decide +kernel) ⟨d177 lb,d176 lb,d162 lb,trivial⟩

private theorem d109 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x784736465614132301 :=
  node lb full 0x784736465614132301 0 [(0x38,0,0x38784736465614132301),(0x9a,0,0x9a784736465614132301)] [] [(0x39,16,18,true,[9]),(0x3a,16,18,true,[10])]
    (by decide +kernel) ⟨d175 lb,d176 lb,trivial⟩

private theorem d108 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a7989674514132301 :=
  node lb full 0x7a7989674514132301 0 [(0x17,0,0x177a7989674514132301),(0x39,0,0x7a397989674514132301),(0x3a,0,0x3a7a7989674514132301),(0x59,0,0x7a597989674514132301),(0x5a,0,0x5a7a7989674514132301)] [] []
    (by decide +kernel) ⟨d172 lb,d169 lb,d173 lb,d171 lb,d174 lb,trivial⟩

private theorem d107 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x597989674514132301 :=
  node lb full 0x597989674514132301 0 [(0x5a,0,0x5a597989674514132301),(0x7a,0,0x7a597989674514132301)] [] [(0x57,20,20,false,[])]
    (by decide +kernel) ⟨d170 lb,d171 lb,trivial⟩

private theorem d106 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x397989674514132301 :=
  node lb full 0x397989674514132301 0 [(0x3a,0,0x3a397989674514132301),(0x7a,0,0x7a397989674514132301)] [] [(0x37,16,16,false,[])]
    (by decide +kernel) ⟨d168 lb,d169 lb,trivial⟩

private theorem d105 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6a8a9a784656341201 :=
  node lb full 0x6a8a9a784656341201 0 [(0x26,0,0x2a8a9a78264656341201),(0x48,0,0x6a488a9a784656341201)] [] [(0x46,23,23,false,[]),(0x68,19,19,false,[])]
    (by decide +kernel) ⟨d156 lb,d167 lb,trivial⟩

private theorem d104 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x488a9a784656341201 :=
  node lb full 0x488a9a784656341201 0 [(4,0,0x4488a9a784656341201),(0x14,1,0x4488a9a784656341201),(0x26,0,0x488a9a78264656341201),(0x28,0,0x28488a9a784656341201),(0x2a,0x6a5937,0x488a9a78264656341201),(0x6a,0,0x6a488a9a784656341201)] [] []
    (by decide +kernel) ⟨d165 lb,d165 lb,d157 lb,d166 lb,d157 lb,d167 lb,trivial⟩

private theorem d103 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a2848784656341201 :=
  node lb full 0x9a2848784656341201 0 [(0x2a,0,0x2a9a2848784656341201)] [] [(0x24,16,16,false,[]),(0x4a,3,4,false,[3,4])]
    (by decide +kernel) ⟨d164 lb,trivial⟩

private theorem d102 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x292848784656341201 :=
  node lb full 0x292848784656341201 0 [(0x69,0,0x69292848784656341201)] [] [(0x49,16,16,false,[]),(0x4a,3,4,false,[3,4]),(0x9a,16,23,true,[10])]
    (by decide +kernel) ⟨d163 lb,trivial⟩

private theorem d101 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a7989474656341201 :=
  node lb full 0x7a7989474656341201 0 [(0x26,0,0x7a798947264656341201),(0x29,0,0x7a297989474656341201),(0x69,0,0x7a697989474656341201)] [] []
    (by decide +kernel) ⟨d151 lb,d161 lb,d162 lb,trivial⟩

private theorem d100 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x697989474656341201 :=
  node lb full 0x697989474656341201 0 [(0x26,0,0x29798947264656341201),(0x7a,0,0x7a697989474656341201)] [] [(0x67,19,19,false,[]),(0x6a,19,21,true,[10])]
    (by decide +kernel) ⟨d150 lb,d162 lb,trivial⟩

private theorem d99 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x297989474656341201 :=
  node lb full 0x297989474656341201 0 [(0x26,0,0x29798947264656341201),(0x2a,0,0x2a297989474656341201),(0x7a,0,0x7a297989474656341201)] [] [(0x27,16,16,false,[])]
    (by decide +kernel) ⟨d150 lb,d160 lb,d161 lb,trivial⟩

private theorem d98 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a2878474656341201 :=
  node lb full 0x9a2878474656341201 0 [(0x2a,0,0x2a9a2878474656341201)] [] []
    (by decide +kernel) ⟨d159 lb,trivial⟩

private theorem d97 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x292878474656341201 :=
  node lb full 0x292878474656341201 0 [(0x69,0,0x69292878474656341201)] [] [(0x9a,16,23,true,[10])]
    (by decide +kernel) ⟨d158 lb,trivial⟩

private theorem d96 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a9a78264656341201 :=
  node lb full 0x8a9a78264656341201 0 [(0x28,0,0x288a9a78264656341201),(0x2a,0,0x2a8a9a78264656341201),(0x48,0,0x488a9a78264656341201)] [] [(0x24,16,16,false,[])]
    (by decide +kernel) ⟨d155 lb,d156 lb,d157 lb,trivial⟩

private theorem d95 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a4878264656341201 :=
  node lb full 0x9a4878264656341201 0 [(0x2a,0x8a79,0x4a9a2878264656341201)] [] [(0x24,16,16,false,[]),(0x4a,3,4,false,[3,4])]
    (by decide +kernel) ⟨d154 lb,trivial⟩

private theorem d94 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a2878264656341201 :=
  node lb full 0x9a2878264656341201 0 [(0x24,0,0x9a242878264656341201),(0x2a,0,0x9a292878264656341201),(0x4a,0,0x4a9a2878264656341201)] [] [(0x8a,16,9,false,[9])]
    (by decide +kernel) ⟨d152 lb,d153 lb,d154 lb,trivial⟩

private theorem d93 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x292878264656341201 :=
  node lb full 0x292878264656341201 0 [(0x49,0x8978,0x27298947264656341201),(0x4a,0x9a8978,0x2a298947264656341201),(0x9a,0,0x9a292878264656341201)] [] []
    (by decide +kernel) ⟨d148 lb,d149 lb,d153 lb,trivial⟩

private theorem d92 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x242878264656341201 :=
  node lb full 0x242878264656341201 0 [(0x49,0x8978,0x27298947264656341201),(0x4a,0x9a8978,0x27298947264656341201),(0x9a,0,0x9a242878264656341201)] [] [(0x29,3,4,false,[2,3]),(0x2a,3,4,false,[2,3])]
    (by decide +kernel) ⟨d148 lb,d148 lb,d152 lb,trivial⟩

private theorem d91 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x798947264656341201 :=
  node lb full 0x798947264656341201 0 [(0x29,0,0x29798947264656341201),(0x2a,0x9a8978,0x8a9a4827264656341201),(0x7a,0,0x7a798947264656341201)] [] [(0x27,16,7,false,[4])]
    (by decide +kernel) ⟨d150 lb,d145 lb,d151 lb,trivial⟩

private theorem d90 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x298947264656341201 :=
  node lb full 0x298947264656341201 0 [(0x27,0,0x27298947264656341201),(0x2a,0,0x2a298947264656341201),(0x7a,0x9a89,0x2a9a7847264656341201)] [] [(0x79,16,7,false,[4])]
    (by decide +kernel) ⟨d148 lb,d149 lb,d147 lb,trivial⟩

private theorem d89 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a7847264656341201 :=
  node lb full 0x9a7847264656341201 0 [(0x2a,0,0x2a9a7847264656341201)] [] []
    (by decide +kernel) ⟨d147 lb,trivial⟩

private theorem d88 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x498927264656341201 :=
  node lb full 0x498927264656341201 0 [(0x79,0,0x79498927264656341201)] [] [(0x47,16,16,false,[]),(0x4a,3,4,false,[3,4]),(0x7a,16,19,true,[10])]
    (by decide +kernel) ⟨d146 lb,trivial⟩

private theorem d87 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a4827264656341201 :=
  node lb full 0x9a4827264656341201 0 [(0x8a,0,0x8a9a4827264656341201)] [] [(0x78,19,19,true,[8]),(0x7a,16,16,true,[10])]
    (by decide +kernel) ⟨d145 lb,trivial⟩

private theorem d86 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x894827264656341201 :=
  node lb full 0x894827264656341201 0 [(0x79,0,0x79894827264656341201)] [] [(0x7a,16,19,true,[10])]
    (by decide +kernel) ⟨d144 lb,trivial⟩

private theorem d85 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a2979896745341201 :=
  node lb full 0x7a2979896745341201 0 [] [] [(0x2a,16,10,false,[7])]
    (by decide +kernel) trivial

private theorem d84 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2a2979896745341201 :=
  node lb full 0x2a2979896745341201 0 [(0x5a,0,0x5a2a2979896745341201)] [] [(0x7a,16,16,false,[])]
    (by decide +kernel) ⟨d143 lb,trivial⟩

private theorem d83 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8937576745132301 :=
  node lb full 0x8937576745132301 0 [(0x15,0,0x893715576745132301),(0x19,0x79685746,0x397989671545132301),(0x1a,0x9a8978675645,0x9a3868785614132301),(0x39,0,0x398937576745132301),(0x3a,0x9a89,0x9a3837576745132301),(0x59,0x79685746281706,0x397989671545132301),(0x5a,0x9a8978675645271605,0x9a3868785614132301),(0x9a,0x9a897a69584736251403,0x6a8a9a784656341201)] [] [(0x13,20,20,false,[]),(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d136 lb,d131 lb,d123 lb,d142 lb,d141 lb,d131 lb,d123 lb,d105 lb,trivial⟩

private theorem d82 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3837576745132301 :=
  node lb full 0x3837576745132301 0 [(0x15,0,0x383715576745132301),(0x19,0x8978675645,0x393868785614132301),(0x1a,0x9a8978675645,0x393868785614132301),(0x59,0x8978675645271605,0x393868785614132301),(0x5a,0x9a8978675645271605,0x393868785614132301),(0x9a,0,0x9a3837576745132301)] [] [(0x18,16,16,true,[8]),(0x58,16,16,false,[]),(0x89,16,20,true,[9]),(0x8a,16,20,true,[10])]
    (by decide +kernel) ⟨d134 lb,d120 lb,d120 lb,d120 lb,d120 lb,d141 lb,trivial⟩

private theorem d81 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8915576745132301 :=
  node lb full 0x8915576745132301 0 [(0x18,0,0x188915576745132301),(0x37,0,0x893715576745132301),(0x59,0,0x598915576745132301),(0x5a,0x9a89,0x9a5815576745132301),(0x9a,0x9a897a69584736251403,0x488a9a784656341201)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d139 lb,d136 lb,d140 lb,d138 lb,d104 lb,trivial⟩

private theorem d80 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5815576745132301 :=
  node lb full 0x5815576745132301 0 [(0x37,0,0x583715576745132301),(0x38,0,0x385815576745132301),(0x78,0x372604,0x385815576745132301),(0x9a,0,0x9a5815576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x89,16,18,true,[3,9]),(0x8a,16,18,true,[3,10])]
    (by decide +kernel) ⟨d135 lb,d137 lb,d137 lb,d138 lb,trivial⟩

private theorem d79 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3715576745132301 :=
  node lb full 0x3715576745132301 0 [(0x35,0,0x353715576745132301),(0x38,0,0x383715576745132301),(0x39,0x89,0x383715576745132301),(0x3a,0x9a89,0x383715576745132301),(0x58,0,0x583715576745132301),(0x59,0x89,0x583715576745132301),(0x5a,0x9a89,0x583715576745132301),(0x89,0,0x893715576745132301),(0x8a,0x9a,0x893715576745132301),(0x9a,0x9a8a,0x893715576745132301)] [] [(0x18,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d133 lb,d134 lb,d134 lb,d134 lb,d135 lb,d135 lb,d135 lb,d136 lb,d136 lb,d136 lb,trivial⟩

private theorem d78 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7989671545132301 :=
  node lb full 0x7989671545132301 0 [(0x39,0,0x397989671545132301),(0x59,0,0x597989671545132301),(0x7a,0x9a8a7a6a5a4938271605,0x6a9a68785614132301)] [] [(0x17,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d131 lb,d132 lb,d130 lb,trivial⟩

private theorem d77 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a68785614132301 :=
  node lb full 0x9a68785614132301 0 [(0x38,0,0x9a3868785614132301),(0x46,0,0x9a4668785614132301),(0x48,0,0x9a4868785614132301),(0x4a,0x8a796857,0x8a9a78465614132301),(0x6a,0,0x6a9a68785614132301)] [] []
    (by decide +kernel) ⟨d123 lb,d124 lb,d127 lb,d119 lb,d130 lb,trivial⟩

private theorem d76 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6968785614132301 :=
  node lb full 0x6968785614132301 0 [(0x16,0,0x166968785614132301),(0x38,0,0x693868785614132301),(0x39,0x894934271605,0x694868785614132301),(0x48,0,0x694868785614132301),(0x49,0,0x496968785614132301),(0x4a,0x9a89786756,0x7a7989674514132301),(0x9a,0x9a897867564a39281706,0x7a7989674514132301)] [] []
    (by decide +kernel) ⟨d128 lb,d122 lb,d126 lb,d126 lb,d129 lb,d108 lb,d108 lb,trivial⟩

private theorem d75 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4868785614132301 :=
  node lb full 0x4868785614132301 0 [(0x46,0,0x687847465614132301),(0x49,0,0x494868785614132301),(0x4a,0x9a,0x494868785614132301),(0x69,0,0x694868785614132301),(0x6a,0x9a,0x694868785614132301),(0x9a,0,0x9a4868785614132301)] [] []
    (by decide +kernel) ⟨d113 lb,d125 lb,d125 lb,d126 lb,d126 lb,d127 lb,trivial⟩

private theorem d74 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4668785614132301 :=
  node lb full 0x4668785614132301 0 [(0x36,0x6836271405,0x687847465614132301),(0x38,0,0x463868785614132301),(0x68,0,0x687847465614132301),(0x9a,0,0x9a4668785614132301)] [] [(0x49,5,6,false,[4,5]),(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d113 lb,d121 lb,d113 lb,d124 lb,trivial⟩

private theorem d73 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x3868785614132301 :=
  node lb full 0x3868785614132301 0 [(0x39,0,0x393868785614132301),(0x3a,0x9a,0x393868785614132301),(0x46,0,0x463868785614132301),(0x49,0x89786756,0x397989674514132301),(0x4a,0x9a89786756,0x397989674514132301),(0x69,0,0x693868785614132301),(0x6a,0x9a,0x693868785614132301),(0x9a,0,0x9a3868785614132301)] [] [(0x34,16,16,true,[4]),(0x36,16,16,false,[])]
    (by decide +kernel) ⟨d120 lb,d120 lb,d121 lb,d106 lb,d106 lb,d122 lb,d122 lb,d123 lb,trivial⟩

private theorem d72 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a78465614132301 :=
  node lb full 0x9a78465614132301 0 [(0x36,0,0x9a7836465614132301),(0x48,0,0x9a7847465614132301),(0x4a,0x8a79,0x9a7847465614132301),(0x68,0,0x9a6878465614132301),(0x6a,0x8a79,0x9a6878465614132301),(0x8a,0,0x8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d111 lb,d114 lb,d114 lb,d118 lb,d118 lb,d119 lb,trivial⟩

private theorem d71 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6878465614132301 :=
  node lb full 0x6878465614132301 0 [(0x46,0,0x687847465614132301),(0x49,0x8978,0x698947465614132301),(0x4a,0x9a8978,0x698947465614132301),(0x69,0,0x696878465614132301),(0x6a,0x9a,0x696878465614132301),(0x9a,0,0x9a6878465614132301)] [] []
    (by decide +kernel) ⟨d113 lb,d115 lb,d115 lb,d117 lb,d117 lb,d118 lb,trivial⟩

private theorem d70 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8947465614132301 :=
  node lb full 0x8947465614132301 0 [(0x36,0,0x894736465614132301),(0x69,0,0x698947465614132301),(0x79,0,0x798947465614132301),(0x7a,0x9a89,0x9a7847465614132301),(0x9a,0x9a897a69584736251403,0x7a7989474656341201)] [] []
    (by decide +kernel) ⟨d110 lb,d115 lb,d116 lb,d114 lb,d101 lb,trivial⟩

private theorem d69 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7847465614132301 :=
  node lb full 0x7847465614132301 0 [(0x36,0,0x784736465614132301),(0x38,0,0x387847465614132301),(0x68,0,0x687847465614132301),(0x9a,0,0x9a7847465614132301)] [] []
    (by decide +kernel) ⟨d109 lb,d112 lb,d113 lb,d114 lb,trivial⟩

private theorem d68 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7836465614132301 :=
  node lb full 0x7836465614132301 0 [(0x48,0,0x784736465614132301),(0x49,0x8978,0x894736465614132301),(0x4a,0x9a8978,0x894736465614132301),(0x89,0x897969584736251403,0x697989474656341201),(0x8a,0x9a897969584736251403,0x697989474656341201),(0x9a,0,0x9a7836465614132301)] [] [(0x34,16,16,false,[]),(0x38,16,16,true,[8]),(0x39,16,18,true,[9]),(0x3a,16,18,true,[10])]
    (by decide +kernel) ⟨d109 lb,d110 lb,d110 lb,d100 lb,d100 lb,d111 lb,trivial⟩

private theorem d67 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4736465614132301 :=
  node lb full 0x4736465614132301 0 [(0x78,0,0x784736465614132301),(0x79,0x89,0x784736465614132301),(0x7a,0x9a89,0x784736465614132301),(0x89,0,0x894736465614132301),(0x8a,0x9a,0x894736465614132301),(0x9a,0x9a8a,0x894736465614132301)] [] [(0x37,20,20,true,[7]),(0x38,16,18,true,[8]),(0x39,16,18,true,[9]),(0x3a,16,18,true,[10])]
    (by decide +kernel) ⟨d109 lb,d109 lb,d109 lb,d110 lb,d110 lb,d110 lb,trivial⟩

private theorem d66 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7989674514132301 :=
  node lb full 0x7989674514132301 0 [(0x39,0,0x397989674514132301),(0x59,0,0x597989674514132301),(0x7a,0,0x7a7989674514132301)] [] []
    (by decide +kernel) ⟨d106 lb,d107 lb,d108 lb,trivial⟩

private theorem d65 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8a9a784656341201 :=
  node lb full 0x8a9a784656341201 0 [(0x26,0,0x8a9a78264656341201),(0x2a,0x6a594837,0x8a9a78264656341201),(0x48,0,0x488a9a784656341201),(0x6a,0,0x6a8a9a784656341201)] [] []
    (by decide +kernel) ⟨d96 lb,d96 lb,d104 lb,d105 lb,trivial⟩

private theorem d64 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a48784656341201 :=
  node lb full 0x9a48784656341201 0 [(0x26,0,0x9a4878264656341201),(0x28,0,0x9a2848784656341201)] [] [(0x4a,3,4,false,[3,4])]
    (by decide +kernel) ⟨d95 lb,d103 lb,trivial⟩

private theorem d63 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2848784656341201 :=
  node lb full 0x2848784656341201 0 [(0x29,0,0x292848784656341201),(0x2a,0x9a,0x292848784656341201),(0x9a,0,0x9a2848784656341201)] [] [(0x24,16,16,false,[]),(0x49,3,4,false,[3,4]),(0x4a,3,4,false,[3,4])]
    (by decide +kernel) ⟨d102 lb,d102 lb,d103 lb,trivial⟩

private theorem d62 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7989474656341201 :=
  node lb full 0x7989474656341201 0 [(0x26,0,0x798947264656341201),(0x29,0,0x297989474656341201),(0x69,0,0x697989474656341201),(0x7a,0,0x7a7989474656341201)] [] []
    (by decide +kernel) ⟨d91 lb,d99 lb,d100 lb,d101 lb,trivial⟩

private theorem d61 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a78474656341201 :=
  node lb full 0x9a78474656341201 0 [(0x26,0,0x9a7847264656341201),(0x28,0,0x9a2878474656341201)] [] []
    (by decide +kernel) ⟨d89 lb,d98 lb,trivial⟩

private theorem d60 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2878474656341201 :=
  node lb full 0x2878474656341201 0 [(0x29,0,0x292878474656341201),(0x2a,0x9a,0x292878474656341201),(0x9a,0,0x9a2878474656341201)] [] []
    (by decide +kernel) ⟨d97 lb,d97 lb,d98 lb,trivial⟩

private theorem d59 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a78264656341201 :=
  node lb full 0x9a78264656341201 0 [(0x28,0,0x9a2878264656341201),(0x2a,0x8a79,0x9a2878264656341201),(0x48,0,0x9a4878264656341201),(0x4a,0x8a79,0x9a4878264656341201),(0x8a,0,0x8a9a78264656341201)] [] [(0x24,16,16,false,[])]
    (by decide +kernel) ⟨d94 lb,d94 lb,d95 lb,d95 lb,d96 lb,trivial⟩

private theorem d58 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4878264656341201 :=
  node lb full 0x4878264656341201 0 [(0x29,0x8978,0x498927264656341201),(0x2a,0x9a8978,0x498927264656341201),(0x9a,0,0x9a4878264656341201)] [] [(0x24,16,16,false,[]),(0x49,3,4,false,[3,4]),(0x4a,3,4,false,[3,4])]
    (by decide +kernel) ⟨d88 lb,d88 lb,d95 lb,trivial⟩

private theorem d57 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2878264656341201 :=
  node lb full 0x2878264656341201 0 [(0x24,0,0x242878264656341201),(0x29,0,0x292878264656341201),(0x2a,0x9a,0x292878264656341201),(0x49,0x8978,0x298947264656341201),(0x4a,0x9a8978,0x298947264656341201),(0x9a,0,0x9a2878264656341201)] [] []
    (by decide +kernel) ⟨d92 lb,d93 lb,d93 lb,d90 lb,d90 lb,d94 lb,trivial⟩

private theorem d56 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8947264656341201 :=
  node lb full 0x8947264656341201 0 [(0x29,0,0x298947264656341201),(0x2a,0x9a8978,0x9a4827264656341201),(0x79,0,0x798947264656341201),(0x7a,0x9a89,0x9a7847264656341201),(0x9a,0x9a897a69584736,0x7a2979896745341201)] [] [(0x27,16,7,false,[4])]
    (by decide +kernel) ⟨d90 lb,d87 lb,d91 lb,d89 lb,d85 lb,trivial⟩

private theorem d55 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7847264656341201 :=
  node lb full 0x7847264656341201 0 [(0x29,0x8978,0x894827264656341201),(0x2a,0x9a8978,0x894827264656341201),(0x9a,0,0x9a7847264656341201)] [] []
    (by decide +kernel) ⟨d86 lb,d86 lb,d89 lb,trivial⟩

private theorem d54 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8927264656341201 :=
  node lb full 0x8927264656341201 0 [(0x49,0,0x498927264656341201),(0x4a,0x9a89,0x9a4827264656341201),(0x9a,0x9a897a69584736,0x2a2979896745341201)] [] [(0x47,16,16,false,[]),(0x79,16,16,true,[9]),(0x7a,16,19,true,[10])]
    (by decide +kernel) ⟨d88 lb,d87 lb,d84 lb,trivial⟩

private theorem d53 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4827264656341201 :=
  node lb full 0x4827264656341201 0 [(0x89,0,0x894827264656341201),(0x8a,0x9a,0x894827264656341201),(0x9a,0,0x9a4827264656341201)] [] [(0x78,19,19,true,[8]),(0x79,16,19,true,[9]),(0x7a,16,19,true,[10])]
    (by decide +kernel) ⟨d86 lb,d86 lb,d87 lb,trivial⟩

private theorem d52 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7a79896745341201 :=
  node lb full 0x7a79896745341201 0 [(0x29,0,0x7a2979896745341201),(0x59,0x251403,0x7a2979896745341201)] [] []
    (by decide +kernel) ⟨d85 lb,d85 lb,trivial⟩

private theorem d51 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2979896745341201 :=
  node lb full 0x2979896745341201 0 [(0x2a,0,0x2a2979896745341201),(0x7a,0,0x7a2979896745341201)] [] [(0x27,16,16,false,[])]
    (by decide +kernel) ⟨d84 lb,d85 lb,trivial⟩

private theorem d50 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x89576745132301 :=
  node lb full 0x89576745132301 0 [(0x15,0,0x8915576745132301),(0x19,0x79685746,0x7989671545132301),(0x1a,0x9a8978675645,0x9a68785614132301),(0x37,0,0x8937576745132301),(0x59,0x7968574639281706,0x7989671545132301),(0x5a,0x9a897867564538271605,0x9a68785614132301),(0x9a,0x9a897a69584736251403,0x8a9a784656341201)] [] []
    (by decide +kernel) ⟨d81 lb,d78 lb,d77 lb,d83 lb,d78 lb,d77 lb,d65 lb,trivial⟩

private theorem d49 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x37576745132301 :=
  node lb full 0x37576745132301 0 [(0x15,0,0x3715576745132301),(0x18,0x78675645,0x3868785614132301),(0x19,0x8978675645,0x3868785614132301),(0x1a,0x9a8978675645,0x3868785614132301),(0x38,0,0x3837576745132301),(0x39,0x89,0x3837576745132301),(0x3a,0x9a89,0x3837576745132301),(0x58,0x78675645271605,0x3868785614132301),(0x59,0x8978675645271605,0x3868785614132301),(0x5a,0x9a8978675645271605,0x3868785614132301),(0x89,0,0x8937576745132301),(0x8a,0x9a,0x8937576745132301),(0x9a,0x9a8a,0x8937576745132301)] [] [(0x13,20,20,false,[]),(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d79 lb,d73 lb,d73 lb,d73 lb,d82 lb,d82 lb,d82 lb,d73 lb,d73 lb,d73 lb,d83 lb,d83 lb,d83 lb,trivial⟩

private theorem d48 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x15576745132301 :=
  node lb full 0x15576745132301 0 [(0x37,0,0x3715576745132301),(0x58,0,0x5815576745132301),(0x59,0x89,0x5815576745132301),(0x5a,0x9a89,0x5815576745132301),(0x89,0,0x8915576745132301),(0x8a,0x9a,0x8915576745132301),(0x9a,0x9a8a,0x8915576745132301)] [] [(0x18,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d79 lb,d80 lb,d80 lb,d80 lb,d81 lb,d81 lb,d81 lb,trivial⟩

private theorem d47 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x89671545132301 :=
  node lb full 0x89671545132301 0 [(0x79,0,0x7989671545132301),(0x7a,0x9a89584736251403,0x9a48784656341201),(0x9a,0x9a897a69584736251403,0x9a48784656341201)] [] [(0x17,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d78 lb,d64 lb,d64 lb,trivial⟩

private theorem d46 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a785614132301 :=
  node lb full 0x9a785614132301 0 [(0x46,0,0x9a78465614132301),(0x48,0x6857,0x9a78465614132301),(0x4a,0x8a796857,0x9a78465614132301),(0x68,0,0x9a68785614132301),(0x6a,0x8a79,0x9a68785614132301),(0x8a,0x8a796a59,0x9a68785614132301)] [] []
    (by decide +kernel) ⟨d72 lb,d72 lb,d72 lb,d77 lb,d77 lb,d77 lb,trivial⟩

private theorem d45 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x68785614132301 :=
  node lb full 0x68785614132301 0 [(0x38,0,0x3868785614132301),(0x46,0,0x4668785614132301),(0x48,0,0x4868785614132301),(0x49,0x89786756,0x7989674514132301),(0x4a,0x9a89786756,0x7989674514132301),(0x69,0,0x6968785614132301),(0x6a,0x9a,0x6968785614132301),(0x9a,0,0x9a68785614132301)] [] []
    (by decide +kernel) ⟨d73 lb,d74 lb,d75 lb,d66 lb,d66 lb,d76 lb,d76 lb,d77 lb,trivial⟩

private theorem d44 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x78465614132301 :=
  node lb full 0x78465614132301 0 [(0x36,0,0x7836465614132301),(0x48,0,0x7847465614132301),(0x49,0x8978,0x8947465614132301),(0x4a,0x9a8978,0x8947465614132301),(0x68,0,0x6878465614132301),(0x89,0x897969584736251403,0x7989474656341201),(0x8a,0x9a897969584736251403,0x7989474656341201),(0x9a,0,0x9a78465614132301)] [] []
    (by decide +kernel) ⟨d68 lb,d69 lb,d70 lb,d70 lb,d71 lb,d62 lb,d62 lb,d72 lb,trivial⟩

private theorem d43 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x47465614132301 :=
  node lb full 0x47465614132301 0 [(0x36,0,0x4736465614132301),(0x78,0,0x7847465614132301),(0x79,0x89,0x7847465614132301),(0x7a,0x9a89,0x7847465614132301),(0x89,0,0x8947465614132301),(0x8a,0x9a,0x8947465614132301),(0x9a,0x9a8a,0x8947465614132301)] [] []
    (by decide +kernel) ⟨d67 lb,d69 lb,d69 lb,d69 lb,d70 lb,d70 lb,d70 lb,trivial⟩

private theorem d42 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x36465614132301 :=
  node lb full 0x36465614132301 0 [(0x47,0,0x4736465614132301),(0x48,0x78,0x4736465614132301),(0x49,0x8978,0x4736465614132301),(0x4a,0x9a8978,0x4736465614132301),(0x78,0,0x7836465614132301),(0x79,0x89,0x7836465614132301),(0x7a,0x9a89,0x7836465614132301),(0x89,0x8979,0x7836465614132301),(0x8a,0x9a8979,0x7836465614132301),(0x9a,0x8a79,0x7836465614132301)] [] [(0x34,16,16,false,[]),(0x37,16,18,true,[7]),(0x38,16,18,true,[8]),(0x39,16,18,true,[9]),(0x3a,16,18,true,[10])]
    (by decide +kernel) ⟨d67 lb,d67 lb,d67 lb,d67 lb,d68 lb,d68 lb,d68 lb,d68 lb,d68 lb,d68 lb,trivial⟩

private theorem d41 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x89674514132301 :=
  node lb full 0x89674514132301 0 [(0x79,0,0x7989674514132301),(0x7a,0x9a89584736251403,0x9a78474656341201),(0x9a,0x9a897a69584736251403,0x9a78474656341201)] [] []
    (by decide +kernel) ⟨d66 lb,d61 lb,d61 lb,trivial⟩

private theorem d40 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a784656341201 :=
  node lb full 0x9a784656341201 0 [(0x26,0,0x9a78264656341201),(0x48,0,0x9a48784656341201),(0x4a,0x8a79,0x9a48784656341201),(0x8a,0,0x8a9a784656341201)] [] []
    (by decide +kernel) ⟨d59 lb,d64 lb,d64 lb,d65 lb,trivial⟩

private theorem d39 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x48784656341201 :=
  node lb full 0x48784656341201 0 [(0x26,0,0x4878264656341201),(0x28,0,0x2848784656341201),(0x9a,0,0x9a48784656341201)] [] [(0x49,3,4,false,[3,4]),(0x4a,3,4,false,[3,4])]
    (by decide +kernel) ⟨d58 lb,d63 lb,d64 lb,trivial⟩

private theorem d38 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x89474656341201 :=
  node lb full 0x89474656341201 0 [(0x26,0,0x8947264656341201),(0x79,0,0x7989474656341201),(0x7a,0x9a89,0x9a78474656341201),(0x9a,0x9a897a69584736,0x7a79896745341201)] [] []
    (by decide +kernel) ⟨d56 lb,d62 lb,d61 lb,d52 lb,trivial⟩

private theorem d37 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x78474656341201 :=
  node lb full 0x78474656341201 0 [(0x26,0,0x7847264656341201),(0x28,0,0x2878474656341201),(0x9a,0,0x9a78474656341201)] [] []
    (by decide +kernel) ⟨d55 lb,d60 lb,d61 lb,trivial⟩

private theorem d36 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x78264656341201 :=
  node lb full 0x78264656341201 0 [(0x28,0,0x2878264656341201),(0x29,0x8978,0x8927264656341201),(0x2a,0x9a8978,0x8927264656341201),(0x48,0,0x4878264656341201),(0x49,0x8978,0x8947264656341201),(0x4a,0x9a8978,0x8947264656341201),(0x89,0x897969584736,0x2979896745341201),(0x8a,0x9a897969584736,0x2979896745341201),(0x9a,0,0x9a78264656341201)] [] [(0x24,16,16,false,[])]
    (by decide +kernel) ⟨d57 lb,d54 lb,d54 lb,d58 lb,d56 lb,d56 lb,d51 lb,d51 lb,d59 lb,trivial⟩

private theorem d35 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x47264656341201 :=
  node lb full 0x47264656341201 0 [(0x28,0x78,0x4827264656341201),(0x29,0x8978,0x4827264656341201),(0x2a,0x9a8978,0x4827264656341201),(0x78,0,0x7847264656341201),(0x79,0x89,0x7847264656341201),(0x7a,0x9a89,0x7847264656341201),(0x89,0,0x8947264656341201),(0x8a,0x9a,0x8947264656341201),(0x9a,0x9a8a,0x8947264656341201)] [] [(0x27,16,7,false,[4])]
    (by decide +kernel) ⟨d53 lb,d53 lb,d53 lb,d55 lb,d55 lb,d55 lb,d56 lb,d56 lb,d56 lb,trivial⟩

private theorem d34 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x27264656341201 :=
  node lb full 0x27264656341201 0 [(0x48,0,0x4827264656341201),(0x49,0x89,0x4827264656341201),(0x4a,0x9a89,0x4827264656341201),(0x89,0,0x8927264656341201),(0x8a,0x9a,0x8927264656341201),(0x9a,0x9a8a,0x8927264656341201)] [] [(0x47,16,16,false,[]),(0x78,16,19,true,[8]),(0x79,16,19,true,[9]),(0x7a,16,19,true,[10])]
    (by decide +kernel) ⟨d53 lb,d53 lb,d53 lb,d54 lb,d54 lb,d54 lb,trivial⟩

private theorem d33 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x79896745341201 :=
  node lb full 0x79896745341201 0 [(0x29,0,0x2979896745341201),(0x59,0x251403,0x2979896745341201),(0x7a,0,0x7a79896745341201)] [] []
    (by decide +kernel) ⟨d51 lb,d51 lb,d52 lb,trivial⟩

private theorem d32 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a786745341201 :=
  node lb full 0x9a786745341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d31 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x896745132301 :=
  node lb full 0x896745132301 0 [(0x15,0,0x89671545132301),(0x17,0x5746,0x89671545132301),(0x19,0x79685746,0x89671545132301),(0x1a,0x9a8978675645,0x9a785614132301),(0x57,0,0x89576745132301),(0x59,0x7968,0x89576745132301),(0x5a,0x9a897867564636251403,0x9a784656341201),(0x79,0x79685948,0x89576745132301),(0x7a,0x9a89584736251403,0x9a784656341201),(0x9a,0x9a897a69584736251403,0x9a784656341201)] [] []
    (by decide +kernel) ⟨d47 lb,d47 lb,d47 lb,d46 lb,d50 lb,d50 lb,d40 lb,d50 lb,d40 lb,d40 lb,trivial⟩

private theorem d30 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x576745132301 :=
  node lb full 0x576745132301 0 [(0x15,0,0x15576745132301),(0x18,0x78675645,0x68785614132301),(0x19,0x8978675645,0x68785614132301),(0x1a,0x9a8978675645,0x68785614132301),(0x37,0,0x37576745132301),(0x58,0x7867564538271605,0x68785614132301),(0x59,0x897867564538271605,0x68785614132301),(0x5a,0x9a897867564538271605,0x68785614132301),(0x89,0,0x89576745132301),(0x8a,0x9a,0x89576745132301),(0x9a,0x9a8a,0x89576745132301)] [] []
    (by decide +kernel) ⟨d48 lb,d45 lb,d45 lb,d45 lb,d49 lb,d45 lb,d45 lb,d45 lb,d50 lb,d50 lb,d50 lb,trivial⟩

private theorem d29 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x671545132301 :=
  node lb full 0x671545132301 0 [(0x78,0x584736251403,0x48784656341201),(0x79,0x89584736251403,0x48784656341201),(0x7a,0x9a89584736251403,0x48784656341201),(0x89,0,0x89671545132301),(0x8a,0x9a,0x89671545132301),(0x9a,0x9a8a,0x89671545132301)] [] [(0x17,0,1,false,[0,1]),(0x18,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d39 lb,d39 lb,d39 lb,d47 lb,d47 lb,d47 lb,trivial⟩

private theorem d28 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x785614132301 :=
  node lb full 0x785614132301 0 [(0x46,0,0x78465614132301),(0x48,0x6857,0x78465614132301),(0x49,0x89786756,0x89674514132301),(0x4a,0x9a89786756,0x89674514132301),(0x68,0,0x68785614132301),(0x69,0x897867564736251403,0x89474656341201),(0x6a,0x9a897867564736251403,0x89474656341201),(0x89,0x897969584736251403,0x89474656341201),(0x8a,0x9a897969584736251403,0x89474656341201),(0x9a,0,0x9a785614132301)] [] []
    (by decide +kernel) ⟨d44 lb,d44 lb,d41 lb,d41 lb,d45 lb,d38 lb,d38 lb,d38 lb,d38 lb,d46 lb,trivial⟩

private theorem d27 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x465614132301 :=
  node lb full 0x465614132301 0 [(0x36,0,0x36465614132301),(0x47,0,0x47465614132301),(0x48,0x78,0x47465614132301),(0x49,0x8978,0x47465614132301),(0x4a,0x9a8978,0x47465614132301),(0x78,0,0x78465614132301),(0x79,0x89,0x78465614132301),(0x7a,0x9a89,0x78465614132301),(0x89,0x8979,0x78465614132301),(0x8a,0x9a8979,0x78465614132301),(0x9a,0x8a79,0x78465614132301)] [] []
    (by decide +kernel) ⟨d42 lb,d43 lb,d43 lb,d43 lb,d43 lb,d44 lb,d44 lb,d44 lb,d44 lb,d44 lb,d44 lb,trivial⟩

private theorem d26 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x674514132301 :=
  node lb full 0x674514132301 0 [(0x78,0x584736251403,0x78474656341201),(0x79,0x89584736251403,0x78474656341201),(0x7a,0x9a89584736251403,0x78474656341201),(0x89,0,0x89674514132301),(0x8a,0x9a,0x89674514132301),(0x9a,0x9a8a,0x89674514132301)] [] []
    (by decide +kernel) ⟨d37 lb,d37 lb,d37 lb,d41 lb,d41 lb,d41 lb,trivial⟩

private theorem d25 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x9a7856341201 :=
  node lb full 0x9a7856341201 0 [(0x46,0,0x9a784656341201),(0x48,0x6857,0x9a784656341201),(0x4a,0x8a796857,0x9a784656341201),(0x68,0x68574837,0x9a784656341201),(0x6a,0x8a7968574837,0x9a784656341201),(0x8a,0x6a594837,0x9a784656341201)] [] []
    (by decide +kernel) ⟨d40 lb,d40 lb,d40 lb,d40 lb,d40 lb,d40 lb,trivial⟩

private theorem d24 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x784656341201 :=
  node lb full 0x784656341201 0 [(0x26,0,0x78264656341201),(0x48,0,0x48784656341201),(0x49,0x8978,0x89474656341201),(0x4a,0x9a8978,0x89474656341201),(0x89,0x897969584736,0x79896745341201),(0x8a,0x9a897969584736,0x79896745341201),(0x9a,0,0x9a784656341201)] [] []
    (by decide +kernel) ⟨d36 lb,d39 lb,d38 lb,d38 lb,d33 lb,d33 lb,d40 lb,trivial⟩

private theorem d23 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x474656341201 :=
  node lb full 0x474656341201 0 [(0x26,0,0x47264656341201),(0x78,0,0x78474656341201),(0x79,0x89,0x78474656341201),(0x7a,0x9a89,0x78474656341201),(0x89,0,0x89474656341201),(0x8a,0x9a,0x89474656341201),(0x9a,0x9a8a,0x89474656341201)] [] []
    (by decide +kernel) ⟨d35 lb,d37 lb,d37 lb,d37 lb,d38 lb,d38 lb,d38 lb,trivial⟩

private theorem d22 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x264656341201 :=
  node lb full 0x264656341201 0 [(0x27,0,0x27264656341201),(0x28,0x78,0x27264656341201),(0x29,0x8978,0x27264656341201),(0x2a,0x9a8978,0x27264656341201),(0x47,0,0x47264656341201),(0x48,0x78,0x47264656341201),(0x49,0x8978,0x47264656341201),(0x4a,0x9a8978,0x47264656341201),(0x78,0,0x78264656341201),(0x79,0x89,0x78264656341201),(0x7a,0x9a89,0x78264656341201),(0x89,0x8979,0x78264656341201),(0x8a,0x9a8979,0x78264656341201),(0x9a,0x8a79,0x78264656341201)] [] [(0x24,16,16,false,[])]
    (by decide +kernel) ⟨d34 lb,d34 lb,d34 lb,d34 lb,d35 lb,d35 lb,d35 lb,d35 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,trivial⟩

private theorem d21 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x896745341201 :=
  node lb full 0x896745341201 0 [(0x79,0,0x79896745341201),(0x7a,0x9a89,0x9a786745341201),(0x9a,0x9a897a69,0x9a786745341201)] [] []
    (by decide +kernel) ⟨d33 lb,d32 lb,d32 lb,trivial⟩

private theorem d20 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x786745341201 :=
  node lb full 0x786745341201 0 [(0x9a,0,0x9a786745341201)] [] []
    (by decide +kernel) ⟨d32 lb,trivial⟩

private theorem d19 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x8967452301 :=
  node lb full 0x8967452301 0 [(0x13,0,0x896745132301),(0x15,0x3524,0x896745132301),(0x17,0x57463524,0x896745132301),(0x19,0x796857463524,0x896745132301),(0x1a,0x9a89786756453423,0x9a7856341201),(0x35,0x35241504,0x896745132301),(0x37,0x574635241504,0x896745132301),(0x39,0x7968574635241504,0x896745132301),(0x3a,0x9a897867564534231403,0x9a7856341201),(0x57,0x37261504,0x896745132301),(0x59,0x796837261504,0x896745132301),(0x5a,0x9a897867564636251403,0x9a7856341201),(0x79,0x7968594837261504,0x896745132301),(0x7a,0x9a89584736251403,0x9a7856341201),(0x9a,0x9a897a69584736251403,0x9a7856341201)] [] []
    (by decide +kernel) ⟨d31 lb,d31 lb,d31 lb,d31 lb,d25 lb,d31 lb,d31 lb,d31 lb,d25 lb,d31 lb,d31 lb,d25 lb,d31 lb,d25 lb,d25 lb,trivial⟩

private theorem d18 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6745132301 :=
  node lb full 0x6745132301 0 [(0x15,0,0x671545132301),(0x17,0x5746,0x671545132301),(0x18,0x78675645,0x785614132301),(0x19,0x8978675645,0x785614132301),(0x1a,0x9a8978675645,0x785614132301),(0x57,0,0x576745132301),(0x58,0x7867564636251403,0x784656341201),(0x59,0x897867564636251403,0x784656341201),(0x5a,0x9a897867564636251403,0x784656341201),(0x78,0x584736251403,0x784656341201),(0x79,0x89584736251403,0x784656341201),(0x7a,0x9a89584736251403,0x784656341201),(0x89,0,0x896745132301),(0x8a,0x9a,0x896745132301),(0x9a,0x9a8a,0x896745132301)] [] []
    (by decide +kernel) ⟨d29 lb,d29 lb,d28 lb,d28 lb,d28 lb,d30 lb,d24 lb,d24 lb,d24 lb,d24 lb,d24 lb,d24 lb,d31 lb,d31 lb,d31 lb,trivial⟩

private theorem d17 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x1545132301 :=
  node lb full 0x1545132301 0 [(0x67,0,0x671545132301),(0x68,0x78,0x671545132301),(0x69,0x8978,0x671545132301),(0x6a,0x9a8978,0x671545132301),(0x78,0x7868,0x671545132301),(0x79,0x897868,0x671545132301),(0x7a,0x9a897868,0x671545132301),(0x89,0x7968,0x671545132301),(0x8a,0x9a7968,0x671545132301),(0x9a,0x9a8a7968,0x671545132301)] [] [(0x16,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x18,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d29 lb,d29 lb,d29 lb,d29 lb,d29 lb,d29 lb,d29 lb,d29 lb,d29 lb,d29 lb,trivial⟩

private theorem d16 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x5614132301 :=
  node lb full 0x5614132301 0 [(0x46,0,0x465614132301),(0x47,0x6756,0x674514132301),(0x48,0x786756,0x674514132301),(0x49,0x89786756,0x674514132301),(0x4a,0x9a89786756,0x674514132301),(0x67,0x67564736251403,0x474656341201),(0x68,0x7867564736251403,0x474656341201),(0x69,0x897867564736251403,0x474656341201),(0x6a,0x9a897867564736251403,0x474656341201),(0x78,0,0x785614132301),(0x79,0x89,0x785614132301),(0x7a,0x9a89,0x785614132301),(0x89,0x8979,0x785614132301),(0x8a,0x9a8979,0x785614132301),(0x9a,0x8a79,0x785614132301)] [] []
    (by decide +kernel) ⟨d27 lb,d26 lb,d26 lb,d26 lb,d26 lb,d23 lb,d23 lb,d23 lb,d23 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,trivial⟩

private theorem d15 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4514132301 :=
  node lb full 0x4514132301 0 [(0x67,0,0x674514132301),(0x68,0x78,0x674514132301),(0x69,0x8978,0x674514132301),(0x6a,0x9a8978,0x674514132301),(0x78,0x7868,0x674514132301),(0x79,0x897868,0x674514132301),(0x7a,0x9a897868,0x674514132301),(0x89,0x7968,0x674514132301),(0x8a,0x9a7968,0x674514132301),(0x9a,0x9a8a7968,0x674514132301)] [] []
    (by decide +kernel) ⟨d26 lb,d26 lb,d26 lb,d26 lb,d26 lb,d26 lb,d26 lb,d26 lb,d26 lb,d26 lb,trivial⟩

private theorem d14 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x7856341201 :=
  node lb full 0x7856341201 0 [(0x46,0,0x784656341201),(0x48,0x6857,0x784656341201),(0x49,0x89786756,0x896745341201),(0x4a,0x9a89786756,0x896745341201),(0x68,0x68574837,0x784656341201),(0x69,0x897867564736,0x896745341201),(0x6a,0x9a897867564736,0x896745341201),(0x89,0x897969584736,0x896745341201),(0x8a,0x9a897969584736,0x896745341201),(0x9a,0,0x9a7856341201)] [] []
    (by decide +kernel) ⟨d24 lb,d24 lb,d21 lb,d21 lb,d24 lb,d21 lb,d21 lb,d21 lb,d21 lb,d25 lb,trivial⟩

private theorem d13 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x4656341201 :=
  node lb full 0x4656341201 0 [(0x26,0,0x264656341201),(0x47,0,0x474656341201),(0x48,0x78,0x474656341201),(0x49,0x8978,0x474656341201),(0x4a,0x9a8978,0x474656341201),(0x78,0,0x784656341201),(0x79,0x89,0x784656341201),(0x7a,0x9a89,0x784656341201),(0x89,0x8979,0x784656341201),(0x8a,0x9a8979,0x784656341201),(0x9a,0x8a79,0x784656341201)] [] []
    (by decide +kernel) ⟨d22 lb,d23 lb,d23 lb,d23 lb,d23 lb,d24 lb,d24 lb,d24 lb,d24 lb,d24 lb,d24 lb,trivial⟩

private theorem d12 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x6745341201 :=
  node lb full 0x6745341201 0 [(0x78,0,0x786745341201),(0x79,0x89,0x786745341201),(0x7a,0x9a89,0x786745341201),(0x89,0,0x896745341201),(0x8a,0x9a,0x896745341201),(0x9a,0x9a8a,0x896745341201)] [] []
    (by decide +kernel) ⟨d20 lb,d20 lb,d20 lb,d21 lb,d21 lb,d21 lb,trivial⟩

private theorem d11 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x67452301 :=
  node lb full 0x67452301 0 [(0x13,0,0x6745132301),(0x15,0x3524,0x6745132301),(0x17,0x57463524,0x6745132301),(0x18,0x786756453423,0x7856341201),(0x19,0x89786756453423,0x7856341201),(0x1a,0x9a89786756453423,0x7856341201),(0x35,0x35241504,0x6745132301),(0x37,0x574635241504,0x6745132301),(0x38,0x7867564534231403,0x7856341201),(0x39,0x897867564534231403,0x7856341201),(0x3a,0x9a897867564534231403,0x7856341201),(0x57,0x37261504,0x6745132301),(0x58,0x7867564636251403,0x7856341201),(0x59,0x897867564636251403,0x7856341201),(0x5a,0x9a897867564636251403,0x7856341201),(0x78,0x584736251403,0x7856341201),(0x79,0x89584736251403,0x7856341201),(0x7a,0x9a89584736251403,0x7856341201),(0x89,0,0x8967452301),(0x8a,0x9a,0x8967452301),(0x9a,0x9a8a,0x8967452301)] [] []
    (by decide +kernel) ⟨d18 lb,d18 lb,d18 lb,d14 lb,d14 lb,d14 lb,d18 lb,d18 lb,d14 lb,d14 lb,d14 lb,d18 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d19 lb,d19 lb,d19 lb,trivial⟩

private theorem d10 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x45132301 :=
  node lb full 0x45132301 0 [(0x15,0,0x1545132301),(0x16,0x5645,0x5614132301),(0x17,0x675645,0x5614132301),(0x18,0x78675645,0x5614132301),(0x19,0x8978675645,0x5614132301),(0x1a,0x9a8978675645,0x5614132301),(0x56,0x564636251403,0x4656341201),(0x57,0x67564636251403,0x4656341201),(0x58,0x7867564636251403,0x4656341201),(0x59,0x897867564636251403,0x4656341201),(0x5a,0x9a897867564636251403,0x4656341201),(0x67,0,0x6745132301),(0x68,0x78,0x6745132301),(0x69,0x8978,0x6745132301),(0x6a,0x9a8978,0x6745132301),(0x78,0x7868,0x6745132301),(0x79,0x897868,0x6745132301),(0x7a,0x9a897868,0x6745132301),(0x89,0x7968,0x6745132301),(0x8a,0x9a7968,0x6745132301),(0x9a,0x9a8a7968,0x6745132301)] [] []
    (by decide +kernel) ⟨d17 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d13 lb,d13 lb,d13 lb,d13 lb,d13 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,trivial⟩

private theorem d9 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x14132301 :=
  node lb full 0x14132301 0 [(0x45,0,0x4514132301),(0x46,0x56,0x4514132301),(0x47,0x6756,0x4514132301),(0x48,0x786756,0x4514132301),(0x49,0x89786756,0x4514132301),(0x4a,0x9a89786756,0x4514132301),(0x56,0,0x5614132301),(0x57,0x67,0x5614132301),(0x58,0x7867,0x5614132301),(0x59,0x897867,0x5614132301),(0x5a,0x9a897867,0x5614132301),(0x67,0x6757,0x5614132301),(0x68,0x786757,0x5614132301),(0x69,0x89786757,0x5614132301),(0x6a,0x9a89786757,0x5614132301),(0x78,0x6857,0x5614132301),(0x79,0x896857,0x5614132301),(0x7a,0x9a896857,0x5614132301),(0x89,0x89796857,0x5614132301),(0x8a,0x9a89796857,0x5614132301),(0x9a,0x8a796857,0x5614132301)] [] []
    (by decide +kernel) ⟨d15 lb,d15 lb,d15 lb,d15 lb,d15 lb,d15 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,trivial⟩

private theorem d8 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x56341201 :=
  node lb full 0x56341201 0 [(0x46,0,0x4656341201),(0x47,0x6756,0x6745341201),(0x48,0x786756,0x6745341201),(0x49,0x89786756,0x6745341201),(0x4a,0x9a89786756,0x6745341201),(0x67,0x67564736,0x6745341201),(0x68,0x7867564736,0x6745341201),(0x69,0x897867564736,0x6745341201),(0x6a,0x9a897867564736,0x6745341201),(0x78,0,0x7856341201),(0x79,0x89,0x7856341201),(0x7a,0x9a89,0x7856341201),(0x89,0x8979,0x7856341201),(0x8a,0x9a8979,0x7856341201),(0x9a,0x8a79,0x7856341201)] [] []
    (by decide +kernel) ⟨d13 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,trivial⟩

private theorem d7 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x45341201 :=
  node lb full 0x45341201 0 [(0x67,0,0x6745341201),(0x68,0x78,0x6745341201),(0x69,0x8978,0x6745341201),(0x6a,0x9a8978,0x6745341201),(0x78,0x7868,0x6745341201),(0x79,0x897868,0x6745341201),(0x7a,0x9a897868,0x6745341201),(0x89,0x7968,0x6745341201),(0x8a,0x9a7968,0x6745341201),(0x9a,0x9a8a7968,0x6745341201)] [] []
    (by decide +kernel) ⟨d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,trivial⟩

private theorem d6 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x452301 :=
  node lb full 0x452301 0 [(0x13,0,0x45132301),(0x15,0x3524,0x45132301),(0x16,0x56453423,0x56341201),(0x17,0x6756453423,0x56341201),(0x18,0x786756453423,0x56341201),(0x19,0x89786756453423,0x56341201),(0x1a,0x9a89786756453423,0x56341201),(0x35,0x35241504,0x45132301),(0x36,0x564534231403,0x56341201),(0x37,0x67564534231403,0x56341201),(0x38,0x7867564534231403,0x56341201),(0x39,0x897867564534231403,0x56341201),(0x3a,0x9a897867564534231403,0x56341201),(0x56,0x564636251403,0x56341201),(0x57,0x67564636251403,0x56341201),(0x58,0x7867564636251403,0x56341201),(0x59,0x897867564636251403,0x56341201),(0x5a,0x9a897867564636251403,0x56341201),(0x67,0,0x67452301),(0x68,0x78,0x67452301),(0x69,0x8978,0x67452301),(0x6a,0x9a8978,0x67452301),(0x78,0x7868,0x67452301),(0x79,0x897868,0x67452301),(0x7a,0x9a897868,0x67452301),(0x89,0x7968,0x67452301),(0x8a,0x9a7968,0x67452301),(0x9a,0x9a8a7968,0x67452301)] [] []
    (by decide +kernel) ⟨d10 lb,d10 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d10 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,trivial⟩

private theorem d5 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x132301 :=
  node lb full 0x132301 0 [(0x14,0,0x14132301),(0x15,0x45,0x14132301),(0x16,0x5645,0x14132301),(0x17,0x675645,0x14132301),(0x18,0x78675645,0x14132301),(0x19,0x8978675645,0x14132301),(0x1a,0x9a8978675645,0x14132301),(0x45,0,0x45132301),(0x46,0x56,0x45132301),(0x47,0x6756,0x45132301),(0x48,0x786756,0x45132301),(0x49,0x89786756,0x45132301),(0x4a,0x9a89786756,0x45132301),(0x56,0x5646,0x45132301),(0x57,0x675646,0x45132301),(0x58,0x78675646,0x45132301),(0x59,0x8978675646,0x45132301),(0x5a,0x9a8978675646,0x45132301),(0x67,0x5746,0x45132301),(0x68,0x785746,0x45132301),(0x69,0x89785746,0x45132301),(0x6a,0x9a89785746,0x45132301),(0x78,0x78685746,0x45132301),(0x79,0x8978685746,0x45132301),(0x7a,0x9a8978685746,0x45132301),(0x89,0x79685746,0x45132301),(0x8a,0x9a79685746,0x45132301),(0x9a,0x9a8a79685746,0x45132301)] [] []
    (by decide +kernel) ⟨d9 lb,d9 lb,d9 lb,d9 lb,d9 lb,d9 lb,d9 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,trivial⟩

private theorem d4 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x341201 :=
  node lb full 0x341201 0 [(0x45,0,0x45341201),(0x46,0x56,0x45341201),(0x47,0x6756,0x45341201),(0x48,0x786756,0x45341201),(0x49,0x89786756,0x45341201),(0x4a,0x9a89786756,0x45341201),(0x56,0,0x56341201),(0x57,0x67,0x56341201),(0x58,0x7867,0x56341201),(0x59,0x897867,0x56341201),(0x5a,0x9a897867,0x56341201),(0x67,0x6757,0x56341201),(0x68,0x786757,0x56341201),(0x69,0x89786757,0x56341201),(0x6a,0x9a89786757,0x56341201),(0x78,0x6857,0x56341201),(0x79,0x896857,0x56341201),(0x7a,0x9a896857,0x56341201),(0x89,0x89796857,0x56341201),(0x8a,0x9a89796857,0x56341201),(0x9a,0x8a796857,0x56341201)] [] []
    (by decide +kernel) ⟨d7 lb,d7 lb,d7 lb,d7 lb,d7 lb,d7 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,trivial⟩

private theorem d3 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x2301 :=
  node lb full 0x2301 0 [(0x13,0,0x132301),(0x14,0x3423,0x341201),(0x15,0x453423,0x341201),(0x16,0x56453423,0x341201),(0x17,0x6756453423,0x341201),(0x18,0x786756453423,0x341201),(0x19,0x89786756453423,0x341201),(0x1a,0x9a89786756453423,0x341201),(0x34,0x34231403,0x341201),(0x35,0x4534231403,0x341201),(0x36,0x564534231403,0x341201),(0x37,0x67564534231403,0x341201),(0x38,0x7867564534231403,0x341201),(0x39,0x897867564534231403,0x341201),(0x3a,0x9a897867564534231403,0x341201),(0x45,0,0x452301),(0x46,0x56,0x452301),(0x47,0x6756,0x452301),(0x48,0x786756,0x452301),(0x49,0x89786756,0x452301),(0x4a,0x9a89786756,0x452301),(0x56,0x5646,0x452301),(0x57,0x675646,0x452301),(0x58,0x78675646,0x452301),(0x59,0x8978675646,0x452301),(0x5a,0x9a8978675646,0x452301),(0x67,0x5746,0x452301),(0x68,0x785746,0x452301),(0x69,0x89785746,0x452301),(0x6a,0x9a89785746,0x452301),(0x78,0x78685746,0x452301),(0x79,0x8978685746,0x452301),(0x7a,0x9a8978685746,0x452301),(0x89,0x79685746,0x452301),(0x8a,0x9a79685746,0x452301),(0x9a,0x9a8a79685746,0x452301)] [] []
    (by decide +kernel) ⟨d5 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,trivial⟩

private theorem d2 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0x1201 :=
  node lb full 0x1201 0 [(0x34,0,0x341201),(0x35,0x45,0x341201),(0x36,0x5645,0x341201),(0x37,0x675645,0x341201),(0x38,0x78675645,0x341201),(0x39,0x8978675645,0x341201),(0x3a,0x9a8978675645,0x341201),(0x45,0x4535,0x341201),(0x46,0x564535,0x341201),(0x47,0x67564535,0x341201),(0x48,0x7867564535,0x341201),(0x49,0x897867564535,0x341201),(0x4a,0x9a897867564535,0x341201),(0x56,0x4635,0x341201),(0x57,0x674635,0x341201),(0x58,0x78674635,0x341201),(0x59,0x8978674635,0x341201),(0x5a,0x9a8978674635,0x341201),(0x67,0x67574635,0x341201),(0x68,0x7867574635,0x341201),(0x69,0x897867574635,0x341201),(0x6a,0x9a897867574635,0x341201),(0x78,0x68574635,0x341201),(0x79,0x8968574635,0x341201),(0x7a,0x9a8968574635,0x341201),(0x89,0x897968574635,0x341201),(0x8a,0x9a897968574635,0x341201),(0x9a,0x8a7968574635,0x341201)] [] []
    (by decide +kernel) ⟨d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,trivial⟩

private theorem d1 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 1 :=
  node lb full 1 0 [(0x12,0,0x1201),(0x13,0x23,0x1201),(0x14,0x3423,0x1201),(0x15,0x453423,0x1201),(0x16,0x56453423,0x1201),(0x17,0x6756453423,0x1201),(0x18,0x786756453423,0x1201),(0x19,0x89786756453423,0x1201),(0x1a,0x9a89786756453423,0x1201),(0x23,0,0x2301),(0x24,0x34,0x2301),(0x25,0x4534,0x2301),(0x26,0x564534,0x2301),(0x27,0x67564534,0x2301),(0x28,0x7867564534,0x2301),(0x29,0x897867564534,0x2301),(0x2a,0x9a897867564534,0x2301),(0x34,0x3424,0x2301),(0x35,0x453424,0x2301),(0x36,0x56453424,0x2301),(0x37,0x6756453424,0x2301),(0x38,0x786756453424,0x2301),(0x39,0x89786756453424,0x2301),(0x3a,0x9a89786756453424,0x2301),(0x45,0x3524,0x2301),(0x46,0x563524,0x2301),(0x47,0x67563524,0x2301),(0x48,0x7867563524,0x2301),(0x49,0x897867563524,0x2301),(0x4a,0x9a897867563524,0x2301),(0x56,0x56463524,0x2301),(0x57,0x6756463524,0x2301),(0x58,0x786756463524,0x2301),(0x59,0x89786756463524,0x2301),(0x5a,0x9a89786756463524,0x2301),(0x67,0x57463524,0x2301),(0x68,0x7857463524,0x2301),(0x69,0x897857463524,0x2301),(0x6a,0x9a897857463524,0x2301),(0x78,0x786857463524,0x2301),(0x79,0x89786857463524,0x2301),(0x7a,0x9a89786857463524,0x2301),(0x89,0x796857463524,0x2301),(0x8a,0x9a796857463524,0x2301),(0x9a,0x9a8a796857463524,0x2301)] [] []
    (by decide +kernel) ⟨d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,trivial⟩

private theorem d0 (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0 :=
  node lb full 0 0 [(1,0,1),(2,0x12,1),(3,0x2312,1),(4,0x342312,1),(5,0x45342312,1),(6,0x5645342312,1),(7,0x675645342312,1),(8,0x78675645342312,1),(9,0x8978675645342312,1),(0xa,0x9a8978675645342312,1),(0x12,0x1202,1),(0x13,0x231202,1),(0x14,0x34231202,1),(0x15,0x4534231202,1),(0x16,0x564534231202,1),(0x17,0x67564534231202,1),(0x18,0x7867564534231202,1),(0x19,0x897867564534231202,1),(0x1a,0x9a897867564534231202,1),(0x23,0x1302,1),(0x24,0x341302,1),(0x25,0x45341302,1),(0x26,0x5645341302,1),(0x27,0x675645341302,1),(0x28,0x78675645341302,1),(0x29,0x8978675645341302,1),(0x2a,0x9a8978675645341302,1),(0x34,0x34241302,1),(0x35,0x4534241302,1),(0x36,0x564534241302,1),(0x37,0x67564534241302,1),(0x38,0x7867564534241302,1),(0x39,0x897867564534241302,1),(0x3a,0x9a897867564534241302,1),(0x45,0x35241302,1),(0x46,0x5635241302,1),(0x47,0x675635241302,1),(0x48,0x78675635241302,1),(0x49,0x8978675635241302,1),(0x4a,0x9a8978675635241302,1),(0x56,0x564635241302,1),(0x57,0x67564635241302,1),(0x58,0x7867564635241302,1),(0x59,0x897867564635241302,1),(0x5a,0x9a897867564635241302,1),(0x67,0x574635241302,1),(0x68,0x78574635241302,1),(0x69,0x8978574635241302,1),(0x6a,0x9a8978574635241302,1),(0x78,0x7868574635241302,1),(0x79,0x897868574635241302,1),(0x7a,0x9a897868574635241302,1),(0x89,0x7968574635241302,1),(0x8a,0x9a7968574635241302,1),(0x9a,0x9a8a7968574635241302,1)] [] []
    (by decide +kernel) ⟨d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,trivial⟩

theorem certificate (lb : PinCuts.Costs 11 5 22) : Excludes 11 5 22 0 := d0 lb
open LayerCuts

theorem eleven (gs : Net (Fin 11)) (out : List (Fin 11)) (nd : out.Nodup)
    (len : out.length = 5) (ok : Selects gs out) : 23 ≤ gs.length := by
  have h := singleton gs out nd ok
  rw [len] at h
  have rich : Rich (Layer 5) (List.finRange 11) 5 := by
    intro b hb l _
    exact ⟨fun i => decide (i ∈ b),⟨b,hb,l,by simp⟩,by simp⟩
  have en : EnumW 11 := by decide +kernel
  exact PinCuts.m11 Order9.certificate certificate false _ _ gs en.1 List.length_finRange rich
    (fun i hi => (hi (en.2 i)).elim) h

theorem lower28 (gs : Net (Fin 13)) (out : List (Fin 13)) (nd : out.Nodup)
    (len : out.length = 6) (ok : Selects gs out) : 28 ≤ gs.length :=
  PathBounds.fromBound 28 (PinCuts.plus28 Order9.certificate certificate) gs out nd len ok

#print axioms certificate
#print axioms eleven
#print axioms lower28

end Order11

/-! A 23-comparator network selecting five winners on eleven wires. -/
namespace Routes23
open Packed LayerCuts

def p : N 11 := [(0,1),(2,3),(1,3),(1,4),(5,6),(7,8),(6,8),(4,8),(4,9),
  (6,10),(1,6),(3,10),(3,6),(3,4),(6,9),(4,6),(0,4),(4,6),(2,4),(4,6),
  (4,5),(5,6),(5,7)]
def winners : List (W 11) := [6,7,8,9,10]

theorem shape : p.length = 23 ∧ winners.Nodup ∧ winners.length = 5 ∧
    ∀ i : W 11, (path false i p).2 = 2 ∧ (path true i p).2 ≤ 3 := by decide +kernel

theorem correct : Selects p winners := by
  have good : ∀ i j : W 11, i ∉ winners → j ∈ winners →
      source (eval (allBits 11) p) i j = 0 := by decide +kernel
  intro x i j hi hj h
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,lt,eq⟩ := encode x
  have member : View 11 (eval (allBits 11) p) (run p x) := by
    rw [evalView]
    exact ⟨x,⟨z,lt,by simp only [allBits,Nat.testBit_two_pow_sub_one,lt,decide_true],eq⟩,rfl⟩
  obtain ⟨w,l,on,e⟩ := member
  have a := (sourceBit (eval (allBits 11) p) i j w).mpr
    ⟨l,on,by rw [e]; exact h,by rw [e]; exact Bool.eq_false_iff.mpr bad⟩
  simp [good i j hi hj] at a

theorem layer : Collapses p (Layer 5) :=
  singleton p winners shape.2.1 correct

#print axioms shape
#print axioms correct
#print axioms layer
end Routes23
