import PinEleven

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Order13
open Packed

private def pairs : List Nat := [1,2,3,4,5,6,7,8,9,0xa,0xb,0xc,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x23,0x24,0x25,0x26,0x27,0x28,0x29,0x2a,0x2b,0x2c,0x34,0x35,0x36,0x37,0x38,0x39,0x3a,0x3b,0x3c,0x45,0x46,0x47,0x48,0x49,0x4a,0x4b,0x4c,0x56,0x57,0x58,0x59,0x5a,0x5b,0x5c,0x67,0x68,0x69,0x6a,0x6b,0x6c,0x78,0x79,0x7a,0x7b,0x7c,0x89,0x8a,0x8b,0x8c,0x9a,0x9b,0x9c,0xab,0xac,0xbc]
private theorem full : Complete 13 pairs := by decide +kernel

private theorem d1585 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a03363a166a343cacbc9a3868785614132301 :=
  node lb full 0x4a03363a166a343cacbc9a3868785614132301 2 [] [] [(0x34,0,0,false,[]),(0x36,0,0,false,[]),(0x46,20,20,true,[6])]
    (by decide +kernel) trivial

private theorem d1584 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x446488c8a4a166aacbc9a68785614132301 :=
  node lb full 0x446488c8a4a166aacbc9a68785614132301 2 [] [] [(0x38,0,2,false,[2]),(0x46,0,0,false,[]),(0x48,0,0,false,[]),(0x68,20,20,true,[8])]
    (by decide +kernel) trivial

private theorem d1583 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x446488c3a4a166aacbc9a68785614132301 :=
  node lb full 0x446488c3a4a166aacbc9a68785614132301 2 [] [] [(0x34,16,16,true,[4]),(0x36,16,16,false,[]),(0x38,0,2,false,[2]),(0x46,0,0,false,[]),(0x48,0,0,false,[]),(0x68,20,20,true,[8])]
    (by decide +kernel) trivial

private theorem d1582 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x33634488c3a166aacbc9a68785614132301 :=
  node lb full 0x33634488c3a166aacbc9a68785614132301 2 [] [] [(0x34,0,0,false,[]),(0x36,0,0,false,[]),(0x46,20,20,true,[6,8]),(0x48,5,23,false,[5])]
    (by decide +kernel) trivial

private theorem d1581 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x336388c343a166aacbc9a68785614132301 :=
  node lb full 0x336388c343a166aacbc9a68785614132301 2 [(0x48,0,0x4a03363a166a343cacbc9a3868785614132301)] [] [(0x36,0,0,false,[]),(0x38,0,0,false,[]),(0x68,20,20,true,[4,8])]
    (by decide +kernel) ⟨d1585 lb,trivial⟩

private theorem d1580 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x336344a166a3cacbc9a3868785614132301 :=
  node lb full 0x336344a166a3cacbc9a3868785614132301 2 [(0x4a,0,0x4a03363a166a343cacbc9a3868785614132301)] [] [(0x34,0,0,false,[]),(0x36,0,0,false,[]),(0x46,20,20,true,[6,10])]
    (by decide +kernel) ⟨d1585 lb,trivial⟩

private theorem d1579 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3536343a166a3cacbc9a3868785614132301 :=
  node lb full 0x3536343a166a3cacbc9a3868785614132301 0 [] [] [(0x4a,0,1,false,[0]),(0x56,5,5,false,[]),(0x5a,5,5,false,[]),(0x6a,20,20,true,[4,10])]
    (by decide +kernel) trivial

private theorem d1578 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a363a166a343cacbc9a3868785614132301 :=
  node lb full 0x4a363a166a343cacbc9a3868785614132301 0 [(3,0,0x4a03363a166a343cacbc9a3868785614132301),(0x23,0x1202,0x4a03363a166a343cacbc9a3868785614132301),(0x35,0x231202,0x4a03363a166a343cacbc9a3868785614132301),(0x37,0x231202,0x4a03363a166a343cacbc9a3868785614132301),(0x39,0x231202,0x4a03363a166a343cacbc9a3868785614132301),(0x3b,0x231202,0x4a03363a166a343cacbc9a3868785614132301)] [] [(0x46,20,20,true,[6])]
    (by decide +kernel) ⟨d1585 lb,d1585 lb,d1585 lb,d1585 lb,d1585 lb,d1585 lb,trivial⟩

private theorem d1577 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3363a166a343cacbc9a3868785614132301 :=
  node lb full 0x3363a166a343cacbc9a3868785614132301 2 [(0x4a,0,0x4a03363a166a343cacbc9a3868785614132301)] [] [(0x36,0,0,false,[]),(0x3a,0,0,false,[]),(0x6a,20,20,true,[4,10])]
    (by decide +kernel) ⟨d1585 lb,trivial⟩

private theorem d1576 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4638488a8c166aacbc9a68785614132301 :=
  node lb full 0x4638488a8c166aacbc9a68785614132301 0 [] [] [(4,0,1,true,[10]),(0x24,2,3,true,[10]),(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3a,0,1,false,[0]),(0x6a,20,20,true,[10])]
    (by decide +kernel) trivial

private theorem d1575 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4464a488c166aacbc9a68785614132301 :=
  node lb full 0x4464a488c166aacbc9a68785614132301 2 [(0x3a,0x34,0x33634488c3a166aacbc9a68785614132301)] [] [(0x38,5,23,false,[5]),(0x46,0,0,false,[]),(0x4a,0,0,false,[]),(0x6a,20,20,true,[8,10]),(0x8a,5,23,false,[5])]
    (by decide +kernel) ⟨d1582 lb,trivial⟩

private theorem d1574 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x463a4a488c166aacbc9a68785614132301 :=
  node lb full 0x463a4a488c166aacbc9a68785614132301 0 [(4,0x34,0x33634488c3a166aacbc9a68785614132301),(0x24,0x341202,0x33634488c3a166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,20,20,true,[6,8]),(0x38,0,2,false,[0,2])]
    (by decide +kernel) ⟨d1582 lb,d1582 lb,trivial⟩

private theorem d1573 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x446488c4a166aacbc9a68785614132301 :=
  node lb full 0x446488c4a166aacbc9a68785614132301 2 [(0x38,0x34,0x336344a166a3cacbc9a3868785614132301),(0x3a,0,0x446488c3a4a166aacbc9a68785614132301),(0x8a,0,0x446488c8a4a166aacbc9a68785614132301)] [] [(0x46,0,0,false,[]),(0x48,0,0,false,[]),(0x68,20,20,true,[8,10])]
    (by decide +kernel) ⟨d1580 lb,d1583 lb,d1584 lb,trivial⟩

private theorem d1572 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4638488c4a166aacbc9a68785614132301 :=
  node lb full 0x4638488c4a166aacbc9a68785614132301 0 [(4,0x34,0x336344a166a3cacbc9a3868785614132301),(0x24,0x341202,0x336344a166a3cacbc9a3868785614132301)] [] [(0x34,16,16,false,[]),(0x36,20,20,true,[6,10]),(0x3a,0,2,false,[0,2])]
    (by decide +kernel) ⟨d1580 lb,d1580 lb,trivial⟩

private theorem d1571 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x46488c8a4a166aacbc9a68785614132301 :=
  node lb full 0x46488c8a4a166aacbc9a68785614132301 0 [(4,0,0x446488c8a4a166aacbc9a68785614132301),(0x24,0x1202,0x446488c8a4a166aacbc9a68785614132301)] [] [(0x38,0,2,false,[0,2]),(0x68,20,20,true,[8])]
    (by decide +kernel) ⟨d1584 lb,d1584 lb,trivial⟩

private theorem d1570 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x46488c3a4a166aacbc9a68785614132301 :=
  node lb full 0x46488c3a4a166aacbc9a68785614132301 0 [(4,0,0x446488c3a4a166aacbc9a68785614132301),(0x24,0x1202,0x446488c3a4a166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x38,0,2,false,[0,2]),(0x68,20,20,true,[8])]
    (by decide +kernel) ⟨d1583 lb,d1583 lb,trivial⟩

private theorem d1569 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3634488c3a166aacbc9a68785614132301 :=
  node lb full 0x3634488c3a166aacbc9a68785614132301 0 [(3,0,0x33634488c3a166aacbc9a68785614132301),(0x23,0x1202,0x33634488c3a166aacbc9a68785614132301)] [] [(0x35,5,23,true,[8]),(0x37,21,7,true,[8]),(0x39,9,27,true,[8]),(0x3b,25,11,true,[8]),(0x46,20,20,true,[6,8]),(0x48,5,23,false,[5])]
    (by decide +kernel) ⟨d1582 lb,d1582 lb,trivial⟩

private theorem d1568 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x36388c343a166aacbc9a68785614132301 :=
  node lb full 0x36388c343a166aacbc9a68785614132301 0 [(3,0,0x336388c343a166aacbc9a68785614132301),(0x23,0x1202,0x336388c343a166aacbc9a68785614132301),(0x35,0x231202,0x336388c343a166aacbc9a68785614132301),(0x37,0x231202,0x336388c343a166aacbc9a68785614132301),(0x39,0x231202,0x336388c343a166aacbc9a68785614132301),(0x3b,0x231202,0x336388c343a166aacbc9a68785614132301),(0x48,0,0x4a363a166a343cacbc9a3868785614132301)] [] [(0x68,20,20,true,[4,8])]
    (by decide +kernel) ⟨d1581 lb,d1581 lb,d1581 lb,d1581 lb,d1581 lb,d1581 lb,d1578 lb,trivial⟩

private theorem d1567 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x36344a166a3cacbc9a3868785614132301 :=
  node lb full 0x36344a166a3cacbc9a3868785614132301 0 [(3,0,0x336344a166a3cacbc9a3868785614132301),(0x23,0x1202,0x336344a166a3cacbc9a3868785614132301),(0x35,0x231202,0x336344a166a3cacbc9a3868785614132301),(0x37,0x231202,0x336344a166a3cacbc9a3868785614132301),(0x39,0x231202,0x336344a166a3cacbc9a3868785614132301),(0x3b,0x231202,0x336344a166a3cacbc9a3868785614132301),(0x4a,0,0x4a363a166a343cacbc9a3868785614132301)] [] [(0x46,20,20,true,[6,10])]
    (by decide +kernel) ⟨d1580 lb,d1580 lb,d1580 lb,d1580 lb,d1580 lb,d1580 lb,d1578 lb,trivial⟩

private theorem d1566 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x36343a166a3cacbc9a3868785614132301 :=
  node lb full 0x36343a166a3cacbc9a3868785614132301 0 [(0x35,0,0x3536343a166a3cacbc9a3868785614132301),(0x37,0,0x3536343a166a3cacbc9a3868785614132301),(0x39,0,0x3536343a166a3cacbc9a3868785614132301),(0x3b,0,0x3536343a166a3cacbc9a3868785614132301)] [] [(3,0,1,true,[10]),(0x23,2,3,true,[10]),(0x4a,0,1,false,[0]),(0x6a,20,20,true,[4,10])]
    (by decide +kernel) ⟨d1579 lb,d1579 lb,d1579 lb,d1579 lb,trivial⟩

private theorem d1565 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x363a166a343cacbc9a3868785614132301 :=
  node lb full 0x363a166a343cacbc9a3868785614132301 0 [(3,0,0x3363a166a343cacbc9a3868785614132301),(0x23,0x1202,0x3363a166a343cacbc9a3868785614132301),(0x35,0x231202,0x3363a166a343cacbc9a3868785614132301),(0x37,0x231202,0x3363a166a343cacbc9a3868785614132301),(0x39,0x231202,0x3363a166a343cacbc9a3868785614132301),(0x3b,0x231202,0x3363a166a343cacbc9a3868785614132301),(0x4a,0,0x4a363a166a343cacbc9a3868785614132301)] [] [(0x6a,20,20,true,[4,10])]
    (by decide +kernel) ⟨d1577 lb,d1577 lb,d1577 lb,d1577 lb,d1577 lb,d1577 lb,d1578 lb,trivial⟩

private theorem d1564 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a36166a343cacbc9a3868785614132301 :=
  node lb full 0x4a36166a343cacbc9a3868785614132301 0 [] [] [(0x34,4,4,false,[]),(0x46,20,20,true,[6])]
    (by decide +kernel) trivial

private theorem d1563 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cac3bbc3a3989353715576745132301 :=
  node lb full 0x9cac3bbc3a3989353715576745132301 0 [] [] [(0x19,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x59,8,9,false,[8]),(0x5a,26,26,true,[10]),(0x5b,10,10,true,[11]),(0x9a,24,24,false,[]),(0x9b,24,24,false,[]),(0xab,10,11,false,[10])]
    (by decide +kernel) trivial

private theorem d1562 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a9c3bbc3a3989353715576745132301 :=
  node lb full 0x9a9c3bbc3a3989353715576745132301 0 [] [] [(0x19,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x59,26,26,true,[9,10]),(0x5a,8,9,false,[8]),(0x5b,10,10,true,[11]),(0x9b,10,11,false,[9])]
    (by decide +kernel) trivial

private theorem d1561 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x46488a8c166aacbc9a68785614132301 :=
  node lb full 0x46488a8c166aacbc9a68785614132301 0 [(0x38,0,0x4638488a8c166aacbc9a68785614132301)] [] [(4,0,1,true,[10]),(0x24,2,3,true,[10]),(0x3a,0,1,false,[0]),(0x6a,20,20,true,[8,10]),(0x8a,0,1,false,[0])]
    (by decide +kernel) ⟨d1576 lb,trivial⟩

private theorem d1560 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x38488a8c166aacbc9a68785614132301 :=
  node lb full 0x38488a8c166aacbc9a68785614132301 0 [(0x46,0,0x4638488a8c166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3a,0,1,false,[0]),(0x6a,20,20,true,[10])]
    (by decide +kernel) ⟨d1576 lb,trivial⟩

private theorem d1559 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x464a488c166aacbc9a68785614132301 :=
  node lb full 0x464a488c166aacbc9a68785614132301 0 [(4,0,0x4464a488c166aacbc9a68785614132301),(0x24,0x1202,0x4464a488c166aacbc9a68785614132301),(0x3a,0,0x463a4a488c166aacbc9a68785614132301)] [] [(0x38,5,23,false,[5]),(0x6a,20,20,true,[8,10]),(0x8a,5,23,false,[5])]
    (by decide +kernel) ⟨d1575 lb,d1575 lb,d1574 lb,trivial⟩

private theorem d1558 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a4a488c166aacbc9a68785614132301 :=
  node lb full 0x3a4a488c166aacbc9a68785614132301 0 [(0x46,0,0x463a4a488c166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,4,false,[]),(0x38,0,2,false,[0,2])]
    (by decide +kernel) ⟨d1574 lb,trivial⟩

private theorem d1557 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x46488c4a166aacbc9a68785614132301 :=
  node lb full 0x46488c4a166aacbc9a68785614132301 0 [(4,0,0x446488c4a166aacbc9a68785614132301),(0x24,0x1202,0x446488c4a166aacbc9a68785614132301),(0x38,0,0x4638488c4a166aacbc9a68785614132301),(0x3a,0,0x46488c3a4a166aacbc9a68785614132301),(0x8a,0,0x46488c8a4a166aacbc9a68785614132301)] [] [(0x68,20,20,true,[8,10])]
    (by decide +kernel) ⟨d1573 lb,d1573 lb,d1572 lb,d1570 lb,d1571 lb,trivial⟩

private theorem d1556 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x38488c4a166aacbc9a68785614132301 :=
  node lb full 0x38488c4a166aacbc9a68785614132301 0 [(0x46,0,0x4638488c4a166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,4,false,[]),(0x3a,0,2,false,[0,2])]
    (by decide +kernel) ⟨d1572 lb,trivial⟩

private theorem d1555 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c8a4a166aacbc9a68785614132301 :=
  node lb full 0x488c8a4a166aacbc9a68785614132301 0 [(0x46,0,0x46488c8a4a166aacbc9a68785614132301)] [] [(0x38,0,2,false,[0,2]),(0x68,20,20,true,[8])]
    (by decide +kernel) ⟨d1571 lb,trivial⟩

private theorem d1554 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c3a4a166aacbc9a68785614132301 :=
  node lb full 0x488c3a4a166aacbc9a68785614132301 0 [(0x46,0,0x46488c3a4a166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x38,0,2,false,[0,2]),(0x68,20,20,true,[8])]
    (by decide +kernel) ⟨d1570 lb,trivial⟩

private theorem d1553 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x46488c3a166aacbc9a68785614132301 :=
  node lb full 0x46488c3a166aacbc9a68785614132301 0 [] [] [(0x34,4,4,false,[]),(0x36,20,20,true,[6,8]),(0x38,5,23,false,[5])]
    (by decide +kernel) trivial

private theorem d1552 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x34488c3a166aacbc9a68785614132301 :=
  node lb full 0x34488c3a166aacbc9a68785614132301 0 [(0x36,0,0x3634488c3a166aacbc9a68785614132301)] [] [(0x46,20,20,true,[6,8]),(0x48,5,23,false,[5])]
    (by decide +kernel) ⟨d1569 lb,trivial⟩

private theorem d1551 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x388c343a166aacbc9a68785614132301 :=
  node lb full 0x388c343a166aacbc9a68785614132301 0 [(0x36,0,0x36388c343a166aacbc9a68785614132301),(0x48,0x5646,0x4a36166a343cacbc9a3868785614132301)] [] [(0x68,20,20,true,[4,8])]
    (by decide +kernel) ⟨d1568 lb,d1564 lb,trivial⟩

private theorem d1550 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c48343a166aacbc9a68785614132301 :=
  node lb full 0x4c48343a166aacbc9a68785614132301 0 [(0x34,0x5646,0x4a36166a343cacbc9a3868785614132301),(0x36,0,0x4a36166a343cacbc9a3868785614132301)] [] [(0x46,16,4,false,[])]
    (by decide +kernel) ⟨d1564 lb,d1564 lb,trivial⟩

private theorem d1549 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c36343a166aacbc9a68785614132301 :=
  node lb full 0x8c36343a166aacbc9a68785614132301 0 [(0x48,0,0x4a36166a343cacbc9a3868785614132301)] [] [(0x38,4,4,false,[]),(0x68,20,20,true,[4,8])]
    (by decide +kernel) ⟨d1564 lb,trivial⟩

private theorem d1548 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4836343a166aacbc9a68785614132301 :=
  node lb full 0x4836343a166aacbc9a68785614132301 0 [(0x4c,0,0x4a36166a343cacbc9a3868785614132301)] [] [(0x34,4,4,false,[]),(0x46,20,20,true,[6])]
    (by decide +kernel) ⟨d1564 lb,trivial⟩

private theorem d1547 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac464a166aacbc9a3868785614132301 :=
  node lb full 0xac464a166aacbc9a3868785614132301 0 [(0x3a,0x34,0x4a36166a343cacbc9a3868785614132301)] [] [(0x34,4,4,false,[]),(0x36,20,20,true,[6]),(0x4a,4,4,false,[]),(0x6a,20,20,true,[10])]
    (by decide +kernel) ⟨d1564 lb,trivial⟩

private theorem d1546 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x463a4a166aacbc9a3868785614132301 :=
  node lb full 0x463a4a166aacbc9a3868785614132301 0 [(0x3c,0x34,0x4a36166a343cacbc9a3868785614132301)] [] [(0x34,4,4,false,[]),(0x36,20,20,true,[6])]
    (by decide +kernel) ⟨d1564 lb,trivial⟩

private theorem d1545 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x464a166a3cacbc9a3868785614132301 :=
  node lb full 0x464a166a3cacbc9a3868785614132301 0 [(0x3a,0x34,0x4a36166a343cacbc9a3868785614132301)] [] [(0x34,4,4,false,[]),(0x36,20,20,true,[6,10])]
    (by decide +kernel) ⟨d1564 lb,trivial⟩

private theorem d1544 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a4a166a3cacbc9a3868785614132301 :=
  node lb full 0x3a4a166a3cacbc9a3868785614132301 0 [(0x34,0x5646,0x4a36166a343cacbc9a3868785614132301),(0x46,0x34,0x4a36166a343cacbc9a3868785614132301)] [] [(0x36,16,4,false,[])]
    (by decide +kernel) ⟨d1564 lb,d1564 lb,trivial⟩

private theorem d1543 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x344a166a3cacbc9a3868785614132301 :=
  node lb full 0x344a166a3cacbc9a3868785614132301 0 [(0x36,0,0x36344a166a3cacbc9a3868785614132301),(0x4a,0x5646,0x4a36166a343cacbc9a3868785614132301)] [] [(0x46,20,20,true,[6,10])]
    (by decide +kernel) ⟨d1567 lb,d1564 lb,trivial⟩

private theorem d1542 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343a166a3cacbc9a3868785614132301 :=
  node lb full 0x343a166a3cacbc9a3868785614132301 0 [(0x36,0,0x36343a166a3cacbc9a3868785614132301)] [] [(0x4a,0,1,false,[0]),(0x6a,20,20,true,[4,10])]
    (by decide +kernel) ⟨d1566 lb,trivial⟩

private theorem d1541 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a3a6a343cacbc9a3868785614132301 :=
  node lb full 0x4a3a6a343cacbc9a3868785614132301 0 [(0x16,0x5646,0x4a36166a343cacbc9a3868785614132301)] [] [(0x36,16,18,false,[]),(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1564 lb,trivial⟩

private theorem d1540 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a166a343cacbc9a3868785614132301 :=
  node lb full 0x4a166a343cacbc9a3868785614132301 0 [(0x34,0x5646,0x4a36166a343cacbc9a3868785614132301),(0x36,0,0x4a36166a343cacbc9a3868785614132301)] [] [(0x46,16,4,false,[])]
    (by decide +kernel) ⟨d1564 lb,d1564 lb,trivial⟩

private theorem d1539 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a166a343cacbc9a3868785614132301 :=
  node lb full 0x3a166a343cacbc9a3868785614132301 0 [(0x36,0,0x363a166a343cacbc9a3868785614132301),(0x4a,0x5646,0x4a36166a343cacbc9a3868785614132301)] [] [(0x6a,20,20,true,[4,10])]
    (by decide +kernel) ⟨d1565 lb,d1564 lb,trivial⟩

private theorem d1538 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x36166a343cacbc9a3868785614132301 :=
  node lb full 0x36166a343cacbc9a3868785614132301 0 [(0x4a,0,0x4a36166a343cacbc9a3868785614132301)] [] [(0x3a,4,4,false,[]),(0x6a,20,20,true,[4,10])]
    (by decide +kernel) ⟨d1564 lb,trivial⟩

private theorem d1537 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a6a36343cacbc9a3868785614132301 :=
  node lb full 0x4a6a36343cacbc9a3868785614132301 0 [] [] [(0x36,5,6,false,[3,5]),(0x46,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1536 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c68388cbc483a8a9a78465614132301 :=
  node lb full 0x6c68388cbc483a8a9a78465614132301 0 [] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x46,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1535 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac5a1aacbc3a398937576745132301 :=
  node lb full 0xac5a1aacbc3a398937576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x5a,24,24,true,[9]),(0x9a,11,12,false,[1,11])]
    (by decide +kernel) trivial

private theorem d1534 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x599a199cbc3a398937576745132301 :=
  node lb full 0x599a199cbc3a398937576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x19,26,26,true,[10]),(0x9a,4,4,false,[4])]
    (by decide +kernel) trivial

private theorem d1533 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a599cbc1a3a398937576745132301 :=
  node lb full 0x9a599cbc1a3a398937576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x59,26,26,false,[])]
    (by decide +kernel) trivial

private theorem d1532 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c5c9c9bab13398937576745132301 :=
  node lb full 0x3c5c9c9bab13398937576745132301 0 [] [] [(0x13,28,28,false,[]),(0x15,0,1,false,[0,1]),(0x35,4,5,false,[3,4])]
    (by decide +kernel) trivial

private theorem d1531 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x353c9c9bab13398937576745132301 :=
  node lb full 0x353c9c9bab13398937576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,28,28,true,[12]),(0x5c,4,4,false,[4])]
    (by decide +kernel) trivial

private theorem d1530 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c9c599bab13398937576745132301 :=
  node lb full 0x3c9c599bab13398937576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x35,4,5,false,[3,4])]
    (by decide +kernel) trivial

private theorem d1529 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c39599bab13398937576745132301 :=
  node lb full 0x3c39599bab13398937576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,4,5,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1528 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a599cbc3a13398937576745132301 :=
  node lb full 0x9a599cbc3a13398937576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x59,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d1527 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x59797c3c3b9bab8915576745132301 :=
  node lb full 0x59797c3c3b9bab8915576745132301 0 [] [] [(0x15,24,24,false,[]),(0x17,0,1,false,[0,1]),(0x57,8,9,false,[5,8])]
    (by decide +kernel) trivial

private theorem d1526 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x59577c3c3b9bab8915576745132301 :=
  node lb full 0x59577c3c3b9bab8915576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x19,24,24,false,[]),(0x79,20,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1525 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c79593c3b9bab8915576745132301 :=
  node lb full 0x7c79593c3b9bab8915576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x17,24,24,false,[]),(0x57,8,9,false,[5,8])]
    (by decide +kernel) trivial

private theorem d1524 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c7c7bab5a39598915576745132301 :=
  node lb full 0x3c7c7bab5a39598915576745132301 0 [] [] [(0x13,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1523 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c3c3bab5a39598915576745132301 :=
  node lb full 0x7c3c3bab5a39598915576745132301 0 [] [] [(0x17,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1522 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c9c5c5b9bab893715576745132301 :=
  node lb full 0x3c9c5c5b9bab893715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x19,28,28,false,[1]),(0x39,8,9,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1521 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x393c5c5b9bab893715576745132301 :=
  node lb full 0x393c5c5b9bab893715576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x19,24,24,false,[]),(0x9c,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1520 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3c39599bab893715576745132301 :=
  node lb full 0xbc3c39599bab893715576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x1b,24,24,false,[]),(0x5b,8,9,false,[5,8])]
    (by decide +kernel) trivial

private theorem d1519 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c9c3c3b9bab893715576745132301 :=
  node lb full 0x5c9c3c3b9bab893715576745132301 0 [] [] [(0x15,24,24,false,[]),(0x19,28,28,false,[1]),(0x59,8,9,false,[5,8])]
    (by decide +kernel) trivial

private theorem d1518 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x595c3c3b9bab893715576745132301 :=
  node lb full 0x595c3c3b9bab893715576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x19,24,24,false,[]),(0x9c,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1517 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c593c3b9bab893715576745132301 :=
  node lb full 0x9c593c3b9bab893715576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x19,24,24,false,[]),(0x59,8,9,false,[5,8])]
    (by decide +kernel) trivial

private theorem d1516 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c5c5b399bab893715576745132301 :=
  node lb full 0x9c5c5b399bab893715576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x19,24,24,false,[]),(0x39,8,9,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1515 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5c59399bab893715576745132301 :=
  node lb full 0xbc5c59399bab893715576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x1b,24,24,false,[]),(0x3b,8,9,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1514 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x353c9c9bab59893715576745132301 :=
  node lb full 0x353c9c9bab59893715576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,24,24,false,[]),(0x5c,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1513 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac3aacbc5a59893715576745132301 :=
  node lb full 0xac3aacbc5a59893715576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x1a,24,24,true,[9]),(0x9a,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1512 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a9a9cbc5a59893715576745132301 :=
  node lb full 0x3a9a9cbc5a59893715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x39,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1511 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c9c9bab5a59893715576745132301 :=
  node lb full 0x3c9c9bab5a59893715576745132301 0 [] [] [(0x13,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1510 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c3c3bab5a59893715576745132301 :=
  node lb full 0x9c3c3bab5a59893715576745132301 0 [] [] [(0x19,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1509 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x399cbc3a5a59893715576745132301 :=
  node lb full 0x399cbc3a5a59893715576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x19,24,24,false,[]),(0x9a,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d1508 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc3b3a5a59893715576745132301 :=
  node lb full 0x9cbc3b3a5a59893715576745132301 0 [] [] [(0x19,24,24,false,[]),(0x9a,11,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1507 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9b3b3a5a59893715576745132301 :=
  node lb full 0x9c9b3b3a5a59893715576745132301 0 [] [] [(0x1c,24,24,false,[]),(0xac,11,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1506 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc5a3959893715576745132301 :=
  node lb full 0x3cacbc5a3959893715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x3a,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1505 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3b3a5a3959893715576745132301 :=
  node lb full 0xbc3b3a5a3959893715576745132301 0 [] [] [(0xac,11,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1504 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc5b3a3959893715576745132301 :=
  node lb full 0xacbc5b3a3959893715576745132301 0 [] [] [(0x1a,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1503 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacab5b3a3959893715576745132301 :=
  node lb full 0xacab5b3a3959893715576745132301 0 [] [] [(0x1c,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1502 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x355c9c9bab39893715576745132301 :=
  node lb full 0x355c9c9bab39893715576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,24,24,false,[]),(0x5c,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1501 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac5aacbc3a39893715576745132301 :=
  node lb full 0xac5aacbc3a39893715576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x1a,24,24,true,[9]),(0x9a,11,12,false,[5,11])]
    (by decide +kernel) trivial

private theorem d1500 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a9a9cbc3a39893715576745132301 :=
  node lb full 0x5a9a9cbc3a39893715576745132301 0 [] [] [(0x15,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x59,11,12,false,[5,11])]
    (by decide +kernel) trivial

private theorem d1499 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c9c9bab3a39893715576745132301 :=
  node lb full 0x5c9c9bab3a39893715576745132301 0 [] [] [(0x15,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1498 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c5c5bab3a39893715576745132301 :=
  node lb full 0x9c5c5bab3a39893715576745132301 0 [] [] [(0x19,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1497 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x599cbc5a3a39893715576745132301 :=
  node lb full 0x599cbc5a3a39893715576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x19,24,24,false,[]),(0x9a,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d1496 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc5b5a3a39893715576745132301 :=
  node lb full 0x9cbc5b5a3a39893715576745132301 0 [] [] [(0x19,24,24,false,[]),(0x9a,11,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1495 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9b5b5a3a39893715576745132301 :=
  node lb full 0x9c9b5b5a3a39893715576745132301 0 [] [] [(0x1c,24,24,false,[]),(0xac,11,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1494 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5cacbc593a39893715576745132301 :=
  node lb full 0x5cacbc593a39893715576745132301 0 [] [] [(0x15,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x5a,11,12,false,[5,11])]
    (by decide +kernel) trivial

private theorem d1493 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbcac5b593a39893715576745132301 :=
  node lb full 0xbcac5b593a39893715576745132301 0 [] [] [(0x1b,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1492 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacab5b593a39893715576745132301 :=
  node lb full 0xacab5b593a39893715576745132301 0 [] [] [(0x1c,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1491 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5b5a593a39893715576745132301 :=
  node lb full 0xbc5b5a593a39893715576745132301 0 [] [] [(0xac,11,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1490 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac8c8b3b3a9a583715576745132301 :=
  node lb full 0xac8c8b3b3a9a583715576745132301 0 [] [] [(0x1a,25,25,false,[])]
    (by decide +kernel) trivial

private theorem d1489 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc8a3b3a9a583715576745132301 :=
  node lb full 0x8cbc8a3b3a9a583715576745132301 0 [] [] [(0x18,25,25,false,[])]
    (by decide +kernel) trivial

private theorem d1488 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8c8a3b3a9a583715576745132301 :=
  node lb full 0xbc8c8a3b3a9a583715576745132301 0 [] [] [(0x1b,25,25,false,[])]
    (by decide +kernel) trivial

private theorem d1487 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac8c8b5b5a9a383715576745132301 :=
  node lb full 0xac8c8b5b5a9a383715576745132301 0 [] [] [(0x1a,25,25,false,[])]
    (by decide +kernel) trivial

private theorem d1486 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc8a5b5a9a383715576745132301 :=
  node lb full 0x8cbc8a5b5a9a383715576745132301 0 [] [] [(0x18,25,25,false,[])]
    (by decide +kernel) trivial

private theorem d1485 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8c8a5b5a9a383715576745132301 :=
  node lb full 0xbc8c8a5b5a9a383715576745132301 0 [] [] [(0x1b,25,25,false,[])]
    (by decide +kernel) trivial

private theorem d1484 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9c399bab89353715576745132301 :=
  node lb full 0xbc9c399bab89353715576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x1b,24,24,false,[]),(0x5b,8,9,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1483 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b5bab5989353715576745132301 :=
  node lb full 0x3c3b5bab5989353715576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x1c,24,24,false,[]),(0x5c,8,9,false,[5,8])]
    (by decide +kernel) trivial

private theorem d1482 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3b3a5a5989353715576745132301 :=
  node lb full 0xbc3b3a5a5989353715576745132301 0 [] [] [(0xac,11,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1481 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cacbc3a3989353715576745132301 :=
  node lb full 0x9cacbc3a3989353715576745132301 0 [(0x3b,0,0x9cac3bbc3a3989353715576745132301)] [] [(0x19,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x59,8,9,false,[3,8]),(0x5a,26,26,true,[10]),(0x9a,24,24,false,[])]
    (by decide +kernel) ⟨d1563 lb,trivial⟩

private theorem d1480 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a9cbc3a3989353715576745132301 :=
  node lb full 0x9a9cbc3a3989353715576745132301 0 [(0x3b,0,0x9a9c3bbc3a3989353715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x59,26,26,true,[9,10]),(0x5a,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1562 lb,trivial⟩

private theorem d1479 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac3bbc3a3989353715576745132301 :=
  node lb full 0xac3bbc3a3989353715576745132301 0 [(0x9c,0,0x9cac3bbc3a3989353715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x59,8,9,false,[8]),(0x5a,26,26,true,[10,12]),(0x5b,10,10,true,[11]),(0x5c,8,9,false,[8]),(0xab,10,11,true,[5,9])]
    (by decide +kernel) ⟨d1563 lb,trivial⟩

private theorem d1478 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c3bbc3a3989353715576745132301 :=
  node lb full 0x9c3bbc3a3989353715576745132301 0 [(0x9a,0,0x9a9c3bbc3a3989353715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x59,8,9,false,[8]),(0x5a,10,10,false,[]),(0x5b,10,10,true,[11]),(0x9b,24,10,false,[]),(0xab,11,11,false,[])]
    (by decide +kernel) ⟨d1562 lb,trivial⟩

private theorem d1477 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab3a3989353715576745132301 :=
  node lb full 0x9c9bab3a3989353715576745132301 0 [] [] [(0x1c,24,24,false,[]),(0x5c,8,9,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1476 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a8cacbc9a38353715576745132301 :=
  node lb full 0x5a8cacbc9a38353715576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x18,25,25,false,[]),(0x58,9,10,false,[5,9])]
    (by decide +kernel) trivial

private theorem d1475 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac8aacbc9a38353715576745132301 :=
  node lb full 0xac8aacbc9a38353715576745132301 0 [] [] [(0x18,24,24,false,[1]),(0x1a,25,25,false,[]),(0x58,24,24,true,[8]),(0x5a,9,10,false,[8,9])]
    (by decide +kernel) trivial

private theorem d1474 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c8b5b5a9a38353715576745132301 :=
  node lb full 0x8c8b5b5a9a38353715576745132301 0 [] [] [(0x1c,0,1,false,[0,1])]
    (by decide +kernel) trivial

private theorem d1473 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a6a46488cacbc9a68785614132301 :=
  node lb full 0x3a6a46488cacbc9a68785614132301 0 [] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x38,0,2,false,[0,2]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1472 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x38488a8c6aacbc9a68785614132301 :=
  node lb full 0x38488a8c6aacbc9a68785614132301 0 [(0x16,0,0x38488a8c166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3a,0,1,false,[0,1]),(0x46,20,20,false,[])]
    (by decide +kernel) ⟨d1560 lb,trivial⟩

private theorem d1471 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a4a488c6aacbc9a68785614132301 :=
  node lb full 0x3a4a488c6aacbc9a68785614132301 0 [(0x16,0,0x3a4a488c166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x38,0,2,false,[0,2]),(0x46,20,20,true,[8])]
    (by decide +kernel) ⟨d1558 lb,trivial⟩

private theorem d1470 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x38488c4a6aacbc9a68785614132301 :=
  node lb full 0x38488c4a6aacbc9a68785614132301 0 [(0x16,0,0x38488c4a166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3a,0,2,false,[0,2]),(0x46,20,20,true,[10])]
    (by decide +kernel) ⟨d1556 lb,trivial⟩

private theorem d1469 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c8a4a6aacbc9a68785614132301 :=
  node lb full 0x488c8a4a6aacbc9a68785614132301 0 [(0x16,0,0x488c8a4a166aacbc9a68785614132301)] [] [(0x38,0,2,false,[0,2]),(0x46,20,20,false,[])]
    (by decide +kernel) ⟨d1555 lb,trivial⟩

private theorem d1468 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c3a4a6aacbc9a68785614132301 :=
  node lb full 0x488c3a4a6aacbc9a68785614132301 0 [(0x16,0,0x488c3a4a166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x38,0,2,false,[0,2]),(0x46,20,20,false,[])]
    (by decide +kernel) ⟨d1554 lb,trivial⟩

private theorem d1467 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x34488c3a6aacbc9a68785614132301 :=
  node lb full 0x34488c3a6aacbc9a68785614132301 0 [(0x16,0,0x34488c3a166aacbc9a68785614132301)] [] [(0x36,16,18,true,[8]),(0x46,16,16,false,[]),(0x48,5,23,false,[5])]
    (by decide +kernel) ⟨d1552 lb,trivial⟩

private theorem d1466 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x388c343a6aacbc9a68785614132301 :=
  node lb full 0x388c343a6aacbc9a68785614132301 0 [(0x16,0,0x388c343a166aacbc9a68785614132301),(0x48,0,0x4a3a6a343cacbc9a3868785614132301)] [] [(0x36,16,18,true,[4])]
    (by decide +kernel) ⟨d1551 lb,d1541 lb,trivial⟩

private theorem d1465 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c48343a6aacbc9a68785614132301 :=
  node lb full 0x4c48343a6aacbc9a68785614132301 0 [(0x16,0,0x4c48343a166aacbc9a68785614132301),(0x34,0,0x4a3a6a343cacbc9a3868785614132301)] [] [(0x36,16,18,false,[]),(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1550 lb,d1541 lb,trivial⟩

private theorem d1464 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488a8c166aacbc9a68785614132301 :=
  node lb full 0x488a8c166aacbc9a68785614132301 0 [(0x38,0,0x38488a8c166aacbc9a68785614132301),(0x46,0,0x46488a8c166aacbc9a68785614132301)] [] [(0x3a,0,1,false,[0]),(0x6a,20,20,true,[8,10]),(0x8a,0,1,false,[0])]
    (by decide +kernel) ⟨d1560 lb,d1561 lb,trivial⟩

private theorem d1463 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a488c166aacbc9a68785614132301 :=
  node lb full 0x4a488c166aacbc9a68785614132301 0 [(0x3a,0,0x3a4a488c166aacbc9a68785614132301),(0x46,0,0x464a488c166aacbc9a68785614132301)] [] [(0x38,5,23,false,[5]),(0x6a,20,20,true,[8,10]),(0x8a,5,23,false,[5])]
    (by decide +kernel) ⟨d1558 lb,d1559 lb,trivial⟩

private theorem d1462 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x46488c166aacbc9a68785614132301 :=
  node lb full 0x46488c166aacbc9a68785614132301 0 [(0x3a,0,0x46488c3a166aacbc9a68785614132301)] [] [(0x38,5,23,false,[5]),(0x4a,4,4,false,[]),(0x6a,20,20,true,[8,10]),(0x8a,5,23,false,[5])]
    (by decide +kernel) ⟨d1553 lb,trivial⟩

private theorem d1461 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c4a166aacbc9a68785614132301 :=
  node lb full 0x488c4a166aacbc9a68785614132301 0 [(0x38,0,0x38488c4a166aacbc9a68785614132301),(0x3a,0,0x488c3a4a166aacbc9a68785614132301),(0x46,0,0x46488c4a166aacbc9a68785614132301),(0x8a,0,0x488c8a4a166aacbc9a68785614132301)] [] [(0x68,20,20,true,[8,10])]
    (by decide +kernel) ⟨d1556 lb,d1554 lb,d1557 lb,d1555 lb,trivial⟩

private theorem d1460 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c8a4a166aacbc9a68785614132301 :=
  node lb full 0x8c8a4a166aacbc9a68785614132301 0 [(0x38,0,0x3a4a166a3cacbc9a3868785614132301),(0x46,0xac8c7b593c2b09,0x463a4a166aacbc9a3868785614132301),(0x48,0,0x488c8a4a166aacbc9a68785614132301)] [] [(0x68,4,4,false,[])]
    (by decide +kernel) ⟨d1544 lb,d1546 lb,d1555 lb,trivial⟩

private theorem d1459 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c3a4a166aacbc9a68785614132301 :=
  node lb full 0x8c3a4a166aacbc9a68785614132301 0 [(0x38,0,0x3a4a166a3cacbc9a3868785614132301),(0x46,0x8a7b593a2b09,0xac464a166aacbc9a3868785614132301),(0x48,0,0x488c3a4a166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x68,4,4,false,[])]
    (by decide +kernel) ⟨d1544 lb,d1547 lb,d1554 lb,trivial⟩

private theorem d1458 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x463a4a166aacbc9a68785614132301 :=
  node lb full 0x463a4a166aacbc9a68785614132301 0 [(0x38,0,0x463a4a166aacbc9a3868785614132301),(0x3c,0xac8c7b59,0x463a4a166aacbc9a3868785614132301),(0x8c,0x8a7b593a2b09,0xac464a166aacbc9a3868785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[])]
    (by decide +kernel) ⟨d1546 lb,d1546 lb,d1547 lb,trivial⟩

private theorem d1457 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c3a166aacbc9a68785614132301 :=
  node lb full 0x488c3a166aacbc9a68785614132301 0 [(0x34,0,0x34488c3a166aacbc9a68785614132301),(0x46,0,0x46488c3a166aacbc9a68785614132301)] [] [(0x36,16,4,false,[]),(0x38,5,23,false,[5])]
    (by decide +kernel) ⟨d1552 lb,d1553 lb,trivial⟩

private theorem d1456 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c343a166aacbc9a68785614132301 :=
  node lb full 0x8c343a166aacbc9a68785614132301 0 [(0x36,0,0x8c36343a166aacbc9a68785614132301),(0x38,0,0x388c343a166aacbc9a68785614132301),(0x48,0,0x4c48343a166aacbc9a68785614132301)] [] [(0x68,4,4,false,[])]
    (by decide +kernel) ⟨d1549 lb,d1551 lb,d1550 lb,trivial⟩

private theorem d1455 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x48343a166aacbc9a68785614132301 :=
  node lb full 0x48343a166aacbc9a68785614132301 0 [(0x36,0,0x4836343a166aacbc9a68785614132301),(0x4c,0,0x4c48343a166aacbc9a68785614132301)] [] [(0x34,21,21,false,[]),(0x46,16,4,false,[])]
    (by decide +kernel) ⟨d1548 lb,d1550 lb,trivial⟩

private theorem d1454 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x36343a166aacbc9a68785614132301 :=
  node lb full 0x36343a166aacbc9a68785614132301 0 [(0x48,0,0x4836343a166aacbc9a68785614132301),(0x4c,0xac8c7b59,0x4836343a166aacbc9a68785614132301),(0x8c,0,0x8c36343a166aacbc9a68785614132301)] [] []
    (by decide +kernel) ⟨d1548 lb,d1548 lb,d1549 lb,trivial⟩

private theorem d1453 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x34488c3cbc3a6a9a68785614132301 :=
  node lb full 0x34488c3cbc3a6a9a68785614132301 0 [] [] [(0x36,5,6,false,[3,5]),(0x46,16,18,true,[8])]
    (by decide +kernel) trivial

private theorem d1452 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac4a166aacbc9a3868785614132301 :=
  node lb full 0xac4a166aacbc9a3868785614132301 0 [(0x3a,0,0x3a4a166a3cacbc9a3868785614132301),(0x46,0,0xac464a166aacbc9a3868785614132301)] [] [(0x34,4,21,false,[]),(0x36,16,4,false,[]),(0x4a,25,25,false,[]),(0x6a,4,4,false,[])]
    (by decide +kernel) ⟨d1544 lb,d1547 lb,trivial⟩

private theorem d1451 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x464a166aacbc9a3868785614132301 :=
  node lb full 0x464a166aacbc9a3868785614132301 0 [(0x3a,0,0x463a4a166aacbc9a3868785614132301),(0x3c,0,0x464a166a3cacbc9a3868785614132301),(0xac,0,0xac464a166aacbc9a3868785614132301)] [] [(0x34,4,4,false,[]),(0x36,20,20,true,[6,10])]
    (by decide +kernel) ⟨d1546 lb,d1545 lb,d1547 lb,trivial⟩

private theorem d1450 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a4a166aacbc9a3868785614132301 :=
  node lb full 0x3a4a166aacbc9a3868785614132301 0 [(0x3c,0,0x3a4a166a3cacbc9a3868785614132301),(0x46,0,0x463a4a166aacbc9a3868785614132301)] [] [(0x34,4,21,false,[]),(0x36,16,4,false,[])]
    (by decide +kernel) ⟨d1544 lb,d1546 lb,trivial⟩

private theorem d1449 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a4a6a3cacbc9a3868785614132301 :=
  node lb full 0x3a4a6a3cacbc9a3868785614132301 0 [(0x16,0,0x3a4a166a3cacbc9a3868785614132301),(0x34,0,0x4a3a6a343cacbc9a3868785614132301)] [] [(0x36,16,16,false,[]),(0x46,20,20,false,[])]
    (by decide +kernel) ⟨d1544 lb,d1541 lb,trivial⟩

private theorem d1448 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x344a6a3cacbc9a3868785614132301 :=
  node lb full 0x344a6a3cacbc9a3868785614132301 0 [(0x16,0,0x344a166a3cacbc9a3868785614132301),(0x4a,0,0x4a3a6a343cacbc9a3868785614132301)] [] [(0x36,16,18,true,[10]),(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1543 lb,d1541 lb,trivial⟩

private theorem d1447 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343a6a3cacbc9a3868785614132301 :=
  node lb full 0x343a6a3cacbc9a3868785614132301 0 [(0x16,0,0x343a166a3cacbc9a3868785614132301)] [] [(0x36,16,18,true,[4]),(0x4a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1542 lb,trivial⟩

private theorem d1446 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a166a3cacbc9a3868785614132301 :=
  node lb full 0x4a166a3cacbc9a3868785614132301 0 [(0x34,0,0x344a166a3cacbc9a3868785614132301),(0x3a,0,0x3a4a166a3cacbc9a3868785614132301),(0x46,0,0x464a166a3cacbc9a3868785614132301)] [] [(0x36,16,4,false,[])]
    (by decide +kernel) ⟨d1543 lb,d1544 lb,d1545 lb,trivial⟩

private theorem d1445 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a166a3cacbc9a3868785614132301 :=
  node lb full 0x3a166a3cacbc9a3868785614132301 0 [(0x34,0,0x343a166a3cacbc9a3868785614132301)] [] [(0x36,16,4,false,[]),(0x46,5,6,false,[5]),(0x4a,0,1,false,[0]),(0x6a,4,4,false,[])]
    (by decide +kernel) ⟨d1542 lb,trivial⟩

private theorem d1444 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a6a343cacbc9a3868785614132301 :=
  node lb full 0x4a6a343cacbc9a3868785614132301 0 [(0x16,0,0x4a166a343cacbc9a3868785614132301),(0x34,0,0x4a3a6a343cacbc9a3868785614132301)] [] [(0x36,16,18,false,[]),(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1540 lb,d1541 lb,trivial⟩

private theorem d1443 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a6a343cacbc9a3868785614132301 :=
  node lb full 0x3a6a343cacbc9a3868785614132301 0 [(0x16,0,0x3a166a343cacbc9a3868785614132301),(0x4a,0,0x4a3a6a343cacbc9a3868785614132301)] [] [(0x36,16,18,true,[4])]
    (by decide +kernel) ⟨d1539 lb,d1541 lb,trivial⟩

private theorem d1442 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x166a343cacbc9a3868785614132301 :=
  node lb full 0x166a343cacbc9a3868785614132301 0 [(0x36,0,0x36166a343cacbc9a3868785614132301),(0x3a,0,0x3a166a343cacbc9a3868785614132301),(0x4a,0,0x4a166a343cacbc9a3868785614132301)] [] [(0x6a,4,4,false,[])]
    (by decide +kernel) ⟨d1538 lb,d1539 lb,d1540 lb,trivial⟩

private theorem d1441 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a36343cacbc9a3868785614132301 :=
  node lb full 0x6a36343cacbc9a3868785614132301 0 [(0x4a,0,0x4a6a36343cacbc9a3868785614132301)] [] [(0x36,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1537 lb,trivial⟩

private theorem d1440 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x344a6aacbc3a9a3868785614132301 :=
  node lb full 0x344a6aacbc3a9a3868785614132301 0 [] [] [(0x36,5,6,false,[3,5]),(0x46,20,20,true,[10]),(0x4a,9,9,false,[9])]
    (by decide +kernel) trivial

private theorem d1439 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x344aac6cbc3a9a3868785614132301 :=
  node lb full 0x344aac6cbc3a9a3868785614132301 0 [] [] [(0x36,5,6,false,[3,5]),(0x46,16,18,true,[10])]
    (by decide +kernel) trivial

private theorem d1438 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x464aacbc3b3a9a3868785614132301 :=
  node lb full 0x464aacbc3b3a9a3868785614132301 0 [] [] [(0x6a,5,5,false,[5])]
    (by decide +kernel) trivial

private theorem d1437 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac4c4b6b3b3a9a3868785614132301 :=
  node lb full 0xac4c4b6b3b3a9a3868785614132301 0 [] [] [(0x6a,5,6,false,[5,6])]
    (by decide +kernel) trivial

private theorem d1436 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6aac4c4b3b3a9a3868785614132301 :=
  node lb full 0x6aac4c4b3b3a9a3868785614132301 0 [] [] [(0xab,5,6,false,[5,6])]
    (by decide +kernel) trivial

private theorem d1435 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac6c4c4b3b3a9a3868785614132301 :=
  node lb full 0xac6c4c4b3b3a9a3868785614132301 0 [] [] [(0x6a,16,16,false,[]),(0xab,5,6,false,[5,6])]
    (by decide +kernel) trivial

private theorem d1434 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac6b4c4b3b3a9a3868785614132301 :=
  node lb full 0xac6b4c4b3b3a9a3868785614132301 0 [] [] [(0x6a,5,6,false,[5,6])]
    (by decide +kernel) trivial

private theorem d1433 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac6c464b3b3a9a3868785614132301 :=
  node lb full 0xac6c464b3b3a9a3868785614132301 0 [] [] [(0x4a,16,16,false,[]),(0xab,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1432 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a4aacbc363a9a3868785614132301 :=
  node lb full 0x6a4aacbc363a9a3868785614132301 0 [] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x46,11,12,false,[4,11])]
    (by decide +kernel) trivial

private theorem d1431 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac4c4b6b363a9a3868785614132301 :=
  node lb full 0xac4c4b6b363a9a3868785614132301 0 [] [] [(0x3a,5,6,false,[3,5])]
    (by decide +kernel) trivial

private theorem d1430 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4aacbc46363a9a3868785614132301 :=
  node lb full 0x4aacbc46363a9a3868785614132301 0 [] [] [(0x34,5,6,false,[3,5]),(0x3a,20,20,true,[6]),(0x6a,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d1429 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc4b46363a9a3868785614132301 :=
  node lb full 0xacbc4b46363a9a3868785614132301 0 [] [] [(0x3a,20,20,true,[6]),(0x6a,11,11,false,[4])]
    (by decide +kernel) trivial

private theorem d1428 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a6aacbc343a9a3868785614132301 :=
  node lb full 0x4a6aacbc343a9a3868785614132301 0 [] [] [(0x34,9,10,false,[3,9]),(0x36,5,6,false,[3,5]),(0x46,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1427 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9b494c3c3bab693868785614132301 :=
  node lb full 0x9b494c3c3bab693868785614132301 0 [] [] [(0x49,26,26,false,[]),(0x9c,5,6,false,[5,6])]
    (by decide +kernel) trivial

private theorem d1426 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4c49343bab693868785614132301 :=
  node lb full 0xbc4c49343bab693868785614132301 0 [] [] [(0x3b,10,11,false,[3,10])]
    (by decide +kernel) trivial

private theorem d1425 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343c9c9bab49693868785614132301 :=
  node lb full 0x343c9c9bab49693868785614132301 0 [] [] [(0x4c,4,4,false,[1])]
    (by decide +kernel) trivial

private theorem d1424 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4c343bab49693868785614132301 :=
  node lb full 0xbc4c343bab49693868785614132301 0 [] [] [(0x9b,10,11,false,[3,10])]
    (by decide +kernel) trivial

private theorem d1423 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a9a9cbc4a49693868785614132301 :=
  node lb full 0x3a9a9cbc4a49693868785614132301 0 [] [] [(0x39,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1422 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x399cbc3a4a49693868785614132301 :=
  node lb full 0x399cbc3a4a49693868785614132301 0 [] [] [(0x9a,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1421 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc9a3a4a49693868785614132301 :=
  node lb full 0x9cbc9a3a4a49693868785614132301 0 [] [] [(0x39,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1420 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3b3a4a49693868785614132301 :=
  node lb full 0xacbc3b3a4a49693868785614132301 0 [] [] [(0x9a,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1419 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc3b3a4a49693868785614132301 :=
  node lb full 0x9cbc3b3a4a49693868785614132301 0 [] [] [(0x9a,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1418 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9b3b3a4a49693868785614132301 :=
  node lb full 0x9c9b3b3a4a49693868785614132301 0 [] [] [(0xac,11,12,false,[3,9])]
    (by decide +kernel) trivial

private theorem d1417 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a3b3a4a49693868785614132301 :=
  node lb full 0xbc9a3b3a4a49693868785614132301 0 [] [] [(0x9c,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1416 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc4a3949693868785614132301 :=
  node lb full 0x3cacbc4a3949693868785614132301 0 [] [] [(0x3a,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1415 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac3cbc4a3949693868785614132301 :=
  node lb full 0xac3cbc4a3949693868785614132301 0 [] [] [(0x3a,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1414 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3a4a3949693868785614132301 :=
  node lb full 0xacbc3a4a3949693868785614132301 0 [] [] [(0x3a,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1413 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3b3a4a3949693868785614132301 :=
  node lb full 0xbc3b3a4a3949693868785614132301 0 [] [] [(0xac,11,12,false,[3,11])]
    (by decide +kernel) trivial

private theorem d1412 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc4b3a3949693868785614132301 :=
  node lb full 0xacbc4b3a3949693868785614132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d1411 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacab4b3a3949693868785614132301 :=
  node lb full 0xacab4b3a3949693868785614132301 0 [] [] [(0xbc,12,12,false,[10])]
    (by decide +kernel) trivial

private theorem d1410 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac6c6b3b3a9a463868785614132301 :=
  node lb full 0xac6c6b3b3a9a463868785614132301 0 [] [] [(0x4a,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1409 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc6a3b3a9a463868785614132301 :=
  node lb full 0x6cbc6a3b3a9a463868785614132301 0 [] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1408 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9c9a4b4a6a393868785614132301 :=
  node lb full 0xbc9c9a4b4a6a393868785614132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d1407 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9b9a4b4a6a393868785614132301 :=
  node lb full 0x9c9b9a4b4a6a393868785614132301 0 [] [] [(0xbc,12,12,false,[9])]
    (by decide +kernel) trivial

private theorem d1406 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a343c6c6b8b8a9a78465614132301 :=
  node lb full 0x4a343c6c6b8b8a9a78465614132301 0 [] [] [(0x34,23,23,false,[])]
    (by decide +kernel) trivial

private theorem d1405 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3848686cbc6a8a9a78465614132301 :=
  node lb full 0x3848686cbc6a8a9a78465614132301 0 [] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3c,0,2,false,[0,2]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1404 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3438686cbc6a8a9a78465614132301 :=
  node lb full 0x3438686cbc6a8a9a78465614132301 0 [] [] [(0x36,5,6,false,[3,5]),(0x46,16,16,false,[]),(0x4c,7,25,false,[7])]
    (by decide +kernel) trivial

private theorem d1403 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3868466cbc6a8a9a78465614132301 :=
  node lb full 0x3868466cbc6a8a9a78465614132301 0 [] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3c,0,2,false,[0,2]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1402 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c3b4b8b6a8a9a78465614132301 :=
  node lb full 0x6c3c3b4b8b6a8a9a78465614132301 0 [] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1401 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c4c8c3b6b6a8a9a78465614132301 :=
  node lb full 0x3c4c8c3b6b6a8a9a78465614132301 0 [] [] [(0x34,5,6,false,[3,5])]
    (by decide +kernel) trivial

private theorem d1400 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343c8c3b6b6a8a9a78465614132301 :=
  node lb full 0x343c8c3b6b6a8a9a78465614132301 0 [] [] [(0x4c,5,6,false,[3,5])]
    (by decide +kernel) trivial

private theorem d1399 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c688cbc6a488a9a78465614132301 :=
  node lb full 0x8c688cbc6a488a9a78465614132301 0 [] [] [(0x38,0,2,false,[0,2]),(0x46,27,27,false,[])]
    (by decide +kernel) trivial

private theorem d1398 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x38688cbc6a488a9a78465614132301 :=
  node lb full 0x38688cbc6a488a9a78465614132301 0 [] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3c,0,2,false,[0,2]),(0x46,27,27,true,[12])]
    (by decide +kernel) trivial

private theorem d1397 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x683c8cbc6a488a9a78465614132301 :=
  node lb full 0x683c8cbc6a488a9a78465614132301 0 [] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x38,0,2,false,[0,2]),(0x46,27,27,false,[])]
    (by decide +kernel) trivial

private theorem d1396 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x38686cbc6a488a9a78465614132301 :=
  node lb full 0x38686cbc6a488a9a78465614132301 0 [] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3c,0,2,false,[0,2]),(0x46,27,27,true,[12])]
    (by decide +kernel) trivial

private theorem d1395 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c3b8b6a488a9a78465614132301 :=
  node lb full 0x6c3c3b8b6a488a9a78465614132301 0 [] [] [(0x46,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1394 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c8c3b6b6a488a9a78465614132301 :=
  node lb full 0x3c8c3b6b6a488a9a78465614132301 0 [] [] [(0x34,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1393 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c3c3b6b6a488a9a78465614132301 :=
  node lb full 0x8c3c3b6b6a488a9a78465614132301 0 [] [] [(0x48,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1392 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c6cbc686a488a9a78465614132301 :=
  node lb full 0x3c6cbc686a488a9a78465614132301 0 [] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x38,0,2,false,[0,2]),(0x46,27,27,false,[])]
    (by decide +kernel) trivial

private theorem d1391 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cbc6b686a488a9a78465614132301 :=
  node lb full 0x3cbc6b686a488a9a78465614132301 0 [] [] [(0x34,16,16,false,[]),(0x38,0,2,false,[0,2])]
    (by decide +kernel) trivial

private theorem d1390 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b6b686a488a9a78465614132301 :=
  node lb full 0x3c3b6b686a488a9a78465614132301 0 [] [] [(0x4c,16,16,false,[]),(0x8c,21,11,false,[6])]
    (by decide +kernel) trivial

private theorem d1389 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x34366c8cbc3a8a9a78465614132301 :=
  node lb full 0x34366c8cbc3a8a9a78465614132301 0 [] [] [(0x38,5,6,false,[3,5]),(0x46,16,16,true,[6]),(0x48,16,18,false,[]),(0x68,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1388 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6848343cbc3a8a9a78465614132301 :=
  node lb full 0x6848343cbc3a8a9a78465614132301 0 [] [] [(0x34,5,6,false,[3,5]),(0x46,20,20,false,[]),(0x6c,5,6,false,[3,5])]
    (by decide +kernel) trivial

private theorem d1387 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c4c6c6b8b3a8a9a78465614132301 :=
  node lb full 0x3c4c6c6b8b3a8a9a78465614132301 0 [] [] [(0x34,5,6,false,[3,5])]
    (by decide +kernel) trivial

private theorem d1386 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c6c6b4b8b3a8a9a78465614132301 :=
  node lb full 0x3c6c6b4b8b3a8a9a78465614132301 0 [] [] [(0x34,5,6,false,[3,5])]
    (by decide +kernel) trivial

private theorem d1385 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c388cbc483a8a9a78465614132301 :=
  node lb full 0x8c388cbc483a8a9a78465614132301 0 [(0x68,0,0x6c68388cbc483a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5]),(0x48,16,16,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

private theorem d1384 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c388cbc483a8a9a78465614132301 :=
  node lb full 0x6c388cbc483a8a9a78465614132301 0 [(0x68,0,0x6c68388cbc483a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x48,16,16,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

private theorem d1383 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x68388cbc483a8a9a78465614132301 :=
  node lb full 0x68388cbc483a8a9a78465614132301 0 [(0x6c,0,0x6c68388cbc483a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

private theorem d1382 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x68383cbc483a8a9a78465614132301 :=
  node lb full 0x68383cbc483a8a9a78465614132301 0 [] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x6c,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1381 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc3b38483a8a9a78465614132301 :=
  node lb full 0x6cbc3b38483a8a9a78465614132301 0 [] [] [(0x46,16,16,false,[]),(0x68,5,23,false,[5])]
    (by decide +kernel) trivial

private theorem d1380 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b3b38483a8a9a78465614132301 :=
  node lb full 0x6c6b3b38483a8a9a78465614132301 0 [] [] [(0x4c,16,16,false,[]),(0x8c,5,23,false,[5])]
    (by decide +kernel) trivial

private theorem d1379 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c4c8c6b3b3a8a9a78465614132301 :=
  node lb full 0x6c4c8c6b3b3a8a9a78465614132301 0 [] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1378 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c8c6b483b3a8a9a78465614132301 :=
  node lb full 0x6c8c6b483b3a8a9a78465614132301 0 [] [] [(0x46,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1377 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c6c6b483b3a8a9a78465614132301 :=
  node lb full 0x8c6c6b483b3a8a9a78465614132301 0 [] [] [(0x48,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1376 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c39796b9bab8947465614132301 :=
  node lb full 0x6c3c39796b9bab8947465614132301 0 [] [] [(0x67,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d1375 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39793c6c6b9bab8947465614132301 :=
  node lb full 0x39793c6c6b9bab8947465614132301 0 [] [] [(0x37,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d1374 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x37676c9c3b9bab8947465614132301 :=
  node lb full 0x37676c9c3b9bab8947465614132301 0 [] [] [(0x36,16,12,false,[9])]
    (by decide +kernel) trivial

private theorem d1373 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x69796c3c3b9bab8947465614132301 :=
  node lb full 0x69796c3c3b9bab8947465614132301 0 [] [] [(0x67,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d1372 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x366c9c373b9bab8947465614132301 :=
  node lb full 0x366c9c373b9bab8947465614132301 0 [] [] [(0x67,0,18,false,[0])]
    (by decide +kernel) trivial

private theorem d1371 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c9c3c373b9bab8947465614132301 :=
  node lb full 0x6c9c3c373b9bab8947465614132301 0 [] [] [(0x67,0,18,false,[0]),(0x69,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1370 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c9c39373b9bab8947465614132301 :=
  node lb full 0x6c9c39373b9bab8947465614132301 0 [] [] [(0x36,20,20,false,[]),(0x67,0,18,false,[0])]
    (by decide +kernel) trivial

private theorem d1369 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6939373b9bab8947465614132301 :=
  node lb full 0x6c6939373b9bab8947465614132301 0 [] [] [(0x3c,20,20,false,[]),(0x7c,0,18,false,[0])]
    (by decide +kernel) trivial

private theorem d1368 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c3b7bab69798947465614132301 :=
  node lb full 0x6c3c3b7bab69798947465614132301 0 [] [] [(0x67,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d1367 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c3bab7a69798947465614132301 :=
  node lb full 0x6c3c3bab7a69798947465614132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d1366 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c6c6b7bab39798947465614132301 :=
  node lb full 0x3c6c6b7bab39798947465614132301 0 [] [] [(0x37,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d1365 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c7c373bab39798947465614132301 :=
  node lb full 0x6c7c373bab39798947465614132301 0 [] [] [(0x36,20,20,false,[]),(0x6b,0,18,false,[0])]
    (by decide +kernel) trivial

private theorem d1364 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c67373bab39798947465614132301 :=
  node lb full 0x6c67373bab39798947465614132301 0 [] [] [(0x3c,20,20,false,[]),(0xbc,0,18,false,[0])]
    (by decide +kernel) trivial

private theorem d1363 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a3a3cbc7a39798947465614132301 :=
  node lb full 0x6a3a3cbc7a39798947465614132301 0 [] [] [(0x36,20,20,false,[]),(0x6c,0,18,false,[0])]
    (by decide +kernel) trivial

private theorem d1362 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c6c6bab7a39798947465614132301 :=
  node lb full 0x3c6c6bab7a39798947465614132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d1361 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c7cbc6a3a39798947465614132301 :=
  node lb full 0x6c7cbc6a3a39798947465614132301 0 [] [] [(0x67,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d1360 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc7b6a3a39798947465614132301 :=
  node lb full 0x6cbc7b6a3a39798947465614132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d1359 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7c6b6a3a39798947465614132301 :=
  node lb full 0xbc7c6b6a3a39798947465614132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d1358 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x353a3c5cbc7a597989674514132301 :=
  node lb full 0x353a3c5cbc7a597989674514132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d1357 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a355cacbc7a397989674514132301 :=
  node lb full 0x3a355cacbc7a397989674514132301 0 [] [] [(0x5a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1356 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x355a5c3cbc7a397989674514132301 :=
  node lb full 0x355a5c3cbc7a397989674514132301 0 [] [] []
    (by decide +kernel) trivial

private theorem d1355 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2826462c6cbc6a8a9a784656341201 :=
  node lb full 0x2826462c6cbc6a8a9a784656341201 0 [] [] [(0x24,3,4,false,[2,3]),(0x48,16,16,false,[]),(0x68,19,7,false,[7])]
    (by decide +kernel) trivial

private theorem d1354 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4868242c6cbc6a8a9a784656341201 :=
  node lb full 0x4868242c6cbc6a8a9a784656341201 0 [] [] [(0x24,3,4,false,[2,3]),(0x26,3,4,false,[2,3]),(0x46,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1353 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c2c2b6b686a488a9a784656341201 :=
  node lb full 0x8c2c2b6b686a488a9a784656341201 0 [] [] [(0x48,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1352 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3959199bab398937576745132301 :=
  node lb full 0x3959199bab398937576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4]),(0x3c,8,9,false,[3,8]),(0x5c,4,5,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1351 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5939199bab398937576745132301 :=
  node lb full 0x5939199bab398937576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4]),(0x3c,8,9,false,[3,8]),(0x5c,4,5,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1350 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a1aacbc3a398937576745132301 :=
  node lb full 0x5a1aacbc3a398937576745132301 0 [(0xac,0,0xac5a1aacbc3a398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x9a,11,12,false,[1,11]),(0x9c,11,12,false,[1,11])]
    (by decide +kernel) ⟨d1535 lb,trivial⟩

private theorem d1349 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a199cbc3a398937576745132301 :=
  node lb full 0x9a199cbc3a398937576745132301 0 [(0x59,0,0x599a199cbc3a398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x19,26,26,true,[10]),(0x5a,4,4,false,[4])]
    (by decide +kernel) ⟨d1534 lb,trivial⟩

private theorem d1348 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x59199cbc3a398937576745132301 :=
  node lb full 0x59199cbc3a398937576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x5a,4,5,false,[4,5]),(0x9a,8,9,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1347 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x599cbc1a3a398937576745132301 :=
  node lb full 0x599cbc1a3a398937576745132301 0 [(0x9a,0,0x9a599cbc1a3a398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x19,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1533 lb,trivial⟩

private theorem d1346 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c9c9bab13398937576745132301 :=
  node lb full 0x5c9c9bab13398937576745132301 0 [(0x3c,0,0x3c5c9c9bab13398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x35,4,5,false,[3,4])]
    (by decide +kernel) ⟨d1532 lb,trivial⟩

private theorem d1345 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c9c9bab13398937576745132301 :=
  node lb full 0x3c9c9bab13398937576745132301 0 [(0x35,0,0x353c9c9bab13398937576745132301)] [] [(0x13,28,28,true,[12]),(0x15,0,1,false,[0,1]),(0x5c,4,4,false,[4])]
    (by decide +kernel) ⟨d1531 lb,trivial⟩

private theorem d1344 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c599bab13398937576745132301 :=
  node lb full 0x9c599bab13398937576745132301 0 [(0x3c,0,0x3c9c599bab13398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4])]
    (by decide +kernel) ⟨d1530 lb,trivial⟩

private theorem d1343 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39599bab13398937576745132301 :=
  node lb full 0x39599bab13398937576745132301 0 [(0x3c,0,0x3c39599bab13398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4]),(0x5c,4,5,false,[4,5])]
    (by decide +kernel) ⟨d1529 lb,trivial⟩

private theorem d1342 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x59399bab13398937576745132301 :=
  node lb full 0x59399bab13398937576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4]),(0x3c,10,11,false,[3,10]),(0x5c,4,5,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1341 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b3c3bab13398937576745132301 :=
  node lb full 0x5b3c3bab13398937576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x1c,26,26,false,[]),(0x5c,4,5,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1340 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c353bab13398937576745132301 :=
  node lb full 0x5c353bab13398937576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x1c,26,26,true,[11]),(0x9b,4,5,false,[3,4]),(0x9c,10,11,false,[3,10]),(0xbc,4,5,false,[3,4])]
    (by decide +kernel) trivial

private theorem d1339 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x599cbc3a13398937576745132301 :=
  node lb full 0x599cbc3a13398937576745132301 0 [(0x9a,0,0x9a599cbc3a13398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x5a,16,18,true,[10])]
    (by decide +kernel) ⟨d1528 lb,trivial⟩

private theorem d1338 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab3513398937576745132301 :=
  node lb full 0x9c9bab3513398937576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3c,4,5,false,[3,4]),(0x5c,10,11,false,[9,10])]
    (by decide +kernel) trivial

private theorem d1337 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab3513398937576745132301 :=
  node lb full 0x5c5bab3513398937576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3c,4,5,false,[3,4]),(0x9c,10,11,false,[5,10])]
    (by decide +kernel) trivial

private theorem d1336 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab593513398937576745132301 :=
  node lb full 0x5bab593513398937576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4]),(0x3c,4,5,false,[3,4]),(0x5c,10,11,false,[5,10])]
    (by decide +kernel) trivial

private theorem d1335 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a593513398937576745132301 :=
  node lb full 0xbc5a593513398937576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3c,4,5,false,[3,4]),(0xac,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d1334 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c9c5c5b9bab8915576745132301 :=
  node lb full 0x3c9c5c5b9bab8915576745132301 0 [(0x37,0,0x3c9c5c5b9bab893715576745132301)] [] [(0x13,24,24,false,[]),(0x19,28,28,false,[1]),(0x39,16,16,false,[])]
    (by decide +kernel) ⟨d1522 lb,trivial⟩

private theorem d1333 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x797c3c3b9bab8915576745132301 :=
  node lb full 0x797c3c3b9bab8915576745132301 0 [(0x59,0,0x59797c3c3b9bab8915576745132301)] [] [(0x17,0,1,false,[0,1]),(0x19,24,24,false,[]),(0x57,8,9,false,[5,8])]
    (by decide +kernel) ⟨d1527 lb,trivial⟩

private theorem d1332 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x577c3c3b9bab8915576745132301 :=
  node lb full 0x577c3c3b9bab8915576745132301 0 [(0x59,0,0x59577c3c3b9bab8915576745132301)] [] [(0x15,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x79,20,8,false,[8])]
    (by decide +kernel) ⟨d1526 lb,trivial⟩

private theorem d1331 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c593c3b9bab8915576745132301 :=
  node lb full 0x9c593c3b9bab8915576745132301 0 [(0x79,0,0x7c79593c3b9bab8915576745132301)] [] [(0x15,0,1,false,[0,1]),(0x19,24,24,false,[]),(0x59,16,16,false,[])]
    (by decide +kernel) ⟨d1525 lb,trivial⟩

private theorem d1330 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c593c3b9bab8915576745132301 :=
  node lb full 0x7c593c3b9bab8915576745132301 0 [(0x79,0,0x7c79593c3b9bab8915576745132301)] [] [(0x15,0,1,false,[0,1]),(0x17,24,24,false,[]),(0x57,8,9,false,[5,8])]
    (by decide +kernel) ⟨d1525 lb,trivial⟩

private theorem d1329 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x79593c3b9bab8915576745132301 :=
  node lb full 0x79593c3b9bab8915576745132301 0 [(0x7c,0,0x7c79593c3b9bab8915576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,24,24,false,[]),(0x57,20,20,false,[]),(0x5c,16,16,false,[])]
    (by decide +kernel) ⟨d1525 lb,trivial⟩

private theorem d1328 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a9a9cbc5a598915576745132301 :=
  node lb full 0x3a9a9cbc5a598915576745132301 0 [(0x37,0,0x3a9a9cbc5a59893715576745132301)] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x39,16,16,false,[])]
    (by decide +kernel) ⟨d1512 lb,trivial⟩

private theorem d1327 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c9c9bab5a598915576745132301 :=
  node lb full 0x3c9c9bab5a598915576745132301 0 [(0x37,0,0x3c9c9bab5a59893715576745132301)] [] [(0x13,24,24,false,[])]
    (by decide +kernel) ⟨d1511 lb,trivial⟩

private theorem d1326 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c3c3bab5a598915576745132301 :=
  node lb full 0x9c3c3bab5a598915576745132301 0 [(0x79,0x372604,0x3c7c7bab5a39598915576745132301)] [] [(0x19,24,24,false,[])]
    (by decide +kernel) ⟨d1524 lb,trivial⟩

private theorem d1325 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c3c3bab5a598915576745132301 :=
  node lb full 0x7c3c3bab5a598915576745132301 0 [(0x79,0x372604,0x3c7c7bab5a39598915576745132301)] [] [(0x17,24,24,true,[9])]
    (by decide +kernel) ⟨d1524 lb,trivial⟩

private theorem d1324 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7cacbc5a39598915576745132301 :=
  node lb full 0x7cacbc5a39598915576745132301 0 [(0x37,0,0x3cacbc5a3959893715576745132301)] [] [(0x17,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x3a,16,18,true,[10]),(0x7a,20,20,false,[])]
    (by decide +kernel) ⟨d1506 lb,trivial⟩

private theorem d1323 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc5a39598915576745132301 :=
  node lb full 0x3cacbc5a39598915576745132301 0 [(0x37,0,0x3cacbc5a3959893715576745132301)] [] [(0x13,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x3a,16,18,false,[])]
    (by decide +kernel) ⟨d1506 lb,trivial⟩

private theorem d1322 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c7bab5a39598915576745132301 :=
  node lb full 0x7c7bab5a39598915576745132301 0 [(0x3c,0,0x3c7c7bab5a39598915576745132301)] [] [(0x1c,24,24,false,[])]
    (by decide +kernel) ⟨d1524 lb,trivial⟩

private theorem d1321 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab5a39598915576745132301 :=
  node lb full 0x3c3bab5a39598915576745132301 0 [(0x7c,0,0x7c3c3bab5a39598915576745132301)] [] [(0x1c,24,24,false,[])]
    (by decide +kernel) ⟨d1523 lb,trivial⟩

private theorem d1320 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c5c5b9bab893715576745132301 :=
  node lb full 0x9c5c5b9bab893715576745132301 0 [(0x3c,0,0x3c9c5c5b9bab893715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x39,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1522 lb,trivial⟩

private theorem d1319 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c5c5b9bab893715576745132301 :=
  node lb full 0x3c5c5b9bab893715576745132301 0 [(0x39,0,0x393c5c5b9bab893715576745132301)] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x9c,8,8,false,[8])]
    (by decide +kernel) ⟨d1521 lb,trivial⟩

private theorem d1318 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c39599bab893715576745132301 :=
  node lb full 0x3c39599bab893715576745132301 0 [(0xbc,0,0xbc3c39599bab893715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x5c,8,9,false,[5,8])]
    (by decide +kernel) ⟨d1520 lb,trivial⟩

private theorem d1317 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c3c3b9bab893715576745132301 :=
  node lb full 0x9c3c3b9bab893715576745132301 0 [(0x5c,0,0x5c9c3c3b9bab893715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x59,8,9,false,[5,8])]
    (by decide +kernel) ⟨d1519 lb,trivial⟩

private theorem d1316 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c3c3b9bab893715576745132301 :=
  node lb full 0x5c3c3b9bab893715576745132301 0 [(0x59,0,0x595c3c3b9bab893715576745132301)] [] [(0x15,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x9c,8,8,false,[8])]
    (by decide +kernel) ⟨d1518 lb,trivial⟩

private theorem d1315 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x593c3b9bab893715576745132301 :=
  node lb full 0x593c3b9bab893715576745132301 0 [(0x9c,0,0x9c593c3b9bab893715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,24,24,false,[]),(0x5c,8,9,false,[5,8])]
    (by decide +kernel) ⟨d1517 lb,trivial⟩

private theorem d1314 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b399bab893715576745132301 :=
  node lb full 0x5c5b399bab893715576745132301 0 [(0x9c,0,0x9c5c5b399bab893715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x1c,24,24,false,[]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1516 lb,trivial⟩

private theorem d1313 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c59399bab893715576745132301 :=
  node lb full 0x5c59399bab893715576745132301 0 [(0xbc,0,0xbc5c59399bab893715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1515 lb,trivial⟩

private theorem d1312 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c9c9bab59893715576745132301 :=
  node lb full 0x3c9c9bab59893715576745132301 0 [(0x35,0,0x353c9c9bab59893715576745132301)] [] [(0x13,26,26,true,[12]),(0x15,24,24,false,[]),(0x5c,8,8,false,[8])]
    (by decide +kernel) ⟨d1514 lb,trivial⟩

private theorem d1311 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cacbc5a59893715576745132301 :=
  node lb full 0x9cacbc5a59893715576745132301 0 [(0x39,0,0x3cacbc5a3959893715576745132301)] [] [(0x19,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x3a,11,12,false,[3,11]),(0x9a,24,24,false,[])]
    (by decide +kernel) ⟨d1506 lb,trivial⟩

private theorem d1310 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc5a59893715576745132301 :=
  node lb full 0x3cacbc5a59893715576745132301 0 [(0x39,0,0x3cacbc5a3959893715576745132301),(0x3a,0,0xac3aacbc5a59893715576745132301)] [] [(0x13,24,24,true,[9]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1506 lb,d1513 lb,trivial⟩

private theorem d1309 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3aacbc5a59893715576745132301 :=
  node lb full 0x3aacbc5a59893715576745132301 0 [(0xac,0,0xac3aacbc5a59893715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x9a,11,12,false,[3,11]),(0x9c,11,12,false,[3,11])]
    (by decide +kernel) ⟨d1513 lb,trivial⟩

private theorem d1308 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a9cbc5a59893715576745132301 :=
  node lb full 0x9a9cbc5a59893715576745132301 0 [(0x3a,0,0x3a9a9cbc5a59893715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x39,11,12,false,[3,11])]
    (by decide +kernel) ⟨d1512 lb,trivial⟩

private theorem d1307 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab5a59893715576745132301 :=
  node lb full 0x9c9bab5a59893715576745132301 0 [(0x3c,0,0x3c9c9bab5a59893715576745132301)] [] [(0x1c,24,24,false,[])]
    (by decide +kernel) ⟨d1511 lb,trivial⟩

private theorem d1306 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab5a59893715576745132301 :=
  node lb full 0x3c3bab5a59893715576745132301 0 [(0x9c,0,0x9c3c3bab5a59893715576745132301)] [] [(0x1c,24,24,true,[9])]
    (by decide +kernel) ⟨d1510 lb,trivial⟩

private theorem d1305 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc3a5a59893715576745132301 :=
  node lb full 0x9cbc3a5a59893715576745132301 0 [(0x39,0,0x399cbc3a5a59893715576745132301)] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x9a,11,11,false,[11])]
    (by decide +kernel) ⟨d1509 lb,trivial⟩

private theorem d1304 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3b3a5a59893715576745132301 :=
  node lb full 0xbc3b3a5a59893715576745132301 0 [(0x9c,0,0x9cbc3b3a5a59893715576745132301)] [] [(0x9a,11,11,false,[3]),(0xac,11,11,false,[3])]
    (by decide +kernel) ⟨d1508 lb,trivial⟩

private theorem d1303 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9b3b3a5a59893715576745132301 :=
  node lb full 0x9b3b3a5a59893715576745132301 0 [(0x9c,0,0x9c9b3b3a5a59893715576745132301)] [] [(0x19,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x9a,11,11,false,[3]),(0xac,11,11,false,[3])]
    (by decide +kernel) ⟨d1507 lb,trivial⟩

private theorem d1302 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc5a3959893715576745132301 :=
  node lb full 0xacbc5a3959893715576745132301 0 [(0x3c,0,0x3cacbc5a3959893715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x3a,11,12,false,[3,11])]
    (by decide +kernel) ⟨d1506 lb,trivial⟩

private theorem d1301 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a5a3959893715576745132301 :=
  node lb full 0xbc3a5a3959893715576745132301 0 [(0x3c,0,0xbc3b3a5a3959893715576745132301)] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0xac,11,11,false,[11])]
    (by decide +kernel) ⟨d1505 lb,trivial⟩

private theorem d1300 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3a5a3959893715576745132301 :=
  node lb full 0xab3a5a3959893715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x1c,12,12,false,[1]),(0x3c,12,12,false,[3])]
    (by decide +kernel) trivial

private theorem d1299 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b3a5a3959893715576745132301 :=
  node lb full 0x3b3a5a3959893715576745132301 0 [(0xbc,0,0xbc3b3a5a3959893715576745132301)] [] [(0x1b,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0xab,11,11,false,[3]),(0xac,11,11,false,[3])]
    (by decide +kernel) ⟨d1505 lb,trivial⟩

private theorem d1298 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3a3959893715576745132301 :=
  node lb full 0xacbc3a3959893715576745132301 0 [] [] [(0x15,24,24,false,[]),(0x1a,27,27,true,[12]),(0x5a,11,12,false,[5,11]),(0x5c,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1297 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5b3a3959893715576745132301 :=
  node lb full 0xbc5b3a3959893715576745132301 0 [(0xac,0,0xacbc5b3a3959893715576745132301)] [] []
    (by decide +kernel) ⟨d1504 lb,trivial⟩

private theorem d1296 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac5b3a3959893715576745132301 :=
  node lb full 0xac5b3a3959893715576745132301 0 [] [] [(0x1b,24,24,false,[]),(0xbc,8,9,false,[5,8])]
    (by decide +kernel) trivial

private theorem d1295 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5b3a3959893715576745132301 :=
  node lb full 0xab5b3a3959893715576745132301 0 [(0xac,0,0xacab5b3a3959893715576745132301)] [] [(0x1a,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1503 lb,trivial⟩

private theorem d1294 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab3559893715576745132301 :=
  node lb full 0x9c9bab3559893715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x3c,8,9,false,[3,8]),(0x5c,10,11,false,[9,10])]
    (by decide +kernel) trivial

private theorem d1293 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab3559893715576745132301 :=
  node lb full 0x5c5bab3559893715576745132301 0 [] [] [(0x13,24,24,true,[9]),(0x1c,0,1,false,[0,1]),(0x3c,8,9,false,[3,8]),(0x9c,10,11,false,[5,10])]
    (by decide +kernel) trivial

private theorem d1292 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c9c9bab39893715576745132301 :=
  node lb full 0x5c9c9bab39893715576745132301 0 [(0x35,0,0x355c9c9bab39893715576745132301)] [] [(0x13,24,24,false,[]),(0x15,26,26,true,[12]),(0x3c,8,8,false,[8])]
    (by decide +kernel) ⟨d1502 lb,trivial⟩

private theorem d1291 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9b5bab39893715576745132301 :=
  node lb full 0x9c9b5bab39893715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x15,26,26,false,[]),(0x35,8,9,false,[3,8]),(0x3c,24,24,true,[12]),(0x5c,24,24,false,[])]
    (by decide +kernel) trivial

private theorem d1290 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c3b5bab39893715576745132301 :=
  node lb full 0x5c3b5bab39893715576745132301 0 [] [] [(0x13,24,24,true,[9]),(0x1c,26,26,false,[]),(0x3c,8,9,false,[3,8]),(0x9c,10,11,false,[5,10])]
    (by decide +kernel) trivial

private theorem d1289 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c355bab39893715576745132301 :=
  node lb full 0x5c355bab39893715576745132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x1c,24,24,true,[9]),(0x9b,8,9,false,[3,8]),(0x9c,10,11,false,[3,10]),(0xbc,8,9,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1288 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b5bab5939893715576745132301 :=
  node lb full 0x3b5bab5939893715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x15,26,26,false,[]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x5c,10,11,false,[5,10])]
    (by decide +kernel) trivial

private theorem d1287 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc5a5939893715576745132301 :=
  node lb full 0xacbc5a5939893715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x1a,27,27,true,[12]),(0x3a,11,12,false,[3,11]),(0x3c,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1286 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cacbc3a39893715576745132301 :=
  node lb full 0x9cacbc3a39893715576745132301 0 [(0x59,0,0x5cacbc593a39893715576745132301)] [] [(0x19,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x5a,11,12,false,[5,11]),(0x9a,24,24,false,[])]
    (by decide +kernel) ⟨d1494 lb,trivial⟩

private theorem d1285 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5cacbc3a39893715576745132301 :=
  node lb full 0x5cacbc3a39893715576745132301 0 [(0x59,0,0x5cacbc593a39893715576745132301),(0x5a,0,0xac5aacbc3a39893715576745132301)] [] [(0x15,24,24,true,[9]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1494 lb,d1501 lb,trivial⟩

private theorem d1284 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5aacbc3a39893715576745132301 :=
  node lb full 0x5aacbc3a39893715576745132301 0 [(0xac,0,0xac5aacbc3a39893715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x9a,11,12,false,[5,11]),(0x9c,11,12,false,[5,11])]
    (by decide +kernel) ⟨d1501 lb,trivial⟩

private theorem d1283 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a9cbc3a39893715576745132301 :=
  node lb full 0x9a9cbc3a39893715576745132301 0 [(0x5a,0,0x5a9a9cbc3a39893715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x59,11,12,false,[5,11])]
    (by decide +kernel) ⟨d1500 lb,trivial⟩

private theorem d1282 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a5cbc3a39893715576745132301 :=
  node lb full 0x5a5cbc3a39893715576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x9a,11,12,false,[5,11]),(0x9c,8,9,false,[3,8]),(0xac,8,9,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1281 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab3a39893715576745132301 :=
  node lb full 0x9c9bab3a39893715576745132301 0 [(0x5c,0,0x5c9c9bab3a39893715576745132301)] [] [(0x1c,24,24,false,[])]
    (by decide +kernel) ⟨d1499 lb,trivial⟩

private theorem d1280 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab3a39893715576745132301 :=
  node lb full 0x5c5bab3a39893715576745132301 0 [(0x9c,0,0x9c5c5bab3a39893715576745132301)] [] [(0x1c,24,24,true,[9])]
    (by decide +kernel) ⟨d1498 lb,trivial⟩

private theorem d1279 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc5a3a39893715576745132301 :=
  node lb full 0x9cbc5a3a39893715576745132301 0 [(0x59,0,0x599cbc5a3a39893715576745132301)] [] [(0x15,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x9a,11,11,false,[11])]
    (by decide +kernel) ⟨d1497 lb,trivial⟩

private theorem d1278 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5b5a3a39893715576745132301 :=
  node lb full 0xbc5b5a3a39893715576745132301 0 [(0x9c,0,0x9cbc5b5a3a39893715576745132301)] [] [(0x9a,11,11,false,[5]),(0xac,11,11,false,[5])]
    (by decide +kernel) ⟨d1496 lb,trivial⟩

private theorem d1277 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9b5b5a3a39893715576745132301 :=
  node lb full 0x9b5b5a3a39893715576745132301 0 [(0x9c,0,0x9c9b5b5a3a39893715576745132301)] [] [(0x19,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x9a,11,11,false,[5]),(0xac,11,11,false,[5])]
    (by decide +kernel) ⟨d1495 lb,trivial⟩

private theorem d1276 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc593a39893715576745132301 :=
  node lb full 0xacbc593a39893715576745132301 0 [(0x5c,0,0x5cacbc593a39893715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x5a,11,12,false,[5,11])]
    (by decide +kernel) ⟨d1494 lb,trivial⟩

private theorem d1275 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5cbc593a39893715576745132301 :=
  node lb full 0x5cbc593a39893715576745132301 0 [] [] [(0x15,27,27,true,[12]),(0x1a,24,24,false,[]),(0x5a,11,12,false,[5,11]),(0xac,8,9,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1274 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5b593a39893715576745132301 :=
  node lb full 0xbc5b593a39893715576745132301 0 [] [] [(0x1a,24,24,false,[]),(0xac,8,9,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1273 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac5b593a39893715576745132301 :=
  node lb full 0xac5b593a39893715576745132301 0 [(0xbc,0,0xbcac5b593a39893715576745132301)] [] []
    (by decide +kernel) ⟨d1493 lb,trivial⟩

private theorem d1272 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5b593a39893715576745132301 :=
  node lb full 0xab5b593a39893715576745132301 0 [(0xac,0,0xacab5b593a39893715576745132301)] [] [(0x1a,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1492 lb,trivial⟩

private theorem d1271 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a593a39893715576745132301 :=
  node lb full 0xbc5a593a39893715576745132301 0 [(0x5c,0,0xbc5b5a593a39893715576745132301)] [] [(0x15,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0xac,11,11,false,[11])]
    (by decide +kernel) ⟨d1491 lb,trivial⟩

private theorem d1270 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5a593a39893715576745132301 :=
  node lb full 0xab5a593a39893715576745132301 0 [] [] [(0x15,24,24,false,[]),(0x1c,12,12,false,[1]),(0x5c,12,12,false,[5])]
    (by decide +kernel) trivial

private theorem d1269 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b5a593a39893715576745132301 :=
  node lb full 0x5b5a593a39893715576745132301 0 [(0xbc,0,0xbc5b5a593a39893715576745132301)] [] [(0x1b,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0xab,11,11,false,[5]),(0xac,11,11,false,[5])]
    (by decide +kernel) ⟨d1491 lb,trivial⟩

private theorem d1268 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab3539893715576745132301 :=
  node lb full 0x9c9bab3539893715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x3c,8,9,false,[3,8]),(0x5c,10,11,false,[9,10])]
    (by decide +kernel) trivial

private theorem d1267 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab3539893715576745132301 :=
  node lb full 0x5c5bab3539893715576745132301 0 [] [] [(0x13,24,24,true,[9]),(0x1c,0,1,false,[0,1]),(0x3c,8,9,false,[3,8]),(0x9c,10,11,false,[5,10])]
    (by decide +kernel) trivial

private theorem d1266 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c3aacbc9a583715576745132301 :=
  node lb full 0x8c3aacbc9a583715576745132301 0 [(0x8a,0,0x8cbc8a3b3a9a583715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x18,25,25,false,[]),(0x38,16,18,false,[])]
    (by decide +kernel) ⟨d1489 lb,trivial⟩

private theorem d1265 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a3aacbc9a583715576745132301 :=
  node lb full 0x8a3aacbc9a583715576745132301 0 [(0x8c,0,0x8cbc8a3b3a9a583715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x38,16,18,false,[])]
    (by decide +kernel) ⟨d1489 lb,trivial⟩

private theorem d1264 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3b3a9a583715576745132301 :=
  node lb full 0xacbc3b3a9a583715576745132301 0 [(0x8a,0,0x8cbc8a3b3a9a583715576745132301)] [] [(0x1a,25,25,false,[])]
    (by decide +kernel) ⟨d1489 lb,trivial⟩

private theorem d1263 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc3b3a9a583715576745132301 :=
  node lb full 0x8cbc3b3a9a583715576745132301 0 [(0x8a,0,0x8cbc8a3b3a9a583715576745132301)] [] [(0x18,25,25,true,[10])]
    (by decide +kernel) ⟨d1489 lb,trivial⟩

private theorem d1262 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c8b3b3a9a583715576745132301 :=
  node lb full 0x8c8b3b3a9a583715576745132301 0 [(0xac,0,0xac8c8b3b3a9a583715576745132301)] [] [(0x1c,25,25,true,[10])]
    (by decide +kernel) ⟨d1490 lb,trivial⟩

private theorem d1261 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8a3b3a9a583715576745132301 :=
  node lb full 0xbc8a3b3a9a583715576745132301 0 [(0x8c,0,0x8cbc8a3b3a9a583715576745132301)] [] []
    (by decide +kernel) ⟨d1489 lb,trivial⟩

private theorem d1260 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c8a3b3a9a583715576745132301 :=
  node lb full 0x8c8a3b3a9a583715576745132301 0 [(0xbc,0,0xbc8c8a3b3a9a583715576745132301)] [] [(0x1b,25,25,false,[])]
    (by decide +kernel) ⟨d1488 lb,trivial⟩

private theorem d1259 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c5aacbc9a383715576745132301 :=
  node lb full 0x8c5aacbc9a383715576745132301 0 [(0x8a,0,0x8cbc8a5b5a9a383715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x18,25,25,false,[]),(0x58,16,20,false,[])]
    (by decide +kernel) ⟨d1486 lb,trivial⟩

private theorem d1258 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a5aacbc9a383715576745132301 :=
  node lb full 0x8a5aacbc9a383715576745132301 0 [(0x8c,0,0x8cbc8a5b5a9a383715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x58,16,20,false,[])]
    (by decide +kernel) ⟨d1486 lb,trivial⟩

private theorem d1257 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc5b5a9a383715576745132301 :=
  node lb full 0xacbc5b5a9a383715576745132301 0 [(0x8a,0,0x8cbc8a5b5a9a383715576745132301)] [] [(0x1a,25,25,false,[])]
    (by decide +kernel) ⟨d1486 lb,trivial⟩

private theorem d1256 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc5b5a9a383715576745132301 :=
  node lb full 0x8cbc5b5a9a383715576745132301 0 [(0x8a,0,0x8cbc8a5b5a9a383715576745132301)] [] [(0x18,25,25,true,[10])]
    (by decide +kernel) ⟨d1486 lb,trivial⟩

private theorem d1255 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c8b5b5a9a383715576745132301 :=
  node lb full 0x8c8b5b5a9a383715576745132301 0 [(0xac,0,0xac8c8b5b5a9a383715576745132301)] [] [(0x1c,25,25,true,[10])]
    (by decide +kernel) ⟨d1487 lb,trivial⟩

private theorem d1254 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8a5b5a9a383715576745132301 :=
  node lb full 0xbc8a5b5a9a383715576745132301 0 [(0x8c,0,0x8cbc8a5b5a9a383715576745132301)] [] []
    (by decide +kernel) ⟨d1486 lb,trivial⟩

private theorem d1253 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c8a5b5a9a383715576745132301 :=
  node lb full 0x8c8a5b5a9a383715576745132301 0 [(0xbc,0,0xbc8c8a5b5a9a383715576745132301)] [] [(0x1b,25,25,false,[])]
    (by decide +kernel) ⟨d1485 lb,trivial⟩

private theorem d1252 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8bab8959383715576745132301 :=
  node lb full 0xbc8bab8959383715576745132301 0 [] [] [(0x18,26,26,false,[])]
    (by decide +kernel) trivial

private theorem d1251 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c8bab8959383715576745132301 :=
  node lb full 0x8c8bab8959383715576745132301 0 [] [] [(0x1c,26,26,true,[11]),(0xbc,12,12,false,[8])]
    (by decide +kernel) trivial

private theorem d1250 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc8a8959383715576745132301 :=
  node lb full 0xacbc8a8959383715576745132301 0 [] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) trivial

private theorem d1249 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b9bab89353715576745132301 :=
  node lb full 0x5c5b9bab89353715576745132301 0 [] [] [(0x19,0,1,false,[0,1]),(0x1c,24,24,false,[]),(0x39,8,9,false,[3,8]),(0x3c,24,24,false,[]),(0x9c,24,24,true,[12])]
    (by decide +kernel) trivial

private theorem d1248 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b9bab89353715576745132301 :=
  node lb full 0x3c3b9bab89353715576745132301 0 [(0x59,0,0x3c3b5bab5989353715576745132301),(0x9c,0,0x9c9bab3a3989353715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1c,24,24,false,[]),(0x5c,12,12,false,[3])]
    (by decide +kernel) ⟨d1483 lb,d1477 lb,trivial⟩

private theorem d1247 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c399bab89353715576745132301 :=
  node lb full 0x9c399bab89353715576745132301 0 [(0xbc,0,0xbc9c399bab89353715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x5b,8,9,false,[3,8]),(0x5c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1484 lb,trivial⟩

private theorem d1246 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b5bab5989353715576745132301 :=
  node lb full 0x3b5bab5989353715576745132301 0 [(0x3c,0,0x3c3b5bab5989353715576745132301)] [] [(0x13,24,24,false,[]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x5c,8,9,false,[5,8])]
    (by decide +kernel) ⟨d1483 lb,trivial⟩

private theorem d1245 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc5a5989353715576745132301 :=
  node lb full 0xacbc5a5989353715576745132301 0 [] [] [(0x1a,0,1,false,[0,1]),(0x3a,11,12,false,[3,11]),(0x3c,24,11,false,[11])]
    (by decide +kernel) trivial

private theorem d1244 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab5a5989353715576745132301 :=
  node lb full 0x3bab5a5989353715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x3c,24,12,false,[3])]
    (by decide +kernel) trivial

private theorem d1243 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a5a5989353715576745132301 :=
  node lb full 0xbc3a5a5989353715576745132301 0 [(0x3c,0,0xbc3b3a5a5989353715576745132301)] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0xac,11,11,false,[11])]
    (by decide +kernel) ⟨d1482 lb,trivial⟩

private theorem d1242 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b3a5a5989353715576745132301 :=
  node lb full 0x3b3a5a5989353715576745132301 0 [(0xbc,0,0xbc3b3a5a5989353715576745132301)] [] [(0x1b,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0xab,11,11,false,[3]),(0xac,11,11,false,[3])]
    (by decide +kernel) ⟨d1482 lb,trivial⟩

private theorem d1241 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab3989353715576745132301 :=
  node lb full 0x9c9bab3989353715576745132301 0 [(0x3c,0,0x9c9bab3a3989353715576745132301)] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x5c,10,11,false,[9,10])]
    (by decide +kernel) ⟨d1477 lb,trivial⟩

private theorem d1240 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab3989353715576745132301 :=
  node lb full 0x5c5bab3989353715576745132301 0 [] [] [(0x13,24,24,true,[9]),(0x1c,0,1,false,[0,1]),(0x3c,8,9,false,[3,8]),(0x9c,10,11,false,[5,10])]
    (by decide +kernel) trivial

private theorem d1239 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab593989353715576745132301 :=
  node lb full 0x5bab593989353715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x5c,10,11,false,[5,10])]
    (by decide +kernel) trivial

private theorem d1238 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a593989353715576745132301 :=
  node lb full 0xbc5a593989353715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x3c,8,9,false,[3,8]),(0xac,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d1237 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5a593989353715576745132301 :=
  node lb full 0xab5a593989353715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x1c,12,12,false,[1]),(0x3c,12,12,false,[3])]
    (by decide +kernel) trivial

private theorem d1236 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3a3989353715576745132301 :=
  node lb full 0xacbc3a3989353715576745132301 0 [(0x3b,0,0xac3bbc3a3989353715576745132301),(0x9c,0,0x9cacbc3a3989353715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x59,8,9,false,[3,8]),(0x5a,26,26,true,[10,12]),(0x5c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1479 lb,d1481 lb,trivial⟩

private theorem d1235 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc3a3989353715576745132301 :=
  node lb full 0x9cbc3a3989353715576745132301 0 [(0x3b,0,0x9c3bbc3a3989353715576745132301),(0x9a,0,0x9a9cbc3a3989353715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,24,24,false,[]),(0x59,8,9,false,[3,8]),(0x5a,10,10,false,[3])]
    (by decide +kernel) ⟨d1478 lb,d1480 lb,trivial⟩

private theorem d1234 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bbc3a3989353715576745132301 :=
  node lb full 0x3bbc3a3989353715576745132301 0 [(0x9c,0,0x9c3bbc3a3989353715576745132301),(0xac,0,0xac3bbc3a3989353715576745132301)] [] [(0x1a,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x59,8,9,false,[8]),(0x5a,10,10,false,[]),(0x5b,10,10,true,[11]),(0x5c,8,9,false,[8]),(0xab,11,11,false,[]),(0xbc,10,10,false,[])]
    (by decide +kernel) ⟨d1478 lb,d1479 lb,trivial⟩

private theorem d1233 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab3a3989353715576745132301 :=
  node lb full 0x9bab3a3989353715576745132301 0 [(0x9c,0,0x9c9bab3a3989353715576745132301)] [] [(0x19,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x59,8,9,false,[3,8]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d1477 lb,trivial⟩

private theorem d1232 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a38353715576745132301 :=
  node lb full 0x8cacbc9a38353715576745132301 0 [(0x5a,0,0x5a8cacbc9a38353715576745132301),(0x8a,0,0xac8aacbc9a38353715576745132301)] [] [(0x18,25,25,false,[]),(0x1a,0,1,false,[0,1]),(0x58,8,8,false,[3])]
    (by decide +kernel) ⟨d1476 lb,d1475 lb,trivial⟩

private theorem d1231 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8aacbc9a38353715576745132301 :=
  node lb full 0x8aacbc9a38353715576745132301 0 [(0xac,0,0xac8aacbc9a38353715576745132301)] [] [(0x18,0,1,false,[0,1]),(0x58,24,24,true,[8,10]),(0x5a,9,10,false,[8,9]),(0x5c,9,10,false,[8,9])]
    (by decide +kernel) ⟨d1475 lb,trivial⟩

private theorem d1230 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5cacbc9a38353715576745132301 :=
  node lb full 0x5cacbc9a38353715576745132301 0 [] [] [(0x15,25,25,false,[]),(0x1a,0,1,false,[0,1]),(0x58,16,18,true,[8]),(0x5a,25,25,true,[10]),(0x8a,9,10,false,[8,9])]
    (by decide +kernel) trivial

private theorem d1229 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8b8a9a38353715576745132301 :=
  node lb full 0xbc8b8a9a38353715576745132301 0 [] [] [(0x5a,11,11,false,[8]),(0x5c,9,10,false,[8,9]),(0xac,11,11,false,[8])]
    (by decide +kernel) trivial

private theorem d1228 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc5a9a38353715576745132301 :=
  node lb full 0x8cbc5a9a38353715576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x18,27,27,true,[12]),(0x58,11,12,false,[5,11]),(0x5c,9,9,false,[9])]
    (by decide +kernel) trivial

private theorem d1227 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5b5a9a38353715576745132301 :=
  node lb full 0xbc5b5a9a38353715576745132301 0 [] [] [(0x8c,8,25,false,[3])]
    (by decide +kernel) trivial

private theorem d1226 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b5b5a9a38353715576745132301 :=
  node lb full 0x8b5b5a9a38353715576745132301 0 [(0x8c,0,0x8c8b5b5a9a38353715576745132301)] [] [(0x18,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1474 lb,trivial⟩

private theorem d1225 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc585a9a38353715576745132301 :=
  node lb full 0xbc585a9a38353715576745132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,9,10,false,[5,9]),(0x8c,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d1224 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab8938353715576745132301 :=
  node lb full 0x9c9bab8938353715576745132301 0 [] [] [(0x1c,0,1,false,[0,1]),(0x5c,10,11,false,[9,10])]
    (by decide +kernel) trivial

private theorem d1223 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab8938353715576745132301 :=
  node lb full 0x5c5bab8938353715576745132301 0 [] [] [(0x1c,0,1,false,[0,1]),(0x9c,10,11,false,[5,10])]
    (by decide +kernel) trivial

private theorem d1222 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a598938353715576745132301 :=
  node lb full 0xbc5a598938353715576745132301 0 [] [] [(0x1c,0,1,false,[0,1]),(0xac,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d1221 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5a598938353715576745132301 :=
  node lb full 0xab5a598938353715576745132301 0 [] [] [(0x1c,12,12,false,[1])]
    (by decide +kernel) trivial

private theorem d1220 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c7c5c5bab597989671545132301 :=
  node lb full 0x3c7c5c5bab597989671545132301 0 [] [] [(0x13,28,28,false,[]),(0x17,0,1,false,[0,1]),(0x37,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1219 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c7c575bab597989671545132301 :=
  node lb full 0x3c7c575bab597989671545132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x35,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1218 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c37575bab597989671545132301 :=
  node lb full 0x3c37575bab597989671545132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1217 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c5c3b5bab597989671545132301 :=
  node lb full 0x7c5c3b5bab597989671545132301 0 [] [] [(0x13,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x37,6,7,false,[3,6])]
    (by decide +kernel) trivial

private theorem d1216 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c573b5bab597989671545132301 :=
  node lb full 0x7c573b5bab597989671545132301 0 [] [] [(0x13,22,22,false,[]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,16,16,false,[]),(0x3c,22,22,true,[12])]
    (by decide +kernel) trivial

private theorem d1215 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x573c3b5bab597989671545132301 :=
  node lb full 0x573c3b5bab597989671545132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x1c,0,0,false,[0]),(0x5c,16,16,false,[]),(0x7c,22,22,true,[12])]
    (by decide +kernel) trivial

private theorem d1214 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c373b5bab597989671545132301 :=
  node lb full 0x5c373b5bab597989671545132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x17,16,16,true,[7]),(0x1c,0,1,false,[0,1]),(0x3c,6,7,false,[3,6]),(0x7c,22,22,true,[12])]
    (by decide +kernel) trivial

private theorem d1213 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c355b7bab397989671545132301 :=
  node lb full 0x3c355b7bab397989671545132301 0 [] [] [(0x15,16,16,true,[5]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x57,16,16,false,[]),(0x5c,12,12,false,[3]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) trivial

private theorem d1212 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c7c3c3bab397989671545132301 :=
  node lb full 0x5c7c3c3bab397989671545132301 0 [] [] [(0x15,28,28,false,[]),(0x17,0,1,false,[0,1]),(0x57,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1211 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c5b3c3bab397989671545132301 :=
  node lb full 0x7c5b3c3bab397989671545132301 0 [] [] [(0x15,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x57,6,7,false,[5,6])]
    (by decide +kernel) trivial

private theorem d1210 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x575b3c3bab397989671545132301 :=
  node lb full 0x575b3c3bab397989671545132301 0 [] [] [(0x15,0,1,false,[0,1]),(0x17,20,20,true,[7]),(0x1c,0,1,false,[0,1]),(0x5c,6,7,false,[5,6]),(0x7c,22,22,true,[12])]
    (by decide +kernel) trivial

private theorem d1209 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c7c373bab397989671545132301 :=
  node lb full 0x5c7c373bab397989671545132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x35,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1208 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c5b373bab397989671545132301 :=
  node lb full 0x7c5b373bab397989671545132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x15,22,22,false,[]),(0x1c,0,1,false,[0,1]),(0x35,20,20,false,[]),(0x5c,22,22,true,[12])]
    (by decide +kernel) trivial

private theorem d1207 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b373bab397989671545132301 :=
  node lb full 0x5c5b373bab397989671545132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x1c,0,0,false,[0]),(0x3c,20,20,false,[]),(0x7c,22,22,true,[12])]
    (by decide +kernel) trivial

private theorem d1206 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c57373bab397989671545132301 :=
  node lb full 0x5c57373bab397989671545132301 0 [] [] [(0x13,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3c,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1205 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a46488cacbc9a68785614132301 :=
  node lb full 0x6a46488cacbc9a68785614132301 0 [(0x3a,0,0x3a6a46488cacbc9a68785614132301)] [] [(0x38,5,23,false,[5]),(0x46,5,6,false,[4,5]),(0x8a,5,23,false,[5])]
    (by decide +kernel) ⟨d1473 lb,trivial⟩

private theorem d1204 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488a8c6aacbc9a68785614132301 :=
  node lb full 0x488a8c6aacbc9a68785614132301 0 [(0x16,0,0x488a8c166aacbc9a68785614132301),(0x38,0,0x38488a8c6aacbc9a68785614132301)] [] [(0x3a,0,1,false,[0,1]),(0x46,20,20,true,[8]),(0x8a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1464 lb,d1472 lb,trivial⟩

private theorem d1203 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a488c6aacbc9a68785614132301 :=
  node lb full 0x4a488c6aacbc9a68785614132301 0 [(0x16,0,0x4a488c166aacbc9a68785614132301),(0x3a,0,0x3a4a488c6aacbc9a68785614132301)] [] [(0x38,5,23,false,[5]),(0x46,20,20,true,[8]),(0x8a,5,23,false,[5])]
    (by decide +kernel) ⟨d1463 lb,d1471 lb,trivial⟩

private theorem d1202 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c4a6aacbc9a68785614132301 :=
  node lb full 0x488c4a6aacbc9a68785614132301 0 [(0x16,0,0x488c4a166aacbc9a68785614132301),(0x38,0,0x38488c4a6aacbc9a68785614132301),(0x3a,0,0x488c3a4a6aacbc9a68785614132301),(0x8a,0,0x488c8a4a6aacbc9a68785614132301)] [] [(0x46,20,20,true,[10])]
    (by decide +kernel) ⟨d1461 lb,d1470 lb,d1468 lb,d1469 lb,trivial⟩

private theorem d1201 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c8a4a6aacbc9a68785614132301 :=
  node lb full 0x8c8a4a6aacbc9a68785614132301 0 [(0x16,0,0x8c8a4a166aacbc9a68785614132301),(0x38,0,0x3a4a6a3cacbc9a3868785614132301),(0x48,0,0x488c8a4a6aacbc9a68785614132301)] [] [(0x46,20,20,false,[])]
    (by decide +kernel) ⟨d1460 lb,d1449 lb,d1469 lb,trivial⟩

private theorem d1200 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c3a4a6aacbc9a68785614132301 :=
  node lb full 0x8c3a4a6aacbc9a68785614132301 0 [(0x16,0,0x8c3a4a166aacbc9a68785614132301),(0x38,0,0x3a4a6a3cacbc9a3868785614132301),(0x48,0,0x488c3a4a6aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x46,20,20,false,[])]
    (by decide +kernel) ⟨d1459 lb,d1449 lb,d1468 lb,trivial⟩

private theorem d1199 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c3a6aacbc9a68785614132301 :=
  node lb full 0x488c3a6aacbc9a68785614132301 0 [(0x16,0,0x488c3a166aacbc9a68785614132301),(0x34,0,0x34488c3a6aacbc9a68785614132301)] [] [(0x36,16,16,false,[]),(0x38,5,23,false,[5]),(0x46,20,20,true,[8])]
    (by decide +kernel) ⟨d1457 lb,d1467 lb,trivial⟩

private theorem d1198 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c343a6aacbc9a68785614132301 :=
  node lb full 0x8c343a6aacbc9a68785614132301 0 [(0x16,0,0x8c343a166aacbc9a68785614132301),(0x38,0,0x388c343a6aacbc9a68785614132301),(0x48,0,0x4c48343a6aacbc9a68785614132301)] [] [(0x36,16,18,true,[4])]
    (by decide +kernel) ⟨d1456 lb,d1466 lb,d1465 lb,trivial⟩

private theorem d1197 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x48343a6aacbc9a68785614132301 :=
  node lb full 0x48343a6aacbc9a68785614132301 0 [(0x16,0,0x48343a166aacbc9a68785614132301),(0x4c,0,0x4c48343a6aacbc9a68785614132301)] [] [(0x34,21,21,false,[]),(0x36,16,18,false,[]),(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1455 lb,d1465 lb,trivial⟩

private theorem d1196 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a8c166aacbc9a68785614132301 :=
  node lb full 0x8a8c166aacbc9a68785614132301 0 [(0x38,0,0x3a166a3cacbc9a3868785614132301),(0x48,0,0x488a8c166aacbc9a68785614132301)] [] [(0x3a,0,1,false,[0]),(0x46,5,6,false,[5]),(0x4a,0,1,false,[0]),(0x68,4,4,false,[]),(0x6a,4,4,false,[])]
    (by decide +kernel) ⟨d1445 lb,d1464 lb,trivial⟩

private theorem d1195 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c166aacbc9a68785614132301 :=
  node lb full 0x488c166aacbc9a68785614132301 0 [(0x3a,0,0x488c3a166aacbc9a68785614132301),(0x46,0,0x46488c166aacbc9a68785614132301),(0x4a,0,0x4a488c166aacbc9a68785614132301)] [] [(0x38,5,23,false,[5]),(0x6a,4,4,false,[]),(0x8a,5,23,false,[5])]
    (by decide +kernel) ⟨d1457 lb,d1462 lb,d1463 lb,trivial⟩

private theorem d1194 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c4a166aacbc9a68785614132301 :=
  node lb full 0x8c4a166aacbc9a68785614132301 0 [(0x38,0,0x4a166a3cacbc9a3868785614132301),(0x3a,0,0x8c3a4a166aacbc9a68785614132301),(0x46,0x8c7b593c2b09,0x464a166aacbc9a3868785614132301),(0x48,0,0x488c4a166aacbc9a68785614132301),(0x8a,0,0x8c8a4a166aacbc9a68785614132301)] [] [(0x68,4,4,false,[])]
    (by decide +kernel) ⟨d1446 lb,d1459 lb,d1451 lb,d1461 lb,d1460 lb,trivial⟩

private theorem d1193 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a4a166aacbc9a68785614132301 :=
  node lb full 0x8a4a166aacbc9a68785614132301 0 [(0x38,0,0x3a4a166aacbc9a3868785614132301),(0x3c,0x8a7b59,0xac4a166aacbc9a3868785614132301),(0x46,0x382705,0x463a4a166aacbc9a68785614132301),(0x8c,0,0x8c8a4a166aacbc9a68785614132301)] [] [(0x48,21,21,false,[]),(0x68,4,4,false,[])]
    (by decide +kernel) ⟨d1450 lb,d1452 lb,d1458 lb,d1460 lb,trivial⟩

private theorem d1192 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x464a166aacbc9a68785614132301 :=
  node lb full 0x464a166aacbc9a68785614132301 0 [(0x38,0,0x464a166aacbc9a3868785614132301),(0x3a,0,0x463a4a166aacbc9a68785614132301),(0x3c,0x8c7b59,0x464a166aacbc9a3868785614132301),(0x8a,0x382705,0x463a4a166aacbc9a68785614132301),(0x8c,0x8c7b593c2b09,0x464a166aacbc9a3868785614132301),(0xac,0xac8c7b59382705,0x463a4a166aacbc9a68785614132301)] [] []
    (by decide +kernel) ⟨d1451 lb,d1458 lb,d1451 lb,d1458 lb,d1451 lb,d1458 lb,trivial⟩

private theorem d1191 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a4a166aacbc9a68785614132301 :=
  node lb full 0x3a4a166aacbc9a68785614132301 0 [(0x38,0,0x3a4a166aacbc9a3868785614132301),(0x3c,0xac8c7b59,0x3a4a166aacbc9a3868785614132301),(0x46,0,0x463a4a166aacbc9a68785614132301),(0x8c,0,0x8c3a4a166aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[])]
    (by decide +kernel) ⟨d1450 lb,d1450 lb,d1458 lb,d1459 lb,trivial⟩

private theorem d1190 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c3a166aacbc9a68785614132301 :=
  node lb full 0x8c3a166aacbc9a68785614132301 0 [(0x34,0,0x8c343a166aacbc9a68785614132301),(0x38,0x8a,0x3a166a3cacbc9a3868785614132301),(0x48,0,0x488c3a166aacbc9a68785614132301)] [] [(0x36,16,4,false,[]),(0x46,5,6,false,[5]),(0x68,4,4,false,[])]
    (by decide +kernel) ⟨d1456 lb,d1445 lb,d1457 lb,trivial⟩

private theorem d1189 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343a166aacbc9a68785614132301 :=
  node lb full 0x343a166aacbc9a68785614132301 0 [(0x36,0,0x36343a166aacbc9a68785614132301),(0x48,0,0x48343a166aacbc9a68785614132301),(0x4c,0xac8c7b59,0x48343a166aacbc9a68785614132301),(0x8c,0,0x8c343a166aacbc9a68785614132301)] [] []
    (by decide +kernel) ⟨d1454 lb,d1455 lb,d1455 lb,d1456 lb,trivial⟩

private theorem d1188 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c3cbc3a6a9a68785614132301 :=
  node lb full 0x488c3cbc3a6a9a68785614132301 0 [(0x34,0,0x34488c3cbc3a6a9a68785614132301)] [] [(0x36,5,6,false,[3,5]),(0x46,16,18,true,[8])]
    (by decide +kernel) ⟨d1453 lb,trivial⟩

private theorem d1187 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c343cbc3a6a9a68785614132301 :=
  node lb full 0x8c343cbc3a6a9a68785614132301 0 [] [] [(0x36,5,6,false,[3,5]),(0x38,21,21,false,[]),(0x68,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1186 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x48343cbc3a6a9a68785614132301 :=
  node lb full 0x48343cbc3a6a9a68785614132301 0 [] [] [(0x34,21,21,false,[]),(0x36,5,6,false,[3,5]),(0x46,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1185 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a9a9cbc4a496968785614132301 :=
  node lb full 0x3a9a9cbc4a496968785614132301 0 [(0x38,0,0x3a9a9cbc4a49693868785614132301)] [] [(0x39,16,16,false,[])]
    (by decide +kernel) ⟨d1423 lb,trivial⟩

private theorem d1184 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc4a39496968785614132301 :=
  node lb full 0x8cacbc4a39496968785614132301 0 [(0x38,0,0x3cacbc4a3949693868785614132301)] [] [(0x3a,16,18,true,[10]),(0x8a,21,21,false,[])]
    (by decide +kernel) ⟨d1416 lb,trivial⟩

private theorem d1183 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc4a39496968785614132301 :=
  node lb full 0x3cacbc4a39496968785614132301 0 [(0x38,0,0x3cacbc4a3949693868785614132301)] [] [(0x3a,16,18,false,[])]
    (by decide +kernel) ⟨d1416 lb,trivial⟩

private theorem d1182 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac4a6aacbc9a3868785614132301 :=
  node lb full 0xac4a6aacbc9a3868785614132301 0 [(0x16,0,0xac4a166aacbc9a3868785614132301),(0x3a,0,0x3a4a6a3cacbc9a3868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[]),(0x46,20,20,false,[]),(0x4a,25,25,false,[])]
    (by decide +kernel) ⟨d1452 lb,d1449 lb,trivial⟩

private theorem d1181 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a4a6aacbc9a3868785614132301 :=
  node lb full 0x3a4a6aacbc9a3868785614132301 0 [(0x16,0,0x3a4a166aacbc9a3868785614132301),(0x3c,0,0x3a4a6a3cacbc9a3868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[]),(0x46,20,20,false,[])]
    (by decide +kernel) ⟨d1450 lb,d1449 lb,trivial⟩

private theorem d1180 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a166aacbc9a3868785614132301 :=
  node lb full 0x4a166aacbc9a3868785614132301 0 [(0x3a,0,0x3a4a166aacbc9a3868785614132301),(0x3c,0,0x4a166a3cacbc9a3868785614132301),(0x46,0,0x464a166aacbc9a3868785614132301),(0xac,0,0xac4a166aacbc9a3868785614132301)] [] [(0x34,4,21,false,[]),(0x36,16,4,false,[])]
    (by decide +kernel) ⟨d1450 lb,d1446 lb,d1451 lb,d1452 lb,trivial⟩

private theorem d1179 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a6a3cacbc9a3868785614132301 :=
  node lb full 0x4a6a3cacbc9a3868785614132301 0 [(0x16,0,0x4a166a3cacbc9a3868785614132301),(0x34,0,0x344a6a3cacbc9a3868785614132301),(0x3a,0,0x3a4a6a3cacbc9a3868785614132301)] [] [(0x36,16,16,false,[]),(0x46,20,20,true,[10])]
    (by decide +kernel) ⟨d1446 lb,d1448 lb,d1449 lb,trivial⟩

private theorem d1178 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a6a3cacbc9a3868785614132301 :=
  node lb full 0x3a6a3cacbc9a3868785614132301 0 [(0x16,0,0x3a166a3cacbc9a3868785614132301),(0x34,0,0x343a6a3cacbc9a3868785614132301)] [] [(0x36,16,16,false,[]),(0x46,5,6,false,[4,5]),(0x4a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1445 lb,d1447 lb,trivial⟩

private theorem d1177 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x166a3cacbc9a3868785614132301 :=
  node lb full 0x166a3cacbc9a3868785614132301 0 [(0x34,0,0x166a343cacbc9a3868785614132301),(0x3a,0,0x3a166a3cacbc9a3868785614132301),(0x4a,0,0x4a166a3cacbc9a3868785614132301)] [] [(0x36,16,4,false,[]),(0x46,5,6,false,[5]),(0x6a,4,4,false,[])]
    (by decide +kernel) ⟨d1442 lb,d1445 lb,d1446 lb,trivial⟩

private theorem d1176 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a343cacbc9a3868785614132301 :=
  node lb full 0x6a343cacbc9a3868785614132301 0 [(0x16,0,0x166a343cacbc9a3868785614132301),(0x3a,0,0x3a6a343cacbc9a3868785614132301),(0x4a,0,0x4a6a343cacbc9a3868785614132301)] [] [(0x36,16,18,true,[4])]
    (by decide +kernel) ⟨d1442 lb,d1443 lb,d1444 lb,trivial⟩

private theorem d1175 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x36343cacbc9a3868785614132301 :=
  node lb full 0x36343cacbc9a3868785614132301 0 [(0x6a,0,0x6a36343cacbc9a3868785614132301)] [] [(0x3a,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1441 lb,trivial⟩

private theorem d1174 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a6aacbc3a9a3868785614132301 :=
  node lb full 0x4a6aacbc3a9a3868785614132301 0 [(0x34,0,0x344a6aacbc3a9a3868785614132301)] [] [(0x36,5,6,false,[3,5]),(0x3a,9,9,false,[9]),(0x46,20,20,true,[10])]
    (by decide +kernel) ⟨d1440 lb,trivial⟩

private theorem d1173 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a6aacbc3a9a3868785614132301 :=
  node lb full 0x3a6aacbc3a9a3868785614132301 0 [] [] [(0x34,9,10,false,[3,9]),(0x36,5,6,false,[3,5]),(0x46,5,6,false,[4,5]),(0x4a,0,1,false,[0,1])]
    (by decide +kernel) trivial

private theorem d1172 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4aac6cbc3a9a3868785614132301 :=
  node lb full 0x4aac6cbc3a9a3868785614132301 0 [(0x34,0,0x344aac6cbc3a9a3868785614132301)] [] [(0x36,5,6,false,[3,5]),(0x46,16,18,true,[10])]
    (by decide +kernel) ⟨d1439 lb,trivial⟩

private theorem d1171 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6aacbc3b3a9a3868785614132301 :=
  node lb full 0x6aacbc3b3a9a3868785614132301 0 [] [] [(0x46,5,6,false,[4,5]),(0x4a,0,1,false,[0,1])]
    (by decide +kernel) trivial

private theorem d1170 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4aacbc3b3a9a3868785614132301 :=
  node lb full 0x4aacbc3b3a9a3868785614132301 0 [(0x46,0,0x464aacbc3b3a9a3868785614132301)] [] [(0x6a,5,5,false,[5])]
    (by decide +kernel) ⟨d1438 lb,trivial⟩

private theorem d1169 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c4b6b3b3a9a3868785614132301 :=
  node lb full 0x4c4b6b3b3a9a3868785614132301 0 [(0xac,0,0xac4c4b6b3b3a9a3868785614132301)] [] [(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d1437 lb,trivial⟩

private theorem d1168 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac4c4b3b3a9a3868785614132301 :=
  node lb full 0xac4c4b3b3a9a3868785614132301 0 [(0x6a,0,0x6aac4c4b3b3a9a3868785614132301),(0x6b,0,0xac6b4c4b3b3a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d1436 lb,d1434 lb,trivial⟩

private theorem d1167 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab4c4b3b3a9a3868785614132301 :=
  node lb full 0xab4c4b3b3a9a3868785614132301 0 [] [] [(0x6a,21,21,true,[10]),(0x6c,5,6,false,[5,6]),(0xac,20,20,true,[12])]
    (by decide +kernel) trivial

private theorem d1166 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c4c4b3b3a9a3868785614132301 :=
  node lb full 0x6c4c4b3b3a9a3868785614132301 0 [(0xac,0,0xac6c4c4b3b3a9a3868785614132301)] [] [(0xab,5,6,false,[5,6]),(0xbc,5,6,false,[5,6])]
    (by decide +kernel) ⟨d1435 lb,trivial⟩

private theorem d1165 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b4c4b3b3a9a3868785614132301 :=
  node lb full 0x6b4c4b3b3a9a3868785614132301 0 [(0xac,0,0xac6b4c4b3b3a9a3868785614132301)] [] [(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d1434 lb,trivial⟩

private theorem d1164 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c464b3b3a9a3868785614132301 :=
  node lb full 0x6c464b3b3a9a3868785614132301 0 [(0xac,0,0xac6c464b3b3a9a3868785614132301)] [] [(0xab,5,6,false,[4,5]),(0xbc,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1433 lb,trivial⟩

private theorem d1163 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6aacbc363a9a3868785614132301 :=
  node lb full 0x6aacbc363a9a3868785614132301 0 [] [] [(0x34,5,6,false,[3,5]),(0x36,5,6,false,[3,5]),(0x46,11,12,false,[4,11]),(0x4a,0,1,false,[0,1])]
    (by decide +kernel) trivial

private theorem d1162 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4aacbc363a9a3868785614132301 :=
  node lb full 0x4aacbc363a9a3868785614132301 0 [(0x6a,0,0x6a4aacbc363a9a3868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x46,11,12,false,[4,11])]
    (by decide +kernel) ⟨d1432 lb,trivial⟩

private theorem d1161 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x466cbc363a9a3868785614132301 :=
  node lb full 0x466cbc363a9a3868785614132301 0 [] [] [(0x34,5,6,false,[3,5]),(0x6a,11,12,false,[4,11]),(0x6c,0,1,false,[0,1]),(0xac,0,1,false,[0,1])]
    (by decide +kernel) trivial

private theorem d1160 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c4b6b363a9a3868785614132301 :=
  node lb full 0x4c4b6b363a9a3868785614132301 0 [(0xac,0,0xac4c4b6b363a9a3868785614132301)] [] [(0x3c,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1431 lb,trivial⟩

private theorem d1159 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc46363a9a3868785614132301 :=
  node lb full 0xacbc46363a9a3868785614132301 0 [(0x4a,0,0x4aacbc46363a9a3868785614132301)] [] [(0x34,20,20,true,[6]),(0x3a,5,6,false,[3,5]),(0x6a,11,11,false,[11])]
    (by decide +kernel) ⟨d1430 lb,trivial⟩

private theorem d1158 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4b46363a9a3868785614132301 :=
  node lb full 0xbc4b46363a9a3868785614132301 0 [(0xac,0,0xacbc4b46363a9a3868785614132301)] [] [(0x6a,11,11,false,[4]),(0x6c,11,11,false,[4])]
    (by decide +kernel) ⟨d1429 lb,trivial⟩

private theorem d1157 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6aacbc343a9a3868785614132301 :=
  node lb full 0x6aacbc343a9a3868785614132301 0 [(0x4a,0,0x4a6aacbc343a9a3868785614132301)] [] [(0x36,5,6,false,[3,5]),(0x3a,9,10,false,[3,9])]
    (by decide +kernel) ⟨d1428 lb,trivial⟩

private theorem d1156 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac6cbc343a9a3868785614132301 :=
  node lb full 0xac6cbc343a9a3868785614132301 0 [] [] [(0x36,5,6,false,[3,5]),(0x3a,27,27,false,[]),(0x6a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1155 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c6cbc343a9a3868785614132301 :=
  node lb full 0x4c6cbc343a9a3868785614132301 0 [] [] [(0x34,27,27,false,[]),(0x36,5,6,false,[3,5]),(0x46,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1154 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x494c3c3bab693868785614132301 :=
  node lb full 0x494c3c3bab693868785614132301 0 [(0x9b,0,0x9b494c3c3bab693868785614132301)] [] [(0x9c,5,6,false,[5,6]),(0xbc,5,6,false,[5,6])]
    (by decide +kernel) ⟨d1427 lb,trivial⟩

private theorem d1153 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c49343bab693868785614132301 :=
  node lb full 0x4c49343bab693868785614132301 0 [(0xbc,0,0xbc4c49343bab693868785614132301)] [] [(0x3c,10,11,false,[3,10])]
    (by decide +kernel) ⟨d1426 lb,trivial⟩

private theorem d1152 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c9c9bab49693868785614132301 :=
  node lb full 0x3c9c9bab49693868785614132301 0 [(0x34,0,0x343c9c9bab49693868785614132301)] [] [(0x4c,4,4,false,[1])]
    (by decide +kernel) ⟨d1425 lb,trivial⟩

private theorem d1151 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9b3bab49693868785614132301 :=
  node lb full 0x9c9b3bab49693868785614132301 0 [] [] [(0x34,10,11,false,[3,10]),(0x3c,20,20,false,[]),(0x4c,20,20,true,[12])]
    (by decide +kernel) trivial

private theorem d1150 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c343bab49693868785614132301 :=
  node lb full 0x4c343bab49693868785614132301 0 [(0xbc,0,0xbc4c343bab49693868785614132301)] [] [(0x9b,10,11,false,[3,10]),(0x9c,10,11,false,[3,10])]
    (by decide +kernel) ⟨d1424 lb,trivial⟩

private theorem d1149 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cacbc4a49693868785614132301 :=
  node lb full 0x9cacbc4a49693868785614132301 0 [(0x39,0,0x3cacbc4a3949693868785614132301)] [] [(0x3a,11,12,false,[3,11]),(0x9a,20,20,false,[])]
    (by decide +kernel) ⟨d1416 lb,trivial⟩

private theorem d1148 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc4a49693868785614132301 :=
  node lb full 0x3cacbc4a49693868785614132301 0 [(0x39,0,0x3cacbc4a3949693868785614132301),(0x3a,0,0xacbc3b3a4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1416 lb,d1420 lb,trivial⟩

private theorem d1147 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3aacbc4a49693868785614132301 :=
  node lb full 0x3aacbc4a49693868785614132301 0 [(0xac,0,0xacbc3b3a4a49693868785614132301)] [] [(0x9a,11,12,false,[3,11]),(0x9c,11,12,false,[3,11])]
    (by decide +kernel) ⟨d1420 lb,trivial⟩

private theorem d1146 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a9cbc4a49693868785614132301 :=
  node lb full 0x9a9cbc4a49693868785614132301 0 [(0x3a,0,0x3a9a9cbc4a49693868785614132301)] [] [(0x39,11,12,false,[3,11])]
    (by decide +kernel) ⟨d1423 lb,trivial⟩

private theorem d1145 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac3cbc4a49693868785614132301 :=
  node lb full 0xac3cbc4a49693868785614132301 0 [(0x39,0,0xac3cbc4a3949693868785614132301),(0x3a,0,0xacbc3b3a4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1415 lb,d1420 lb,trivial⟩

private theorem d1144 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c3cbc4a49693868785614132301 :=
  node lb full 0x9c3cbc4a49693868785614132301 0 [] [] [(0x39,20,20,false,[]),(0x3a,11,12,false,[3,11]),(0x9a,20,20,true,[10])]
    (by decide +kernel) trivial

private theorem d1143 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a3cbc4a49693868785614132301 :=
  node lb full 0x3a3cbc4a49693868785614132301 0 [(0xac,0,0xacbc3b3a4a49693868785614132301)] [] [(0x9a,11,12,false,[3,11]),(0x9c,11,12,false,[3,11])]
    (by decide +kernel) ⟨d1420 lb,trivial⟩

private theorem d1142 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3a4a49693868785614132301 :=
  node lb full 0xacbc3a4a49693868785614132301 0 [(0x3a,0,0xacbc3b3a4a49693868785614132301),(0x9a,0,0x9cbc9a3a4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1420 lb,d1421 lb,trivial⟩

private theorem d1141 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc3a4a49693868785614132301 :=
  node lb full 0x9cbc3a4a49693868785614132301 0 [(0x39,0,0x399cbc3a4a49693868785614132301),(0x9a,0,0x9cbc9a3a4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1422 lb,d1421 lb,trivial⟩

private theorem d1140 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a3a4a49693868785614132301 :=
  node lb full 0xbc9a3a4a49693868785614132301 0 [(0x3c,0,0xbc9a3b3a4a49693868785614132301),(0x9c,0,0x9cbc9a3a4a49693868785614132301)] [] [(0x39,20,20,false,[])]
    (by decide +kernel) ⟨d1417 lb,d1421 lb,trivial⟩

private theorem d1139 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3b3a4a49693868785614132301 :=
  node lb full 0xbc3b3a4a49693868785614132301 0 [(0x9a,0,0xbc9a3b3a4a49693868785614132301),(0x9c,0,0x9cbc3b3a4a49693868785614132301),(0xac,0,0xacbc3b3a4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1417 lb,d1419 lb,d1420 lb,trivial⟩

private theorem d1138 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9b3b3a4a49693868785614132301 :=
  node lb full 0x9b3b3a4a49693868785614132301 0 [(0x9c,0,0x9c9b3b3a4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1418 lb,trivial⟩

private theorem d1137 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a3b3a4a49693868785614132301 :=
  node lb full 0x9a3b3a4a49693868785614132301 0 [(0xbc,0,0xbc9a3b3a4a49693868785614132301)] [] [(0x9b,26,26,true,[11]),(0x9c,20,21,true,[12])]
    (by decide +kernel) ⟨d1417 lb,trivial⟩

private theorem d1136 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc4a3949693868785614132301 :=
  node lb full 0xacbc4a3949693868785614132301 0 [(0x3c,0,0x3cacbc4a3949693868785614132301)] [] [(0x3a,11,12,false,[3,11])]
    (by decide +kernel) ⟨d1416 lb,trivial⟩

private theorem d1135 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cbc4a3949693868785614132301 :=
  node lb full 0x3cbc4a3949693868785614132301 0 [(0xac,0,0xac3cbc4a3949693868785614132301)] [] [(0x3a,11,12,false,[3,11])]
    (by decide +kernel) ⟨d1415 lb,trivial⟩

private theorem d1134 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a4a3949693868785614132301 :=
  node lb full 0xbc3a4a3949693868785614132301 0 [(0x3c,0,0xbc3b3a4a3949693868785614132301),(0xac,0,0xacbc3a4a3949693868785614132301)] [] []
    (by decide +kernel) ⟨d1413 lb,d1414 lb,trivial⟩

private theorem d1133 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b3a4a3949693868785614132301 :=
  node lb full 0x3b3a4a3949693868785614132301 0 [(0xbc,0,0xbc3b3a4a3949693868785614132301)] [] []
    (by decide +kernel) ⟨d1413 lb,trivial⟩

private theorem d1132 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3a3949693868785614132301 :=
  node lb full 0xacbc3a3949693868785614132301 0 [] [] [(0x4a,11,12,false,[4,11]),(0x4c,4,4,false,[1])]
    (by decide +kernel) trivial

private theorem d1131 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4b3a3949693868785614132301 :=
  node lb full 0xbc4b3a3949693868785614132301 0 [(0xac,0,0xacbc4b3a3949693868785614132301)] [] []
    (by decide +kernel) ⟨d1412 lb,trivial⟩

private theorem d1130 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac4b3a3949693868785614132301 :=
  node lb full 0xac4b3a3949693868785614132301 0 [(0xbc,0x9a,0xbc9c9a4b4a6a393868785614132301)] [] []
    (by decide +kernel) ⟨d1408 lb,trivial⟩

private theorem d1129 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab4b3a3949693868785614132301 :=
  node lb full 0xab4b3a3949693868785614132301 0 [(0xac,0,0xacab4b3a3949693868785614132301)] [] [(0xbc,0,18,false,[0])]
    (by decide +kernel) ⟨d1411 lb,trivial⟩

private theorem d1128 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3aacbc9a463868785614132301 :=
  node lb full 0x6c3aacbc9a463868785614132301 0 [(0x6a,0,0x6cbc6a3b3a9a463868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x46,25,25,false,[]),(0x4a,16,16,false,[])]
    (by decide +kernel) ⟨d1409 lb,trivial⟩

private theorem d1127 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a3aacbc9a463868785614132301 :=
  node lb full 0x6a3aacbc9a463868785614132301 0 [(0x6c,0,0x6cbc6a3b3a9a463868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1409 lb,trivial⟩

private theorem d1126 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3b3a9a463868785614132301 :=
  node lb full 0xacbc3b3a9a463868785614132301 0 [(0x6a,0,0x6cbc6a3b3a9a463868785614132301)] [] [(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1409 lb,trivial⟩

private theorem d1125 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc3b3a9a463868785614132301 :=
  node lb full 0x6cbc3b3a9a463868785614132301 0 [(0x6a,0,0x6cbc6a3b3a9a463868785614132301)] [] [(0x46,27,27,false,[])]
    (by decide +kernel) ⟨d1409 lb,trivial⟩

private theorem d1124 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b3b3a9a463868785614132301 :=
  node lb full 0x6c6b3b3a9a463868785614132301 0 [(0xac,0,0xac6c6b3b3a9a463868785614132301)] [] [(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1410 lb,trivial⟩

private theorem d1123 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a3b3a9a463868785614132301 :=
  node lb full 0xbc6a3b3a9a463868785614132301 0 [(0x6c,0,0x6cbc6a3b3a9a463868785614132301)] [] [(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1409 lb,trivial⟩

private theorem d1122 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6a3b3a9a463868785614132301 :=
  node lb full 0x6c6a3b3a9a463868785614132301 0 [] [] [(0x4b,5,6,false,[4,5]),(0x4c,16,16,false,[]),(0xbc,20,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1121 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc4b4a6a393868785614132301 :=
  node lb full 0x9cbc4b4a6a393868785614132301 0 [(0x9a,0xab9a8a796857,0x6c4c8c6b3b3a8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d1379 lb,trivial⟩

private theorem d1120 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a4b4a6a393868785614132301 :=
  node lb full 0xbc9a4b4a6a393868785614132301 0 [(0x9c,0xab9a8a796857,0x6c4c8c6b3b3a8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d1379 lb,trivial⟩

private theorem d1119 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9a4b4a6a393868785614132301 :=
  node lb full 0x9c9a4b4a6a393868785614132301 0 [(0xbc,0,0xbc9c9a4b4a6a393868785614132301)] [] []
    (by decide +kernel) ⟨d1408 lb,trivial⟩

private theorem d1118 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9b9a4b4a6a393868785614132301 :=
  node lb full 0x9b9a4b4a6a393868785614132301 0 [(0x9c,0,0x9c9b9a4b4a6a393868785614132301)] [] [(0xbc,0,20,false,[0])]
    (by decide +kernel) ⟨d1407 lb,trivial⟩

private theorem d1117 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6bab6946393868785614132301 :=
  node lb full 0xbc6bab6946393868785614132301 0 [] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1116 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6bab6946393868785614132301 :=
  node lb full 0x6c6bab6946393868785614132301 0 [] [] [(0x4c,5,6,false,[4,5]),(0xbc,12,12,false,[6])]
    (by decide +kernel) trivial

private theorem d1115 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc6a6946393868785614132301 :=
  node lb full 0xacbc6a6946393868785614132301 0 [] [] [(0x4a,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1114 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac4c6c6b8b8a9a78465614132301 :=
  node lb full 0xac4c6c6b8b8a9a78465614132301 0 [(0x3a,0,0x3c4c6c6b8b3a8a9a78465614132301)] [] [(0x4a,23,23,false,[])]
    (by decide +kernel) ⟨d1387 lb,trivial⟩

private theorem d1113 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c4c6c6b8b8a9a78465614132301 :=
  node lb full 0x3c4c6c6b8b8a9a78465614132301 0 [(0x3a,0,0x3c4c6c6b8b3a8a9a78465614132301)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d1387 lb,trivial⟩

private theorem d1112 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343c6c6b8b8a9a78465614132301 :=
  node lb full 0x343c6c6b8b8a9a78465614132301 0 [(0x4a,0,0x4a343c6c6b8b8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d1406 lb,trivial⟩

private theorem d1111 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c6c6b4b8b8a9a78465614132301 :=
  node lb full 0x3c6c6b4b8b8a9a78465614132301 0 [(0x3a,0,0x3c6c6b4b8b3a8a9a78465614132301)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d1386 lb,trivial⟩

private theorem d1110 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac3c3b4b8b8a9a78465614132301 :=
  node lb full 0xac3c3b4b8b8a9a78465614132301 0 [(0x6a,0,0x6c3c3b4b8b6a8a9a78465614132301)] [] [(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1402 lb,trivial⟩

private theorem d1109 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c3b4b8b8a9a78465614132301 :=
  node lb full 0x6c3c3b4b8b8a9a78465614132301 0 [(0x6a,0,0x6c3c3b4b8b6a8a9a78465614132301)] [] [(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1402 lb,trivial⟩

private theorem d1108 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x48686cbc6a8a9a78465614132301 :=
  node lb full 0x48686cbc6a8a9a78465614132301 0 [(0x38,0,0x3848686cbc6a8a9a78465614132301)] [] [(0x3c,7,25,false,[7]),(0x46,5,6,false,[4,5]),(0x8c,7,25,false,[7])]
    (by decide +kernel) ⟨d1405 lb,trivial⟩

private theorem d1107 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x38686cbc6a8a9a78465614132301 :=
  node lb full 0x38686cbc6a8a9a78465614132301 0 [(0x34,0,0x3438686cbc6a8a9a78465614132301)] [] [(0x36,16,16,false,[]),(0x46,7,8,false,[4,7])]
    (by decide +kernel) ⟨d1404 lb,trivial⟩

private theorem d1106 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x68466cbc6a8a9a78465614132301 :=
  node lb full 0x68466cbc6a8a9a78465614132301 0 [(0x38,0,0x3868466cbc6a8a9a78465614132301)] [] [(0x3c,7,25,false,[7]),(0x46,5,6,false,[4,5]),(0x8c,7,25,false,[7])]
    (by decide +kernel) ⟨d1403 lb,trivial⟩

private theorem d1105 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b4b8b6a8a9a78465614132301 :=
  node lb full 0x3c3b4b8b6a8a9a78465614132301 0 [(0x6c,0,0x6c3c3b4b8b6a8a9a78465614132301)] [] [(0x46,23,23,false,[]),(0x4c,16,16,false,[])]
    (by decide +kernel) ⟨d1402 lb,trivial⟩

private theorem d1104 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4c8c6b6a8a9a78465614132301 :=
  node lb full 0xbc4c8c6b6a8a9a78465614132301 0 [(0x3b,0,0x3c4c8c3b6b6a8a9a78465614132301)] [] [(0x4b,23,23,false,[])]
    (by decide +kernel) ⟨d1401 lb,trivial⟩

private theorem d1103 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c4c8c6b6a8a9a78465614132301 :=
  node lb full 0x3c4c8c6b6a8a9a78465614132301 0 [(0x3b,0,0x3c4c8c3b6b6a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x4b,23,23,false,[])]
    (by decide +kernel) ⟨d1401 lb,trivial⟩

private theorem d1102 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c8c3b6b6a8a9a78465614132301 :=
  node lb full 0x4c8c3b6b6a8a9a78465614132301 0 [(0x3c,0,0x3c4c8c3b6b6a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1401 lb,trivial⟩

private theorem d1101 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c8c3b6b6a8a9a78465614132301 :=
  node lb full 0x3c8c3b6b6a8a9a78465614132301 0 [(0x34,0,0x343c8c3b6b6a8a9a78465614132301)] [] [(0x4c,4,23,false,[1])]
    (by decide +kernel) ⟨d1400 lb,trivial⟩

private theorem d1100 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac3c3b8b488a9a78465614132301 :=
  node lb full 0xac3c3b8b488a9a78465614132301 0 [(0x6a,0,0x6c3c3b8b6a488a9a78465614132301)] [] [(0x4a,16,16,false,[])]
    (by decide +kernel) ⟨d1395 lb,trivial⟩

private theorem d1099 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c3b8b488a9a78465614132301 :=
  node lb full 0x6c3c3b8b488a9a78465614132301 0 [(0x6a,0,0x6c3c3b8b6a488a9a78465614132301)] [] [(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1395 lb,trivial⟩

private theorem d1098 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c8cbc6a488a9a78465614132301 :=
  node lb full 0x6c8cbc6a488a9a78465614132301 0 [(0x68,0,0x8c688cbc6a488a9a78465614132301)] [] [(0x48,27,27,false,[])]
    (by decide +kernel) ⟨d1399 lb,trivial⟩

private theorem d1097 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x688cbc6a488a9a78465614132301 :=
  node lb full 0x688cbc6a488a9a78465614132301 0 [(0x38,0,0x38688cbc6a488a9a78465614132301),(0x3c,0,0x683c8cbc6a488a9a78465614132301),(0x8c,0,0x8c688cbc6a488a9a78465614132301)] [] [(0x46,27,27,true,[12])]
    (by decide +kernel) ⟨d1398 lb,d1397 lb,d1399 lb,trivial⟩

private theorem d1096 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c8cbc6a488a9a78465614132301 :=
  node lb full 0x3c8cbc6a488a9a78465614132301 0 [(0x68,0,0x683c8cbc6a488a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,true,[6]),(0x38,16,16,false,[]),(0x48,27,27,false,[])]
    (by decide +kernel) ⟨d1397 lb,trivial⟩

private theorem d1095 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x686cbc6a488a9a78465614132301 :=
  node lb full 0x686cbc6a488a9a78465614132301 0 [(0x38,0,0x38686cbc6a488a9a78465614132301)] [] [(0x3c,7,25,false,[7]),(0x46,27,27,true,[12]),(0x8c,7,25,false,[7])]
    (by decide +kernel) ⟨d1396 lb,trivial⟩

private theorem d1094 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b8b6a488a9a78465614132301 :=
  node lb full 0x3c3b8b6a488a9a78465614132301 0 [(0x6c,0,0x6c3c3b8b6a488a9a78465614132301)] [] [(0x4c,16,16,false,[])]
    (by decide +kernel) ⟨d1395 lb,trivial⟩

private theorem d1093 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8c6b6a488a9a78465614132301 :=
  node lb full 0xbc8c6b6a488a9a78465614132301 0 [(0x3b,0,0x3c8c3b6b6a488a9a78465614132301)] [] []
    (by decide +kernel) ⟨d1394 lb,trivial⟩

private theorem d1092 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c8c6b6a488a9a78465614132301 :=
  node lb full 0x3c8c6b6a488a9a78465614132301 0 [(0x3b,0,0x3c8c3b6b6a488a9a78465614132301)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d1394 lb,trivial⟩

private theorem d1091 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c3b6b6a488a9a78465614132301 :=
  node lb full 0x8c3b6b6a488a9a78465614132301 0 [(0x3c,0,0x3c8c3b6b6a488a9a78465614132301)] [] [(0x34,16,16,false,[])]
    (by decide +kernel) ⟨d1394 lb,trivial⟩

private theorem d1090 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b6b6a488a9a78465614132301 :=
  node lb full 0x3c3b6b6a488a9a78465614132301 0 [(0x8c,0,0x8c3c3b6b6a488a9a78465614132301)] [] [(0x4c,16,16,false,[])]
    (by decide +kernel) ⟨d1393 lb,trivial⟩

private theorem d1089 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc686a488a9a78465614132301 :=
  node lb full 0x6cbc686a488a9a78465614132301 0 [(0x3c,0,0x3c6cbc686a488a9a78465614132301)] [] [(0x38,21,11,false,[11]),(0x46,27,27,true,[12]),(0x8c,21,11,false,[11])]
    (by decide +kernel) ⟨d1392 lb,trivial⟩

private theorem d1088 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6b686a488a9a78465614132301 :=
  node lb full 0xbc6b686a488a9a78465614132301 0 [(0x3c,0,0x3cbc6b686a488a9a78465614132301)] [] [(0x38,21,11,false,[6]),(0x8c,21,11,false,[6])]
    (by decide +kernel) ⟨d1391 lb,trivial⟩

private theorem d1087 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b6b686a488a9a78465614132301 :=
  node lb full 0x3b6b686a488a9a78465614132301 0 [(0x3c,0,0x3c3b6b686a488a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x38,21,21,true,[8]),(0x4c,5,6,false,[4,5]),(0x8c,21,21,true,[12])]
    (by decide +kernel) ⟨d1390 lb,trivial⟩

private theorem d1086 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x366c8cbc3a8a9a78465614132301 :=
  node lb full 0x366c8cbc3a8a9a78465614132301 0 [(0x34,0,0x34366c8cbc3a8a9a78465614132301)] [] [(0x38,16,18,false,[]),(0x46,16,16,true,[6]),(0x48,7,8,false,[4,7]),(0x68,16,16,false,[])]
    (by decide +kernel) ⟨d1389 lb,trivial⟩

private theorem d1085 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c383cbc3a8a9a78465614132301 :=
  node lb full 0x6c383cbc3a8a9a78465614132301 0 [] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x46,20,20,true,[6]),(0x48,5,6,false,[4,5]),(0x68,23,23,true,[8])]
    (by decide +kernel) trivial

private theorem d1084 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x68383cbc3a8a9a78465614132301 :=
  node lb full 0x68383cbc3a8a9a78465614132301 0 [(0x46,0,0x68383cbc483a8a9a78465614132301)] [] [(0x34,7,8,false,[3,7]),(0x36,20,20,false,[])]
    (by decide +kernel) ⟨d1382 lb,trivial⟩

private theorem d1083 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x48343cbc3a8a9a78465614132301 :=
  node lb full 0x48343cbc3a8a9a78465614132301 0 [(0x68,0,0x6848343cbc3a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5]),(0x6c,5,6,false,[3,5]),(0x8c,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1388 lb,trivial⟩

private theorem d1082 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c6c6b8b3a8a9a78465614132301 :=
  node lb full 0x4c6c6b8b3a8a9a78465614132301 0 [(0x3c,0,0x3c4c6c6b8b3a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1387 lb,trivial⟩

private theorem d1081 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b4b8b3a8a9a78465614132301 :=
  node lb full 0x6c6b4b8b3a8a9a78465614132301 0 [(0x3c,0,0x3c6c6b4b8b3a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1386 lb,trivial⟩

private theorem d1080 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c8cbc483a8a9a78465614132301 :=
  node lb full 0x6c8cbc483a8a9a78465614132301 0 [(0x38,0,0x6c388cbc483a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,true,[6]),(0x48,27,27,false,[]),(0x68,20,20,false,[])]
    (by decide +kernel) ⟨d1384 lb,trivial⟩

private theorem d1079 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c8cbc483a8a9a78465614132301 :=
  node lb full 0x3c8cbc483a8a9a78465614132301 0 [(0x38,0,0x8c388cbc483a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x48,27,27,false,[])]
    (by decide +kernel) ⟨d1385 lb,trivial⟩

private theorem d1078 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x388cbc483a8a9a78465614132301 :=
  node lb full 0x388cbc483a8a9a78465614132301 0 [(0x68,0,0x68388cbc483a8a9a78465614132301),(0x6c,0,0x6c388cbc483a8a9a78465614132301),(0x8c,0,0x8c388cbc483a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5]),(0x48,16,16,false,[])]
    (by decide +kernel) ⟨d1383 lb,d1384 lb,d1385 lb,trivial⟩

private theorem d1077 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x383cbc483a8a9a78465614132301 :=
  node lb full 0x383cbc483a8a9a78465614132301 0 [(0x68,0,0x68383cbc483a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5]),(0x6c,5,6,false,[4,5]),(0x8c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1382 lb,trivial⟩

private theorem d1076 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3b38483a8a9a78465614132301 :=
  node lb full 0xbc3b38483a8a9a78465614132301 0 [(0x6c,0,0x6cbc3b38483a8a9a78465614132301)] [] [(0x68,5,23,false,[5]),(0x8c,5,23,false,[5])]
    (by decide +kernel) ⟨d1381 lb,trivial⟩

private theorem d1075 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b3b38483a8a9a78465614132301 :=
  node lb full 0x6b3b38483a8a9a78465614132301 0 [(0x6c,0,0x6c6b3b38483a8a9a78465614132301)] [] [(0x46,16,16,false,[]),(0x4c,5,6,false,[4,5]),(0x68,21,21,true,[8]),(0x8c,21,21,true,[12])]
    (by decide +kernel) ⟨d1380 lb,trivial⟩

private theorem d1074 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4c8c3b3a8a9a78465614132301 :=
  node lb full 0xbc4c8c3b3a8a9a78465614132301 0 [(0x6b,0,0x6c4c8c6b3b3a8a9a78465614132301)] [] [(0x4b,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1379 lb,trivial⟩

private theorem d1073 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c4c8c3b3a8a9a78465614132301 :=
  node lb full 0x6c4c8c3b3a8a9a78465614132301 0 [(0x6b,0,0x6c4c8c6b3b3a8a9a78465614132301)] [] [(0x4b,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1379 lb,trivial⟩

private theorem d1072 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c8c6b3b3a8a9a78465614132301 :=
  node lb full 0x4c8c6b3b3a8a9a78465614132301 0 [(0x6c,0,0x6c4c8c6b3b3a8a9a78465614132301)] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1379 lb,trivial⟩

private theorem d1071 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8c483b3a8a9a78465614132301 :=
  node lb full 0xbc8c483b3a8a9a78465614132301 0 [(0x6b,0,0x6c8c6b483b3a8a9a78465614132301)] [] [(0x4b,16,16,false,[])]
    (by decide +kernel) ⟨d1378 lb,trivial⟩

private theorem d1070 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c8c483b3a8a9a78465614132301 :=
  node lb full 0x6c8c483b3a8a9a78465614132301 0 [(0x6b,0,0x6c8c6b483b3a8a9a78465614132301)] [] [(0x4b,16,16,false,[])]
    (by decide +kernel) ⟨d1378 lb,trivial⟩

private theorem d1069 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c6b483b3a8a9a78465614132301 :=
  node lb full 0x8c6b483b3a8a9a78465614132301 0 [(0x6c,0,0x6c8c6b483b3a8a9a78465614132301)] [] [(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1378 lb,trivial⟩

private theorem d1068 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b483b3a8a9a78465614132301 :=
  node lb full 0x6c6b483b3a8a9a78465614132301 0 [(0x8c,0,0x8c6c6b483b3a8a9a78465614132301)] [] [(0x4c,16,16,false,[])]
    (by decide +kernel) ⟨d1377 lb,trivial⟩

private theorem d1067 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7b676c9c9bab8947465614132301 :=
  node lb full 0x7b676c9c9bab8947465614132301 0 [(0x37,0,0x37676c9c3b9bab8947465614132301)] [] [(0x67,24,24,false,[])]
    (by decide +kernel) ⟨d1374 lb,trivial⟩

private theorem d1066 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x37676c9c9bab8947465614132301 :=
  node lb full 0x37676c9c9bab8947465614132301 0 [(0x3b,0,0x37676c9c3b9bab8947465614132301)] [] [(0x36,16,16,false,[])]
    (by decide +kernel) ⟨d1374 lb,trivial⟩

private theorem d1065 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3c39799bab8947465614132301 :=
  node lb full 0xbc3c39799bab8947465614132301 0 [(0x6b,0,0x6c3c39796b9bab8947465614132301)] [] [(0x7b,16,16,false,[])]
    (by decide +kernel) ⟨d1376 lb,trivial⟩

private theorem d1064 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c39799bab8947465614132301 :=
  node lb full 0x6c3c39799bab8947465614132301 0 [(0x6b,0,0x6c3c39796b9bab8947465614132301)] [] [(0x67,16,18,false,[])]
    (by decide +kernel) ⟨d1376 lb,trivial⟩

private theorem d1063 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c7c9c6b9bab8947465614132301 :=
  node lb full 0x6c7c9c6b9bab8947465614132301 0 [] [] [(0x67,7,24,false,[4])]
    (by decide +kernel) trivial

private theorem d1062 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c7c9c6b9bab8947465614132301 :=
  node lb full 0x3c7c9c6b9bab8947465614132301 0 [] [] [(0x36,16,16,true,[6]),(0x37,16,16,false,[]),(0x67,7,24,false,[4])]
    (by decide +kernel) trivial

private theorem d1061 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c39796b9bab8947465614132301 :=
  node lb full 0x3c39796b9bab8947465614132301 0 [(0x6c,0,0x6c3c39796b9bab8947465614132301)] [] [(0x67,20,20,false,[]),(0x7c,16,16,false,[])]
    (by decide +kernel) ⟨d1376 lb,trivial⟩

private theorem d1060 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c796c6b9bab8947465614132301 :=
  node lb full 0x9c796c6b9bab8947465614132301 0 [(0x39,0,0x39793c6c6b9bab8947465614132301)] [] [(0x79,20,20,false,[])]
    (by decide +kernel) ⟨d1375 lb,trivial⟩

private theorem d1059 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39796c6b9bab8947465614132301 :=
  node lb full 0x39796c6b9bab8947465614132301 0 [(0x3c,0,0x39793c6c6b9bab8947465614132301)] [] [(0x37,16,16,false,[]),(0x7c,20,20,false,[])]
    (by decide +kernel) ⟨d1375 lb,trivial⟩

private theorem d1058 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x793c6c6b9bab8947465614132301 :=
  node lb full 0x793c6c6b9bab8947465614132301 0 [(0x39,0,0x39793c6c6b9bab8947465614132301)] [] [(0x37,16,18,false,[])]
    (by decide +kernel) ⟨d1375 lb,trivial⟩

private theorem d1057 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c7c9c3b9bab8947465614132301 :=
  node lb full 0x6c7c9c3b9bab8947465614132301 0 [] [] [(0x36,16,16,true,[6]),(0x37,16,12,false,[9]),(0x67,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1056 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c7c9c3b9bab8947465614132301 :=
  node lb full 0x3c7c9c3b9bab8947465614132301 0 [] [] [(0x37,16,12,false,[9])]
    (by decide +kernel) trivial

private theorem d1055 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x676c9c3b9bab8947465614132301 :=
  node lb full 0x676c9c3b9bab8947465614132301 0 [(0x37,0,0x37676c9c3b9bab8947465614132301)] [] [(0x36,16,12,false,[9])]
    (by decide +kernel) ⟨d1374 lb,trivial⟩

private theorem d1054 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c793c3b9bab8947465614132301 :=
  node lb full 0x9c793c3b9bab8947465614132301 0 [(0x69,0,0x69796c3c3b9bab8947465614132301)] [] [(0x79,16,16,false,[])]
    (by decide +kernel) ⟨d1373 lb,trivial⟩

private theorem d1053 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x69793c3b9bab8947465614132301 :=
  node lb full 0x69793c3b9bab8947465614132301 0 [(0x6c,0,0x69796c3c3b9bab8947465614132301)] [] [(0x67,20,20,false,[]),(0x7c,16,16,false,[])]
    (by decide +kernel) ⟨d1373 lb,trivial⟩

private theorem d1052 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x796c3c3b9bab8947465614132301 :=
  node lb full 0x796c3c3b9bab8947465614132301 0 [(0x69,0,0x69796c3c3b9bab8947465614132301)] [] [(0x67,16,18,false,[])]
    (by decide +kernel) ⟨d1373 lb,trivial⟩

private theorem d1051 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c9c373b9bab8947465614132301 :=
  node lb full 0x6c9c373b9bab8947465614132301 0 [(0x36,0,0x366c9c373b9bab8947465614132301)] [] [(0x67,0,18,false,[0])]
    (by decide +kernel) ⟨d1372 lb,trivial⟩

private theorem d1050 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c3c373b9bab8947465614132301 :=
  node lb full 0x9c3c373b9bab8947465614132301 0 [(0x6c,0,0x6c9c3c373b9bab8947465614132301)] [] [(0x67,0,18,false,[0]),(0x7c,0,18,false,[0])]
    (by decide +kernel) ⟨d1371 lb,trivial⟩

private theorem d1049 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c39373b9bab8947465614132301 :=
  node lb full 0x9c39373b9bab8947465614132301 0 [(0x6c,0,0x6c9c39373b9bab8947465614132301)] [] [(0x67,0,18,false,[0]),(0x7c,0,18,false,[0])]
    (by decide +kernel) ⟨d1370 lb,trivial⟩

private theorem d1048 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6939373b9bab8947465614132301 :=
  node lb full 0x6939373b9bab8947465614132301 0 [(0x6c,0,0x6c6939373b9bab8947465614132301)] [] [(0x36,20,20,false,[]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1369 lb,trivial⟩

private theorem d1047 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c6c6b7bab798947465614132301 :=
  node lb full 0x9c6c6b7bab798947465614132301 0 [(0x39,0,0x3c6c6b7bab39798947465614132301)] [] [(0x79,20,20,false,[])]
    (by decide +kernel) ⟨d1366 lb,trivial⟩

private theorem d1046 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c6c6b7bab798947465614132301 :=
  node lb full 0x3c6c6b7bab798947465614132301 0 [(0x39,0,0x3c6c6b7bab39798947465614132301)] [] [(0x37,16,18,false,[])]
    (by decide +kernel) ⟨d1366 lb,trivial⟩

private theorem d1045 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c3c3b7bab798947465614132301 :=
  node lb full 0x9c3c3b7bab798947465614132301 0 [(0x69,0,0x6c3c3b7bab69798947465614132301)] [] [(0x79,16,16,false,[])]
    (by decide +kernel) ⟨d1368 lb,trivial⟩

private theorem d1044 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c3b7bab798947465614132301 :=
  node lb full 0x6c3c3b7bab798947465614132301 0 [(0x69,0,0x6c3c3b7bab69798947465614132301)] [] [(0x67,16,18,false,[])]
    (by decide +kernel) ⟨d1368 lb,trivial⟩

private theorem d1043 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c6c6bab7a798947465614132301 :=
  node lb full 0x9c6c6bab7a798947465614132301 0 [(0x39,0,0x3c6c6bab7a39798947465614132301)] [] []
    (by decide +kernel) ⟨d1362 lb,trivial⟩

private theorem d1042 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c6c6bab7a798947465614132301 :=
  node lb full 0x3c6c6bab7a798947465614132301 0 [(0x39,0,0x3c6c6bab7a39798947465614132301)] [] []
    (by decide +kernel) ⟨d1362 lb,trivial⟩

private theorem d1041 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c3c3bab7a798947465614132301 :=
  node lb full 0x9c3c3bab7a798947465614132301 0 [(0x69,0,0x6c3c3bab7a69798947465614132301)] [] []
    (by decide +kernel) ⟨d1367 lb,trivial⟩

private theorem d1040 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c3bab7a798947465614132301 :=
  node lb full 0x6c3c3bab7a798947465614132301 0 [(0x69,0,0x6c3c3bab7a69798947465614132301)] [] []
    (by decide +kernel) ⟨d1367 lb,trivial⟩

private theorem d1039 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b7bab69798947465614132301 :=
  node lb full 0x3c3b7bab69798947465614132301 0 [(0x6c,0,0x6c3c3b7bab69798947465614132301)] [] [(0x67,20,20,false,[]),(0x7c,16,16,false,[])]
    (by decide +kernel) ⟨d1368 lb,trivial⟩

private theorem d1038 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc7a69798947465614132301 :=
  node lb full 0x6cacbc7a69798947465614132301 0 [] [] [(0x6a,20,21,false,[])]
    (by decide +kernel) trivial

private theorem d1037 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc7a69798947465614132301 :=
  node lb full 0x3cacbc7a69798947465614132301 0 [] [] [(0x36,16,16,true,[6]),(0x3a,16,16,false,[]),(0x6a,20,21,true,[10])]
    (by decide +kernel) trivial

private theorem d1036 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab7a69798947465614132301 :=
  node lb full 0x3c3bab7a69798947465614132301 0 [(0x6c,0,0x6c3c3bab7a69798947465614132301)] [] []
    (by decide +kernel) ⟨d1367 lb,trivial⟩

private theorem d1035 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b7bab39798947465614132301 :=
  node lb full 0x6c6b7bab39798947465614132301 0 [(0x3c,0,0x3c6c6b7bab39798947465614132301)] [] [(0x37,16,16,false,[]),(0x7c,20,20,false,[])]
    (by decide +kernel) ⟨d1366 lb,trivial⟩

private theorem d1034 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c3bab39798947465614132301 :=
  node lb full 0x6c3c3bab39798947465614132301 0 [(0x67,0x9c7c,0x6c67373bab39798947465614132301)] [] []
    (by decide +kernel) ⟨d1364 lb,trivial⟩

private theorem d1033 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c373bab39798947465614132301 :=
  node lb full 0x7c373bab39798947465614132301 0 [(0x6c,0,0x6c7c373bab39798947465614132301)] [] [(0x6b,0,18,false,[0]),(0xbc,0,18,false,[0])]
    (by decide +kernel) ⟨d1365 lb,trivial⟩

private theorem d1032 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x67373bab39798947465614132301 :=
  node lb full 0x67373bab39798947465614132301 0 [(0x6c,0,0x6c67373bab39798947465614132301)] [] [(0x36,20,20,false,[]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1364 lb,trivial⟩

private theorem d1031 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc7a39798947465614132301 :=
  node lb full 0x6cacbc7a39798947465614132301 0 [] [] [(0x36,16,16,true,[6]),(0x3a,16,10,false,[7]),(0x6a,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1030 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc7a39798947465614132301 :=
  node lb full 0x3cacbc7a39798947465614132301 0 [] [] [(0x3a,16,10,false,[7])]
    (by decide +kernel) trivial

private theorem d1029 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a3cbc7a39798947465614132301 :=
  node lb full 0x3a3cbc7a39798947465614132301 0 [(0x6a,0,0x6a3a3cbc7a39798947465614132301)] [] [(0x6c,0,18,false,[0]),(0xac,0,18,false,[0])]
    (by decide +kernel) ⟨d1363 lb,trivial⟩

private theorem d1028 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6bab7a39798947465614132301 :=
  node lb full 0x6c6bab7a39798947465614132301 0 [(0x3c,0,0x3c6c6bab7a39798947465614132301)] [] []
    (by decide +kernel) ⟨d1362 lb,trivial⟩

private theorem d1027 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac7cbc3a39798947465614132301 :=
  node lb full 0xac7cbc3a39798947465614132301 0 [(0x6a,0,0x6c7cbc6a3a39798947465614132301)] [] [(0x7a,16,16,false,[])]
    (by decide +kernel) ⟨d1361 lb,trivial⟩

private theorem d1026 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c7cbc3a39798947465614132301 :=
  node lb full 0x6c7cbc3a39798947465614132301 0 [(0x6a,0,0x6c7cbc6a3a39798947465614132301)] [] [(0x67,20,20,false,[]),(0x7a,16,16,false,[])]
    (by decide +kernel) ⟨d1361 lb,trivial⟩

private theorem d1025 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7b3a39798947465614132301 :=
  node lb full 0xacbc7b3a39798947465614132301 0 [(0x6a,0,0x6cbc7b6a3a39798947465614132301)] [] []
    (by decide +kernel) ⟨d1360 lb,trivial⟩

private theorem d1024 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc7b3a39798947465614132301 :=
  node lb full 0x6cbc7b3a39798947465614132301 0 [(0x6a,0,0x6cbc7b6a3a39798947465614132301)] [] []
    (by decide +kernel) ⟨d1360 lb,trivial⟩

private theorem d1023 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7cbc6a3a39798947465614132301 :=
  node lb full 0x7cbc6a3a39798947465614132301 0 [(0x6c,0,0x6c7cbc6a3a39798947465614132301)] [] [(0x67,16,18,false,[])]
    (by decide +kernel) ⟨d1361 lb,trivial⟩

private theorem d1022 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7b6a3a39798947465614132301 :=
  node lb full 0xbc7b6a3a39798947465614132301 0 [(0x6c,0,0x6cbc7b6a3a39798947465614132301)] [] []
    (by decide +kernel) ⟨d1360 lb,trivial⟩

private theorem d1021 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c6b6a3a39798947465614132301 :=
  node lb full 0x7c6b6a3a39798947465614132301 0 [(0xbc,0,0xbc7c6b6a3a39798947465614132301)] [] []
    (by decide +kernel) ⟨d1359 lb,trivial⟩

private theorem d1020 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c7c5c5bab597989674514132301 :=
  node lb full 0x3c7c5c5bab597989674514132301 0 [] [] [(0x37,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1019 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c7c575bab597989674514132301 :=
  node lb full 0x3c7c575bab597989674514132301 0 [] [] [(0x35,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1018 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c37575bab597989674514132301 :=
  node lb full 0x3c37575bab597989674514132301 0 [] [] [(0x5c,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1017 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c5c3b5bab597989674514132301 :=
  node lb full 0x7c5c3b5bab597989674514132301 0 [] [] [(0x37,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d1016 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c573b5bab597989674514132301 :=
  node lb full 0x7c573b5bab597989674514132301 0 [] [] [(0x35,16,16,false,[]),(0x3c,22,22,true,[12])]
    (by decide +kernel) trivial

private theorem d1015 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x573c3b5bab597989674514132301 :=
  node lb full 0x573c3b5bab597989674514132301 0 [] [] [(0x5c,16,16,false,[]),(0x7c,22,22,true,[12])]
    (by decide +kernel) trivial

private theorem d1014 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a5a5cbc7a597989674514132301 :=
  node lb full 0x3a5a5cbc7a597989674514132301 0 [] [] [(0x35,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1013 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a3c5cbc7a597989674514132301 :=
  node lb full 0x5a3c5cbc7a597989674514132301 0 [] [] [(0x35,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1012 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a3c5cbc7a597989674514132301 :=
  node lb full 0x3a3c5cbc7a597989674514132301 0 [(0x35,0,0x353a3c5cbc7a597989674514132301)] [] []
    (by decide +kernel) ⟨d1358 lb,trivial⟩

private theorem d1011 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c355b7bab397989674514132301 :=
  node lb full 0x3c355b7bab397989674514132301 0 [] [] [(0x57,16,16,false,[]),(0x5c,12,12,false,[3]),(0x7c,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d1010 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c7c3c3bab397989674514132301 :=
  node lb full 0x5c7c3c3bab397989674514132301 0 [] [] [(0x57,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1009 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c5b3c3bab397989674514132301 :=
  node lb full 0x7c5b3c3bab397989674514132301 0 [] [] [(0x57,16,18,false,[])]
    (by decide +kernel) trivial

private theorem d1008 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c7c373bab397989674514132301 :=
  node lb full 0x5c7c373bab397989674514132301 0 [] [] [(0x35,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1007 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c5b373bab397989674514132301 :=
  node lb full 0x7c5b373bab397989674514132301 0 [] [] [(0x35,20,20,false,[]),(0x5c,22,22,true,[12])]
    (by decide +kernel) trivial

private theorem d1006 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b373bab397989674514132301 :=
  node lb full 0x5c5b373bab397989674514132301 0 [] [] [(0x3c,20,20,false,[]),(0x7c,22,22,true,[12])]
    (by decide +kernel) trivial

private theorem d1005 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c57373bab397989674514132301 :=
  node lb full 0x5c57373bab397989674514132301 0 [] [] [(0x3c,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1004 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x355cacbc7a397989674514132301 :=
  node lb full 0x355cacbc7a397989674514132301 0 [(0x3a,0,0x3a355cacbc7a397989674514132301)] [] [(0x5a,16,16,false,[])]
    (by decide +kernel) ⟨d1357 lb,trivial⟩

private theorem d1003 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a5c3cbc7a397989674514132301 :=
  node lb full 0x5a5c3cbc7a397989674514132301 0 [(0x35,0,0x355a5c3cbc7a397989674514132301)] [] []
    (by decide +kernel) ⟨d1356 lb,trivial⟩

private theorem d1002 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c3a3cbc7a397989674514132301 :=
  node lb full 0x5c3a3cbc7a397989674514132301 0 [] [] [(0x35,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1001 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a3a3cbc7a397989674514132301 :=
  node lb full 0x5a3a3cbc7a397989674514132301 0 [] [] [(0x35,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1000 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c355bab7a397989674514132301 :=
  node lb full 0x3c355bab7a397989674514132301 0 [] [] [(0x5c,12,12,false,[3])]
    (by decide +kernel) trivial

private theorem d999 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c68466cbc6a8a9a784656341201 :=
  node lb full 0x8c68466cbc6a8a9a784656341201 0 [] [] [(0x28,0,1,false,[0,1]),(0x46,3,4,false,[3,4])]
    (by decide +kernel) trivial

private theorem d998 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2868466cbc6a8a9a784656341201 :=
  node lb full 0x2868466cbc6a8a9a784656341201 0 [] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x2c,0,1,false,[0,1]),(0x46,3,4,false,[3,4])]
    (by decide +kernel) trivial

private theorem d997 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x68462c6cbc6a8a9a784656341201 :=
  node lb full 0x68462c6cbc6a8a9a784656341201 0 [] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x28,0,1,false,[0,1]),(0x46,3,4,false,[3,4])]
    (by decide +kernel) trivial

private theorem d996 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x26462c6cbc6a8a9a784656341201 :=
  node lb full 0x26462c6cbc6a8a9a784656341201 0 [(0x28,0,0x2826462c6cbc6a8a9a784656341201)] [] [(0x24,16,16,false,[]),(0x48,3,4,false,[3,4]),(0x68,19,7,false,[7])]
    (by decide +kernel) ⟨d1355 lb,trivial⟩

private theorem d995 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x68242c6cbc6a8a9a784656341201 :=
  node lb full 0x68242c6cbc6a8a9a784656341201 0 [(0x48,0,0x4868242c6cbc6a8a9a784656341201)] [] [(0x26,3,4,false,[2,3]),(0x28,3,4,false,[2,3]),(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d1354 lb,trivial⟩

private theorem d994 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c4c2c2b6b6a8a9a784656341201 :=
  node lb full 0x8c4c2c2b6b6a8a9a784656341201 0 [] [] [(0x48,3,4,false,[3,4])]
    (by decide +kernel) trivial

private theorem d993 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c4c242b6b6a8a9a784656341201 :=
  node lb full 0x8c4c242b6b6a8a9a784656341201 0 [] [] [(0x28,3,4,false,[2,3])]
    (by decide +kernel) trivial

private theorem d992 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c48242b6b6a8a9a784656341201 :=
  node lb full 0x8c48242b6b6a8a9a784656341201 0 [] [] [(0x24,3,4,false,[2,3])]
    (by decide +kernel) trivial

private theorem d991 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x28688cbc6a488a9a784656341201 :=
  node lb full 0x28688cbc6a488a9a784656341201 0 [] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x2c,0,1,false,[0,1]),(0x46,27,27,true,[12])]
    (by decide +kernel) trivial

private theorem d990 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x682c8cbc6a488a9a784656341201 :=
  node lb full 0x682c8cbc6a488a9a784656341201 0 [] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x28,0,1,false,[0,1]),(0x46,27,27,false,[])]
    (by decide +kernel) trivial

private theorem d989 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x28686cbc6a488a9a784656341201 :=
  node lb full 0x28686cbc6a488a9a784656341201 0 [] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x2c,0,1,false,[0,1]),(0x46,27,27,true,[12])]
    (by decide +kernel) trivial

private theorem d988 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x682c6cbc6a488a9a784656341201 :=
  node lb full 0x682c6cbc6a488a9a784656341201 0 [] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x28,0,1,false,[0,1]),(0x46,27,27,false,[])]
    (by decide +kernel) trivial

private theorem d987 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c2c2b8b6a488a9a784656341201 :=
  node lb full 0x6c2c2b8b6a488a9a784656341201 0 [] [] [(0x46,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d986 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c262b8b6a488a9a784656341201 :=
  node lb full 0x2c262b8b6a488a9a784656341201 0 [] [] [(0x4c,16,16,false,[]),(0x6c,12,12,false,[2])]
    (by decide +kernel) trivial

private theorem d985 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c8c2b6b6a488a9a784656341201 :=
  node lb full 0x2c8c2b6b6a488a9a784656341201 0 [] [] [(0x24,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d984 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c2c2b6b6a488a9a784656341201 :=
  node lb full 0x8c2c2b6b6a488a9a784656341201 0 [] [] [(0x48,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d983 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c282b6b6a488a9a784656341201 :=
  node lb full 0x8c282b6b6a488a9a784656341201 0 [] [] [(0x24,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d982 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c282b6b6a488a9a784656341201 :=
  node lb full 0x2c282b6b6a488a9a784656341201 0 [] [] [(0x4c,16,16,false,[]),(0x8c,12,12,false,[2])]
    (by decide +kernel) trivial

private theorem d981 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c6cbc686a488a9a784656341201 :=
  node lb full 0x8c6cbc686a488a9a784656341201 0 [] [] [(0x28,0,1,false,[0,1]),(0x46,27,27,false,[])]
    (by decide +kernel) trivial

private theorem d980 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c6cbc686a488a9a784656341201 :=
  node lb full 0x2c6cbc686a488a9a784656341201 0 [] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x28,0,1,false,[0,1]),(0x46,27,27,false,[])]
    (by decide +kernel) trivial

private theorem d979 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc6b686a488a9a784656341201 :=
  node lb full 0x8cbc6b686a488a9a784656341201 0 [] [] [(0x28,0,1,false,[0,1])]
    (by decide +kernel) trivial

private theorem d978 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2cbc6b686a488a9a784656341201 :=
  node lb full 0x2cbc6b686a488a9a784656341201 0 [] [] [(0x24,16,16,false,[]),(0x28,0,1,false,[0,1])]
    (by decide +kernel) trivial

private theorem d977 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c2b6b686a488a9a784656341201 :=
  node lb full 0x2c2b6b686a488a9a784656341201 0 [(0x8c,0,0x8c2c2b6b686a488a9a784656341201)] [] [(0x4c,16,16,false,[])]
    (by decide +kernel) ⟨d1353 lb,trivial⟩

private theorem d976 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc28686a488a9a784656341201 :=
  node lb full 0x6cbc28686a488a9a784656341201 0 [] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x2c,0,1,false,[0,1]),(0x46,27,27,true,[12])]
    (by decide +kernel) trivial

private theorem d975 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6b28686a488a9a784656341201 :=
  node lb full 0xbc6b28686a488a9a784656341201 0 [] [] [(0x24,16,16,false,[]),(0x2c,0,1,false,[0,1])]
    (by decide +kernel) trivial

private theorem d974 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c2b28686a488a9a784656341201 :=
  node lb full 0x6c2b28686a488a9a784656341201 0 [] [] [(0x4b,16,16,false,[]),(0xbc,16,12,false,[6])]
    (by decide +kernel) trivial

private theorem d973 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c2c29796b9bab89474656341201 :=
  node lb full 0x6c2c29796b9bab89474656341201 0 [] [] [(0x67,16,7,false,[4])]
    (by decide +kernel) trivial

private theorem d972 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c2629796b9bab89474656341201 :=
  node lb full 0x6c2629796b9bab89474656341201 0 [] [] [(0x27,16,7,false,[4])]
    (by decide +kernel) trivial

private theorem d971 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c2629796b9bab89474656341201 :=
  node lb full 0x2c2629796b9bab89474656341201 0 [] [] [(0x67,16,16,false,[]),(0x6c,12,12,false,[2]),(0x7c,16,7,false,[4])]
    (by decide +kernel) trivial

private theorem d970 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x29792c6c6b9bab89474656341201 :=
  node lb full 0x29792c6c6b9bab89474656341201 0 [] [] [(0x27,16,7,false,[4])]
    (by decide +kernel) trivial

private theorem d969 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x79292c6c6b9bab89474656341201 :=
  node lb full 0x79292c6c6b9bab89474656341201 0 [] [] [(0x27,8,9,false,[2,8])]
    (by decide +kernel) trivial

private theorem d968 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x79272c6c6b9bab89474656341201 :=
  node lb full 0x79272c6c6b9bab89474656341201 0 [] [] [(0x27,8,9,false,[2,8])]
    (by decide +kernel) trivial

private theorem d967 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x29272c6c6b9bab89474656341201 :=
  node lb full 0x29272c6c6b9bab89474656341201 0 [] [] [(0x79,8,9,false,[2,8])]
    (by decide +kernel) trivial

private theorem d966 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c7c272bab297989474656341201 :=
  node lb full 0x6c7c272bab297989474656341201 0 [] [] [(0x26,19,19,false,[]),(0x6b,16,12,false,[7])]
    (by decide +kernel) trivial

private theorem d965 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a2a2cbc7a297989474656341201 :=
  node lb full 0x6a2a2cbc7a297989474656341201 0 [] [] [(0x26,19,19,false,[]),(0x6c,16,10,false,[7])]
    (by decide +kernel) trivial

private theorem d964 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x676cbc6a2a297989474656341201 :=
  node lb full 0x676cbc6a2a297989474656341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d963 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b7b6a2a297989474656341201 :=
  node lb full 0x6c6b7b6a2a297989474656341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d962 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x1c3c3b9bab8937576745132301 :=
  node lb full 0x1c3c3b9bab8937576745132301 0 [(0x59,0x6a59482a1908,0x9c3c3b9bab893715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x19,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1317 lb,trivial⟩

private theorem d961 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x1c9c9bab398937576745132301 :=
  node lb full 0x1c9c9bab398937576745132301 0 [(0x35,0x35261504,0x5c9c9bab13398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1346 lb,trivial⟩

private theorem d960 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c199bab398937576745132301 :=
  node lb full 0x9c199bab398937576745132301 0 [(0x35,0x35261504,0x9c599bab13398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x3c,16,18,true,[12]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d1344 lb,trivial⟩

private theorem d959 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x59199bab398937576745132301 :=
  node lb full 0x59199bab398937576745132301 0 [(0x39,0,0x3959199bab398937576745132301),(0x3c,0xbcab,0x59199cbc3a398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4]),(0x5c,4,5,false,[4,5]),(0x9c,26,26,true,[12])]
    (by decide +kernel) ⟨d1352 lb,d1348 lb,trivial⟩

private theorem d958 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39199bab398937576745132301 :=
  node lb full 0x39199bab398937576745132301 0 [(0x59,0,0x5939199bab398937576745132301),(0x5c,0xbcab9a8978675645271605,0x3a6aacbc3a9a3868785614132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x9c,16,18,true,[12])]
    (by decide +kernel) ⟨d1351 lb,d1173 lb,trivial⟩

private theorem d957 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cacbc3a398937576745132301 :=
  node lb full 0x9cacbc3a398937576745132301 0 [(0x15,0,0x9cacbc3a39893715576745132301)] [] [(0x19,0,24,false,[0]),(0x1a,11,12,false,[1,11]),(0x59,4,24,false,[4]),(0x5a,11,12,false,[5,11]),(0x9a,24,24,false,[])]
    (by decide +kernel) ⟨d1286 lb,trivial⟩

private theorem d956 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x1aacbc3a398937576745132301 :=
  node lb full 0x1aacbc3a398937576745132301 0 [(0x5a,0,0x5a1aacbc3a398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x9c,11,12,false,[1,11])]
    (by decide +kernel) ⟨d1350 lb,trivial⟩

private theorem d955 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a9cbc3a398937576745132301 :=
  node lb full 0x9a9cbc3a398937576745132301 0 [(0x15,0,0x9a9cbc3a39893715576745132301)] [] [(0x19,11,12,false,[1,11]),(0x59,11,12,false,[5,11])]
    (by decide +kernel) ⟨d1283 lb,trivial⟩

private theorem d954 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x199cbc3a398937576745132301 :=
  node lb full 0x199cbc3a398937576745132301 0 [(0x59,0,0x59199cbc3a398937576745132301),(0x5a,0x261504,0x599cbc1a3a398937576745132301),(0x9a,0,0x9a199cbc3a398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1348 lb,d1347 lb,d1349 lb,trivial⟩

private theorem d953 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab3a398937576745132301 :=
  node lb full 0x9c9bab3a398937576745132301 0 [(0x15,0,0x9c9bab3a39893715576745132301)] [] [(0x1c,0,24,false,[0]),(0x5c,4,24,false,[4])]
    (by decide +kernel) ⟨d1281 lb,trivial⟩

private theorem d952 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x199bab3a398937576745132301 :=
  node lb full 0x199bab3a398937576745132301 0 [(0x59,0xbcab9b8a7a694735251403,0x8c4c2c2b6b6a8a9a784656341201),(0x5c,0xbcab9a8978675645271605,0x6aacbc3b3a9a3868785614132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x9c,16,24,true,[12])]
    (by decide +kernel) ⟨d994 lb,d1171 lb,trivial⟩

private theorem d951 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc1a3a398937576745132301 :=
  node lb full 0x9cbc1a3a398937576745132301 0 [(0x59,0,0x599cbc1a3a398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x19,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1347 lb,trivial⟩

private theorem d950 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab13398937576745132301 :=
  node lb full 0x9c9bab13398937576745132301 0 [(0x35,0,0x9c9bab3513398937576745132301),(0x3c,0,0x3c9c9bab13398937576745132301),(0x5c,0,0x5c9c9bab13398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1338 lb,d1345 lb,d1346 lb,trivial⟩

private theorem d949 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x599bab13398937576745132301 :=
  node lb full 0x599bab13398937576745132301 0 [(0x39,0,0x39599bab13398937576745132301),(0x3c,0xbcab,0x599cbc3a13398937576745132301),(0x9c,0,0x9c599bab13398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4]),(0x5c,4,5,false,[4,5])]
    (by decide +kernel) ⟨d1343 lb,d1339 lb,d1344 lb,trivial⟩

private theorem d948 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x399bab13398937576745132301 :=
  node lb full 0x399bab13398937576745132301 0 [(0x59,0,0x59399bab13398937576745132301),(0x5c,0xbcab9a897867564536271305,0x6aacbc363a9a3868785614132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,10,11,false,[3,10]),(0x3c,10,11,false,[3,10]),(0x9c,16,18,true,[12])]
    (by decide +kernel) ⟨d1342 lb,d1163 lb,trivial⟩

private theorem d947 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9b3bab13398937576745132301 :=
  node lb full 0x9b3bab13398937576745132301 0 [] [] [(0x13,26,26,false,[]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4]),(0x39,20,20,false,[]),(0x3c,10,11,false,[3,10]),(0x59,20,20,true,[9]),(0x5c,4,5,false,[4,5]),(0x9c,16,24,true,[12])]
    (by decide +kernel) trivial

private theorem d946 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b3bab13398937576745132301 :=
  node lb full 0x5b3bab13398937576745132301 0 [(0x3c,0,0x5b3c3bab13398937576745132301)] [] [(0x13,26,26,false,[]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4]),(0x5c,4,5,false,[4,5])]
    (by decide +kernel) ⟨d1341 lb,trivial⟩

private theorem d945 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab13398937576745132301 :=
  node lb full 0x3c3bab13398937576745132301 0 [(0x5b,0,0x5b3c3bab13398937576745132301),(0x5c,0xbcab9a8978674534271305,0x466cbc363a9a3868785614132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,26,26,true,[11]),(0x9b,10,11,false,[3,10])]
    (by decide +kernel) ⟨d1341 lb,d1161 lb,trivial⟩

private theorem d944 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x353bab13398937576745132301 :=
  node lb full 0x353bab13398937576745132301 0 [(0x5c,0,0x5c353bab13398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x15,26,26,true,[11]),(0x1c,0,1,false,[0,1]),(0x3c,4,5,false,[3,4]),(0x59,10,11,false,[3,10]),(0x5b,4,5,false,[3,4]),(0x9b,4,5,false,[3,4])]
    (by decide +kernel) ⟨d1340 lb,trivial⟩

private theorem d943 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc3a13398937576745132301 :=
  node lb full 0x9cbc3a13398937576745132301 0 [(0x59,0,0x599cbc3a13398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x5a,16,18,true,[10]),(0x9a,16,18,true,[10])]
    (by decide +kernel) ⟨d1339 lb,trivial⟩

private theorem d942 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab3513398937576745132301 :=
  node lb full 0x9bab3513398937576745132301 0 [(0x59,0,0x5bab593513398937576745132301),(0x9c,0,0x9c9bab3513398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x39,4,5,false,[3,4]),(0x3c,4,5,false,[3,4]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d1336 lb,d1338 lb,trivial⟩

private theorem d941 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab3513398937576745132301 :=
  node lb full 0x5bab3513398937576745132301 0 [(0x59,0,0x5bab593513398937576745132301),(0x5c,0,0x5c5bab3513398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,4,5,false,[3,4]),(0x3c,4,5,false,[3,4])]
    (by decide +kernel) ⟨d1336 lb,d1337 lb,trivial⟩

private theorem d940 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab593513398937576745132301 :=
  node lb full 0xab593513398937576745132301 0 [(0x5b,0,0x5bab593513398937576745132301),(0x5c,0xbcab,0xbc5a593513398937576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x8c68466cbc6a8a9a784656341201)] [] [(0x13,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3b,4,5,false,[3,4]),(0x3c,4,5,false,[3,4])]
    (by decide +kernel) ⟨d1336 lb,d1335 lb,d999 lb,trivial⟩

private theorem d939 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a593513398937576745132301 :=
  node lb full 0x5a593513398937576745132301 0 [(0xab,0xbcab9b8a7a69574712,0x8c48242b6b6a8a9a784656341201),(0xac,0xab9b8a7a69574712,0x8c48242b6b6a8a9a784656341201),(0xbc,0,0xbc5a593513398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3b,4,5,false,[3,4]),(0x3c,4,5,false,[3,4])]
    (by decide +kernel) ⟨d992 lb,d992 lb,d1335 lb,trivial⟩

private theorem d938 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x188cacbc9a3837576745132301 :=
  node lb full 0x188cacbc9a3837576745132301 0 [(0x5a,0xab897b6a57482a1708,0x797c3c3b9bab8915576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x58,16,20,true,[8]),(0x8a,16,20,false,[])]
    (by decide +kernel) ⟨d1333 lb,trivial⟩

private theorem d937 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c5c5b9bab8915576745132301 :=
  node lb full 0x9c5c5b9bab8915576745132301 0 [(0x37,0,0x9c5c5b9bab893715576745132301),(0x3c,0,0x3c9c5c5b9bab8915576745132301),(0x7c,0x372604,0x3c9c5c5b9bab8915576745132301)] [] [(0x19,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1320 lb,d1334 lb,d1334 lb,trivial⟩

private theorem d936 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x79593b9bab8915576745132301 :=
  node lb full 0x79593b9bab8915576745132301 0 [(0x37,0xbc9b897a694736251403,0x6c2c2b8b6a488a9a784656341201),(0x3c,0,0x79593c3b9bab8915576745132301)] [] [(0x13,24,24,false,[]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,16,16,false,[]),(0x57,20,20,false,[]),(0x5c,8,9,false,[5,8]),(0x7c,20,22,true,[12])]
    (by decide +kernel) ⟨d987 lb,d1329 lb,trivial⟩

private theorem d935 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c3c3b9bab8915576745132301 :=
  node lb full 0x7c3c3b9bab8915576745132301 0 [(0x57,0,0x577c3c3b9bab8915576745132301),(0x59,0,0x7c593c3b9bab8915576745132301),(0x79,0,0x797c3c3b9bab8915576745132301)] [] [(0x17,24,24,false,[]),(0x19,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1332 lb,d1330 lb,d1333 lb,trivial⟩

private theorem d934 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x593c3b9bab8915576745132301 :=
  node lb full 0x593c3b9bab8915576745132301 0 [(0x79,0,0x79593c3b9bab8915576745132301),(0x7c,0,0x7c593c3b9bab8915576745132301),(0x9c,0,0x9c593c3b9bab8915576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,24,24,false,[]),(0x5c,16,16,false,[])]
    (by decide +kernel) ⟨d1329 lb,d1330 lb,d1331 lb,trivial⟩

private theorem d933 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cacbc5a598915576745132301 :=
  node lb full 0x9cacbc5a598915576745132301 0 [(0x37,0,0x9cacbc5a59893715576745132301),(0x39,0,0x3cacbc5a39598915576745132301),(0x79,0x372604,0x3cacbc5a39598915576745132301)] [] [(0x19,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x9a,24,24,false,[])]
    (by decide +kernel) ⟨d1311 lb,d1323 lb,d1323 lb,trivial⟩

private theorem d932 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc5a598915576745132301 :=
  node lb full 0x3cacbc5a598915576745132301 0 [(0x37,0,0x3cacbc5a59893715576745132301),(0x39,0,0x3cacbc5a39598915576745132301),(0x79,0x372604,0x7cacbc5a39598915576745132301)] [] [(0x13,24,24,true,[9]),(0x1a,0,1,false,[0,1]),(0x3a,16,16,false,[])]
    (by decide +kernel) ⟨d1310 lb,d1323 lb,d1324 lb,trivial⟩

private theorem d931 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a9cbc5a598915576745132301 :=
  node lb full 0x9a9cbc5a598915576745132301 0 [(0x37,0,0x9a9cbc5a59893715576745132301),(0x3a,0,0x3a9a9cbc5a598915576745132301),(0x7a,0x372604,0x3a9a9cbc5a598915576745132301)] [] [(0x19,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1308 lb,d1328 lb,d1328 lb,trivial⟩

private theorem d930 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab5a598915576745132301 :=
  node lb full 0x9c9bab5a598915576745132301 0 [(0x37,0,0x9c9bab5a59893715576745132301),(0x3c,0,0x3c9c9bab5a598915576745132301),(0x7c,0x372604,0x3c9c9bab5a598915576745132301)] [] [(0x1c,24,24,false,[])]
    (by decide +kernel) ⟨d1307 lb,d1327 lb,d1327 lb,trivial⟩

private theorem d929 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab5a598915576745132301 :=
  node lb full 0x3c3bab5a598915576745132301 0 [(0x79,0x372604,0x7c7bab5a39598915576745132301),(0x7c,0,0x7c3c3bab5a598915576745132301),(0x9c,0,0x9c3c3bab5a598915576745132301)] [] [(0x1c,24,24,true,[9])]
    (by decide +kernel) ⟨d1322 lb,d1325 lb,d1326 lb,trivial⟩

private theorem d928 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc5a39598915576745132301 :=
  node lb full 0xacbc5a39598915576745132301 0 [(0x37,0,0xacbc5a3959893715576745132301),(0x3c,0,0x3cacbc5a39598915576745132301),(0x7c,0,0x7cacbc5a39598915576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x3a,16,18,true,[10])]
    (by decide +kernel) ⟨d1302 lb,d1323 lb,d1324 lb,trivial⟩

private theorem d927 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab5a39598915576745132301 :=
  node lb full 0x7bab5a39598915576745132301 0 [(0x37,0xbc9b897a694736251403,0x6c2c2b8b6a488a9a784656341201),(0x7c,0,0x7c7bab5a39598915576745132301)] [] [(0x17,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x3c,16,18,true,[12])]
    (by decide +kernel) ⟨d987 lb,d1322 lb,trivial⟩

private theorem d926 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab5a39598915576745132301 :=
  node lb full 0x3bab5a39598915576745132301 0 [(0x37,0xbc9b897a694736251403,0x6c2c2b8b6a488a9a784656341201),(0x3c,0,0x3c3bab5a39598915576745132301)] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d987 lb,d1321 lb,trivial⟩

private theorem d925 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b9bab893715576745132301 :=
  node lb full 0x5c5b9bab893715576745132301 0 [(0x39,0,0x5c5b399bab893715576745132301),(0x3c,0,0x3c5c5b9bab893715576745132301),(0x9c,0,0x9c5c5b9bab893715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1c,24,24,false,[])]
    (by decide +kernel) ⟨d1314 lb,d1319 lb,d1320 lb,trivial⟩

private theorem d924 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39599bab893715576745132301 :=
  node lb full 0x39599bab893715576745132301 0 [(0x3b,0xbc9b897a694736251403,0x6c2c2b8b6a488a9a784656341201),(0x3c,0,0x3c39599bab893715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x5c,8,9,false,[5,8])]
    (by decide +kernel) ⟨d987 lb,d1318 lb,trivial⟩

private theorem d923 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x593b9bab893715576745132301 :=
  node lb full 0x593b9bab893715576745132301 0 [(0x39,0xbc9b897a694736251403,0x6c2c2b8b6a488a9a784656341201),(0x3c,0,0x593c3b9bab893715576745132301)] [] [(0x13,24,24,false,[]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x5c,8,9,false,[5,8]),(0x9c,16,18,true,[12])]
    (by decide +kernel) ⟨d987 lb,d1315 lb,trivial⟩

private theorem d922 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b9bab893715576745132301 :=
  node lb full 0x3c3b9bab893715576745132301 0 [(0x59,0,0x593c3b9bab893715576745132301),(0x5c,0,0x5c3c3b9bab893715576745132301),(0x9c,0,0x9c3c3b9bab893715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1c,24,24,false,[])]
    (by decide +kernel) ⟨d1315 lb,d1316 lb,d1317 lb,trivial⟩

private theorem d921 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b399bab893715576745132301 :=
  node lb full 0x5b399bab893715576745132301 0 [(0x59,0xbc9b7a69584735251403,0x8c2c2b6b6a488a9a784656341201),(0x5c,0,0x5c5b399bab893715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x15,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x9c,16,20,true,[12])]
    (by decide +kernel) ⟨d984 lb,d1314 lb,trivial⟩

private theorem d920 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x59399bab893715576745132301 :=
  node lb full 0x59399bab893715576745132301 0 [(0x5b,0xbc9b7a69584735251403,0x8c2c2b6b6a488a9a784656341201),(0x5c,0,0x5c59399bab893715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d984 lb,d1313 lb,trivial⟩

private theorem d919 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab59893715576745132301 :=
  node lb full 0x9c9bab59893715576745132301 0 [(0x35,0,0x9c9bab3559893715576745132301),(0x3c,0,0x3c9c9bab59893715576745132301),(0x5c,0,0x9c9bab5a59893715576745132301)] [] [(0x15,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1294 lb,d1312 lb,d1307 lb,trivial⟩

private theorem d918 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc5a59893715576745132301 :=
  node lb full 0xacbc5a59893715576745132301 0 [(0x39,0,0xacbc5a3959893715576745132301),(0x3a,0,0x3aacbc5a59893715576745132301),(0x3c,0,0x3cacbc5a59893715576745132301),(0x9c,0,0x9cacbc5a59893715576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1302 lb,d1309 lb,d1310 lb,d1311 lb,trivial⟩

private theorem d917 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc5a59893715576745132301 :=
  node lb full 0x9cbc5a59893715576745132301 0 [(0x39,0xbcac8a,0x5c3b5bab39893715576745132301),(0x3a,0,0x9cbc3a5a59893715576745132301),(0x9a,0,0x9a9cbc5a59893715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,24,24,false,[])]
    (by decide +kernel) ⟨d1290 lb,d1305 lb,d1308 lb,trivial⟩

private theorem d916 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab5a59893715576745132301 :=
  node lb full 0x9bab5a59893715576745132301 0 [(0x39,0xbc9b897a694736251403,0x6c2c2b8b6a488a9a784656341201),(0x3c,0xbcab9a89,0xacbc5b5a9a383715576745132301),(0x9c,0,0x9c9bab5a59893715576745132301)] [] [(0x19,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d987 lb,d1257 lb,d1307 lb,trivial⟩

private theorem d915 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab5a59893715576745132301 :=
  node lb full 0x3bab5a59893715576745132301 0 [(0x39,0xbc9b897a694736251403,0x6c2c2b8b6a488a9a784656341201),(0x3c,0,0x3c3bab5a59893715576745132301)] [] [(0x13,24,24,true,[9]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d987 lb,d1306 lb,trivial⟩

private theorem d914 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a5a59893715576745132301 :=
  node lb full 0xbc3a5a59893715576745132301 0 [(0x3c,0,0xbc3b3a5a59893715576745132301),(0x9c,0,0x9cbc3a5a59893715576745132301)] [] [(0x13,24,24,true,[9]),(0x1c,0,1,false,[0,1]),(0x9a,11,11,false,[11]),(0xac,11,11,false,[11])]
    (by decide +kernel) ⟨d1304 lb,d1305 lb,trivial⟩

private theorem d913 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3a5a59893715576745132301 :=
  node lb full 0xab3a5a59893715576745132301 0 [] [] [(0x13,24,24,true,[9]),(0x1c,12,12,false,[1]),(0x3c,12,12,false,[3])]
    (by decide +kernel) trivial

private theorem d912 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a3a5a59893715576745132301 :=
  node lb full 0x9a3a5a59893715576745132301 0 [] [] [(0x13,24,24,false,[]),(0x1b,11,11,false,[1]),(0x1c,12,12,false,[1]),(0x39,24,24,false,[]),(0x3b,11,11,false,[3]),(0x3c,12,12,false,[3]),(0x9b,24,24,true,[11]),(0x9c,24,24,true,[12]),(0xbc,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d911 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b3a5a59893715576745132301 :=
  node lb full 0x3b3a5a59893715576745132301 0 [(0x9b,0,0x9b3b3a5a59893715576745132301),(0xbc,0,0xbc3b3a5a59893715576745132301)] [] [(0x1b,24,24,true,[9]),(0x1c,0,1,false,[0,1]),(0x9a,11,11,false,[3]),(0xab,11,11,false,[3]),(0xac,11,11,false,[3])]
    (by decide +kernel) ⟨d1303 lb,d1304 lb,trivial⟩

private theorem d910 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a3959893715576745132301 :=
  node lb full 0xbc5a3959893715576745132301 0 [(0x3a,0,0xbc3a5a3959893715576745132301),(0x3c,0xbcac9b8a,0x5c3b5bab39893715576745132301),(0xac,0,0xacbc5a3959893715576745132301)] [] [(0x1a,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1301 lb,d1290 lb,d1302 lb,trivial⟩

private theorem d909 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5a3959893715576745132301 :=
  node lb full 0xab5a3959893715576745132301 0 [(0x3b,0xbc9b897a694736251403,0x6c2c2b8b6a488a9a784656341201),(0x3c,0xbcab,0xbc5b3a3959893715576745132301)] [] [(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d987 lb,d1297 lb,trivial⟩

private theorem d908 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a5a3959893715576745132301 :=
  node lb full 0x3a5a3959893715576745132301 0 [(0x3b,0,0x3b3a5a3959893715576745132301),(0x3c,0xbc,0x3b3a5a3959893715576745132301),(0xab,0,0xab3a5a3959893715576745132301),(0xac,0xbc,0xab3a5a3959893715576745132301),(0xbc,0,0xbc3a5a3959893715576745132301)] [] [(0x13,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1299 lb,d1299 lb,d1300 lb,d1300 lb,d1301 lb,trivial⟩

private theorem d907 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a3959893715576745132301 :=
  node lb full 0xbc3a3959893715576745132301 0 [(0x5a,0x35,0xbc5a593989353715576745132301),(0x5c,0,0xbc5b3a3959893715576745132301),(0xac,0,0xacbc3a3959893715576745132301)] [] [(0x15,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1238 lb,d1297 lb,d1298 lb,trivial⟩

private theorem d906 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3a3959893715576745132301 :=
  node lb full 0xab3a3959893715576745132301 0 [(0x5b,0x4534,0xab5a593989353715576745132301),(0x5c,0xbc,0xac5b3a3959893715576745132301)] [] [(0x15,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1237 lb,d1296 lb,trivial⟩

private theorem d905 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b3a3959893715576745132301 :=
  node lb full 0x5b3a3959893715576745132301 0 [(0xab,0,0xab5b3a3959893715576745132301),(0xac,0,0xac5b3a3959893715576745132301),(0xbc,0,0xbc5b3a3959893715576745132301)] [] [(0x1b,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1295 lb,d1296 lb,d1297 lb,trivial⟩

private theorem d904 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab3559893715576745132301 :=
  node lb full 0x9bab3559893715576745132301 0 [(0x59,0,0x5bab593989353715576745132301),(0x9c,0,0x9c9bab3559893715576745132301)] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x39,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x5c,16,20,true,[12])]
    (by decide +kernel) ⟨d1239 lb,d1294 lb,trivial⟩

private theorem d903 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab3559893715576745132301 :=
  node lb full 0x5bab3559893715576745132301 0 [(0x59,0,0x5bab593989353715576745132301),(0x5c,0,0x5c5bab3559893715576745132301)] [] [(0x13,24,24,true,[9]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1239 lb,d1293 lb,trivial⟩

private theorem d902 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab39893715576745132301 :=
  node lb full 0x9c9bab39893715576745132301 0 [(0x35,0,0x9c9bab3539893715576745132301),(0x3c,0,0x9c9bab3a39893715576745132301),(0x5c,0,0x5c9c9bab39893715576745132301)] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1268 lb,d1281 lb,d1292 lb,trivial⟩

private theorem d901 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9b5bab39893715576745132301 :=
  node lb full 0x9b5bab39893715576745132301 0 [(0x9c,0,0x9c9b5bab39893715576745132301)] [] [(0x13,24,24,false,[]),(0x15,26,26,false,[]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x39,24,24,true,[9]),(0x3c,8,9,false,[3,8]),(0x59,24,24,false,[]),(0x5c,10,11,false,[5,10])]
    (by decide +kernel) ⟨d1291 lb,trivial⟩

private theorem d900 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab39893715576745132301 :=
  node lb full 0x5c5bab39893715576745132301 0 [(0x3b,0,0x5c3b5bab39893715576745132301),(0x3c,0xbcab,0x5a5cbc3a39893715576745132301)] [] [(0x13,24,24,true,[9]),(0x1c,26,26,true,[11]),(0x9b,10,11,false,[5,10]),(0x9c,10,11,false,[5,10])]
    (by decide +kernel) ⟨d1290 lb,d1282 lb,trivial⟩

private theorem d899 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b5bab39893715576745132301 :=
  node lb full 0x3b5bab39893715576745132301 0 [(0x59,0,0x3b5bab5939893715576745132301),(0x5c,0,0x5c3b5bab39893715576745132301)] [] [(0x13,24,24,true,[9]),(0x15,26,26,false,[]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1288 lb,d1290 lb,trivial⟩

private theorem d898 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x355bab39893715576745132301 :=
  node lb full 0x355bab39893715576745132301 0 [(0x5c,0,0x5c355bab39893715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x15,24,24,true,[9]),(0x1c,0,1,false,[0,1]),(0x3c,8,9,false,[3,8]),(0x59,10,11,false,[3,10]),(0x5b,8,9,false,[3,8]),(0x9b,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1289 lb,trivial⟩

private theorem d897 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab5939893715576745132301 :=
  node lb full 0x5bab5939893715576745132301 0 [(0x3b,0,0x3b5bab5939893715576745132301),(0x3c,0xbcab,0x5cbc593a39893715576745132301)] [] [(0x13,24,24,false,[]),(0x15,26,26,true,[11]),(0x1c,0,1,false,[0,1]),(0x35,10,11,false,[3,10]),(0x5c,10,11,false,[5,10])]
    (by decide +kernel) ⟨d1288 lb,d1275 lb,trivial⟩

private theorem d896 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a5939893715576745132301 :=
  node lb full 0xbc5a5939893715576745132301 0 [(0x3a,0,0xbc5a593989353715576745132301),(0x3c,0xab,0xac5b593a39893715576745132301),(0xac,0,0xacbc5a5939893715576745132301)] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1238 lb,d1273 lb,d1287 lb,trivial⟩

private theorem d895 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5a5939893715576745132301 :=
  node lb full 0xab5a5939893715576745132301 0 [(0x3b,0,0xab5a593989353715576745132301),(0x3c,0xbcab,0xbc5b593a39893715576745132301)] [] [(0x13,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1237 lb,d1274 lb,trivial⟩

private theorem d894 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3a39893715576745132301 :=
  node lb full 0xacbc3a39893715576745132301 0 [(0x59,0,0xacbc593a39893715576745132301),(0x5a,0,0x5aacbc3a39893715576745132301),(0x5c,0,0x5cacbc3a39893715576745132301),(0x9c,0,0x9cacbc3a39893715576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1276 lb,d1284 lb,d1285 lb,d1286 lb,trivial⟩

private theorem d893 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc3a39893715576745132301 :=
  node lb full 0x9cbc3a39893715576745132301 0 [(0x59,0x9c,0x5cbc593a39893715576745132301),(0x5a,0,0x9cbc5a3a39893715576745132301),(0x9a,0,0x9a9cbc3a39893715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,24,24,false,[])]
    (by decide +kernel) ⟨d1275 lb,d1279 lb,d1283 lb,trivial⟩

private theorem d892 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5cbc3a39893715576745132301 :=
  node lb full 0x5cbc3a39893715576745132301 0 [(0x59,0,0x5cbc593a39893715576745132301),(0x5a,0,0x5a5cbc3a39893715576745132301)] [] [(0x15,27,27,true,[12]),(0x1a,24,24,true,[9]),(0x9c,8,9,false,[3,8]),(0xac,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1275 lb,d1282 lb,trivial⟩

private theorem d891 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab3a39893715576745132301 :=
  node lb full 0x9bab3a39893715576745132301 0 [(0x59,0xbc9b7a69584735251403,0x8c2c2b6b6a488a9a784656341201),(0x5c,0xbcab9a89,0xacbc3b3a9a583715576745132301),(0x9c,0,0x9c9bab3a39893715576745132301)] [] [(0x19,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d984 lb,d1264 lb,d1281 lb,trivial⟩

private theorem d890 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab3a39893715576745132301 :=
  node lb full 0x5bab3a39893715576745132301 0 [(0x59,0xbc9b7a69584735251403,0x8c2c2b6b6a488a9a784656341201),(0x5c,0,0x5c5bab3a39893715576745132301)] [] [(0x15,24,24,true,[9]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d984 lb,d1280 lb,trivial⟩

private theorem d889 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a3a39893715576745132301 :=
  node lb full 0xbc5a3a39893715576745132301 0 [(0x5c,0,0xbc5b5a3a39893715576745132301),(0x9c,0,0x9cbc5a3a39893715576745132301)] [] [(0x15,24,24,true,[9]),(0x1c,0,1,false,[0,1]),(0x9a,11,11,false,[11]),(0xac,11,11,false,[11])]
    (by decide +kernel) ⟨d1278 lb,d1279 lb,trivial⟩

private theorem d888 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5a3a39893715576745132301 :=
  node lb full 0xab5a3a39893715576745132301 0 [] [] [(0x15,24,24,true,[9]),(0x1c,12,12,false,[1]),(0x5c,12,12,false,[5])]
    (by decide +kernel) trivial

private theorem d887 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a5a3a39893715576745132301 :=
  node lb full 0x9a5a3a39893715576745132301 0 [] [] [(0x15,24,24,false,[]),(0x1b,11,11,false,[1]),(0x1c,12,12,false,[1]),(0x59,24,24,false,[]),(0x5b,11,11,false,[5]),(0x5c,12,12,false,[5]),(0x9b,24,24,true,[11]),(0x9c,24,24,true,[12]),(0xbc,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d886 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b5a3a39893715576745132301 :=
  node lb full 0x5b5a3a39893715576745132301 0 [(0x9b,0,0x9b5b5a3a39893715576745132301),(0xbc,0,0xbc5b5a3a39893715576745132301)] [] [(0x1b,24,24,true,[9]),(0x1c,0,1,false,[0,1]),(0x9a,11,11,false,[5]),(0xab,11,11,false,[5]),(0xac,11,11,false,[5])]
    (by decide +kernel) ⟨d1277 lb,d1278 lb,trivial⟩

private theorem d885 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc593a39893715576745132301 :=
  node lb full 0xbc593a39893715576745132301 0 [(0x5a,0,0xbc5a593a39893715576745132301),(0x5c,0,0x5cbc593a39893715576745132301),(0xac,0,0xacbc593a39893715576745132301)] [] [(0x1a,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1271 lb,d1275 lb,d1276 lb,trivial⟩

private theorem d884 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab593a39893715576745132301 :=
  node lb full 0xab593a39893715576745132301 0 [(0x5b,0xbc9b7a69584735251403,0x8c2c2b6b6a488a9a784656341201),(0x5c,0xbc,0xac5b593a39893715576745132301)] [] [(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d984 lb,d1273 lb,trivial⟩

private theorem d883 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b593a39893715576745132301 :=
  node lb full 0x5b593a39893715576745132301 0 [(0xab,0,0xab5b593a39893715576745132301),(0xac,0,0xac5b593a39893715576745132301),(0xbc,0,0xbc5b593a39893715576745132301)] [] [(0x1a,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1272 lb,d1273 lb,d1274 lb,trivial⟩

private theorem d882 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a593a39893715576745132301 :=
  node lb full 0x5a593a39893715576745132301 0 [(0x5b,0,0x5b5a593a39893715576745132301),(0x5c,0xbc,0x5b5a593a39893715576745132301),(0xab,0,0xab5a593a39893715576745132301),(0xac,0xbc,0xab5a593a39893715576745132301),(0xbc,0,0xbc5a593a39893715576745132301)] [] [(0x15,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1269 lb,d1269 lb,d1270 lb,d1270 lb,d1271 lb,trivial⟩

private theorem d881 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab3539893715576745132301 :=
  node lb full 0x9bab3539893715576745132301 0 [(0x59,0,0x5bab593989353715576745132301),(0x9c,0,0x9c9bab3539893715576745132301)] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x39,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d1239 lb,d1268 lb,trivial⟩

private theorem d880 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab3539893715576745132301 :=
  node lb full 0x5bab3539893715576745132301 0 [(0x59,0,0x5bab593989353715576745132301),(0x5c,0,0x5c5bab3539893715576745132301)] [] [(0x13,24,24,true,[9]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1239 lb,d1267 lb,trivial⟩

private theorem d879 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a583715576745132301 :=
  node lb full 0x8cacbc9a583715576745132301 0 [(0x3a,0,0x8c3aacbc9a583715576745132301)] [] [(0x18,25,25,false,[]),(0x1a,0,1,false,[0,1]),(0x38,16,18,true,[8]),(0x8a,16,18,false,[])]
    (by decide +kernel) ⟨d1266 lb,trivial⟩

private theorem d878 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc9a583715576745132301 :=
  node lb full 0x3cacbc9a583715576745132301 0 [(0x3a,0,0xacbc3b3a9a583715576745132301)] [] [(0x13,25,25,false,[]),(0x1a,0,1,false,[0,1]),(0x38,16,18,true,[8]),(0x8a,16,18,true,[10])]
    (by decide +kernel) ⟨d1264 lb,trivial⟩

private theorem d877 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3aacbc9a583715576745132301 :=
  node lb full 0x3aacbc9a583715576745132301 0 [(0x8a,0,0x8a3aacbc9a583715576745132301),(0x8c,0,0x8c3aacbc9a583715576745132301),(0xac,0,0xacbc3b3a9a583715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x38,16,18,true,[8])]
    (by decide +kernel) ⟨d1265 lb,d1266 lb,d1264 lb,trivial⟩

private theorem d876 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3a9a583715576745132301 :=
  node lb full 0xacbc3a9a583715576745132301 0 [(0x3a,0,0xacbc3b3a9a583715576745132301)] [] [(0x13,25,25,false,[]),(0x1a,0,1,false,[0,1]),(0x38,16,18,true,[8]),(0x8a,16,18,true,[10])]
    (by decide +kernel) ⟨d1264 lb,trivial⟩

private theorem d875 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8a3a9a583715576745132301 :=
  node lb full 0xbc8a3a9a583715576745132301 0 [(0x3c,0,0xbc8a3b3a9a583715576745132301)] [] [(0x13,25,25,false,[]),(0x1c,0,1,false,[0,1]),(0x38,16,18,false,[]),(0x8c,16,18,true,[12])]
    (by decide +kernel) ⟨d1261 lb,trivial⟩

private theorem d874 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b8a3a9a583715576745132301 :=
  node lb full 0x8b8a3a9a583715576745132301 0 [(0x3c,0xbc,0x8c8a3b3a9a583715576745132301)] [] [(0x13,25,25,false,[]),(0x1c,0,1,false,[0,1]),(0x3b,25,25,true,[11]),(0xbc,16,18,true,[12])]
    (by decide +kernel) ⟨d1260 lb,trivial⟩

private theorem d873 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3b3a9a583715576745132301 :=
  node lb full 0xbc3b3a9a583715576745132301 0 [(0x8a,0,0xbc8a3b3a9a583715576745132301),(0x8c,0,0x8cbc3b3a9a583715576745132301),(0xac,0,0xacbc3b3a9a583715576745132301)] [] []
    (by decide +kernel) ⟨d1261 lb,d1263 lb,d1264 lb,trivial⟩

private theorem d872 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b3b3a9a583715576745132301 :=
  node lb full 0x8b3b3a9a583715576745132301 0 [(0x8c,0,0x8c8b3b3a9a583715576745132301)] [] [(0x18,25,25,true,[10]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1262 lb,trivial⟩

private theorem d871 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a3b3a9a583715576745132301 :=
  node lb full 0x8a3b3a9a583715576745132301 0 [(0x8c,0,0x8c8a3b3a9a583715576745132301),(0xbc,0,0xbc8a3b3a9a583715576745132301)] [] [(0x1b,25,25,false,[]),(0x1c,0,1,false,[0,1]),(0x8b,25,25,true,[11])]
    (by decide +kernel) ⟨d1260 lb,d1261 lb,trivial⟩

private theorem d870 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a383715576745132301 :=
  node lb full 0x8cacbc9a383715576745132301 0 [(0x5a,0,0x8c5aacbc9a383715576745132301)] [] [(0x18,25,25,false,[]),(0x1a,0,1,false,[0,1]),(0x58,16,20,true,[8]),(0x8a,16,20,false,[])]
    (by decide +kernel) ⟨d1259 lb,trivial⟩

private theorem d869 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5cacbc9a383715576745132301 :=
  node lb full 0x5cacbc9a383715576745132301 0 [(0x5a,0,0xacbc5b5a9a383715576745132301)] [] [(0x15,25,25,false,[]),(0x1a,0,1,false,[0,1]),(0x58,16,20,true,[8]),(0x8a,16,20,true,[10])]
    (by decide +kernel) ⟨d1257 lb,trivial⟩

private theorem d868 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5aacbc9a383715576745132301 :=
  node lb full 0x5aacbc9a383715576745132301 0 [(0x8a,0,0x8a5aacbc9a383715576745132301),(0x8c,0,0x8c5aacbc9a383715576745132301),(0xac,0,0xacbc5b5a9a383715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x58,16,20,true,[8])]
    (by decide +kernel) ⟨d1258 lb,d1259 lb,d1257 lb,trivial⟩

private theorem d867 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc5a9a383715576745132301 :=
  node lb full 0xacbc5a9a383715576745132301 0 [(0x5a,0,0xacbc5b5a9a383715576745132301)] [] [(0x15,25,25,false,[]),(0x1a,0,1,false,[0,1]),(0x58,16,20,true,[8]),(0x8a,16,20,true,[10])]
    (by decide +kernel) ⟨d1257 lb,trivial⟩

private theorem d866 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8a5a9a383715576745132301 :=
  node lb full 0xbc8a5a9a383715576745132301 0 [(0x5c,0,0xbc8a5b5a9a383715576745132301)] [] [(0x15,25,25,false,[]),(0x1c,0,1,false,[0,1]),(0x58,16,20,false,[]),(0x8c,16,20,true,[12])]
    (by decide +kernel) ⟨d1254 lb,trivial⟩

private theorem d865 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b8a5a9a383715576745132301 :=
  node lb full 0x8b8a5a9a383715576745132301 0 [(0x5c,0xbc,0x8c8a5b5a9a383715576745132301)] [] [(0x15,25,25,false,[]),(0x1c,0,1,false,[0,1]),(0x5b,25,25,true,[11]),(0xbc,16,20,true,[12])]
    (by decide +kernel) ⟨d1253 lb,trivial⟩

private theorem d864 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5b5a9a383715576745132301 :=
  node lb full 0xbc5b5a9a383715576745132301 0 [(0x8a,0,0xbc8a5b5a9a383715576745132301),(0x8c,0,0x8cbc5b5a9a383715576745132301),(0xac,0,0xacbc5b5a9a383715576745132301)] [] []
    (by decide +kernel) ⟨d1254 lb,d1256 lb,d1257 lb,trivial⟩

private theorem d863 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b5b5a9a383715576745132301 :=
  node lb full 0x8b5b5a9a383715576745132301 0 [(0x8c,0,0x8c8b5b5a9a383715576745132301)] [] [(0x18,25,25,true,[10]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1255 lb,trivial⟩

private theorem d862 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a5b5a9a383715576745132301 :=
  node lb full 0x8a5b5a9a383715576745132301 0 [(0x8c,0,0x8c8a5b5a9a383715576745132301),(0xbc,0,0xbc8a5b5a9a383715576745132301)] [] [(0x1b,25,25,false,[]),(0x1c,0,1,false,[0,1]),(0x8b,25,25,true,[11])]
    (by decide +kernel) ⟨d1253 lb,d1254 lb,trivial⟩

private theorem d861 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8bab8959383715576745132301 :=
  node lb full 0x8bab8959383715576745132301 0 [(0x8c,0,0x8c8bab8959383715576745132301),(0xbc,0,0xbc8bab8959383715576745132301)] [] [(0x18,26,26,true,[11]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1251 lb,d1252 lb,trivial⟩

private theorem d860 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8a8959383715576745132301 :=
  node lb full 0xbc8a8959383715576745132301 0 [(0xac,0,0xacbc8a8959383715576745132301)] [] [(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1250 lb,trivial⟩

private theorem d859 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab8a8959383715576745132301 :=
  node lb full 0xab8a8959383715576745132301 0 [(0xbc,0xbc,0xab5a598938353715576745132301)] [] [(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1221 lb,trivial⟩

private theorem d858 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b9bab89353715576745132301 :=
  node lb full 0x5b9bab89353715576745132301 0 [(0x3c,0xbcab9a89,0x5cacbc9a38353715576745132301),(0x5c,0,0x5c5b9bab89353715576745132301)] [] [(0x15,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,24,24,false,[]),(0x39,8,9,false,[3,8]),(0x59,24,24,true,[9]),(0x9c,8,9,false,[8,9])]
    (by decide +kernel) ⟨d1230 lb,d1249 lb,trivial⟩

private theorem d857 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b9bab89353715576745132301 :=
  node lb full 0x3b9bab89353715576745132301 0 [(0x39,0,0x9bab3a3989353715576745132301),(0x3c,0,0x3c3b9bab89353715576745132301),(0x59,0,0x3b5bab5989353715576745132301),(0x9c,0xbc9b8a786b5a49271605,0x3a6a3cacbc9a3868785614132301)] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d1233 lb,d1248 lb,d1246 lb,d1178 lb,trivial⟩

private theorem d856 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x399bab89353715576745132301 :=
  node lb full 0x399bab89353715576745132301 0 [(0x9b,0,0x9bab3a3989353715576745132301),(0x9c,0,0x9c399bab89353715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3c,8,9,false,[3,8]),(0x59,8,9,false,[3,8]),(0x5b,8,9,false,[3,8]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d1233 lb,d1247 lb,trivial⟩

private theorem d855 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab5989353715576745132301 :=
  node lb full 0x5bab5989353715576745132301 0 [(0x3b,0,0x3b5bab5989353715576745132301),(0x3c,0xbcab9a89,0xbc5b5a9a38353715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x5c,8,9,false,[5,8])]
    (by decide +kernel) ⟨d1246 lb,d1227 lb,trivial⟩

private theorem d854 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a5989353715576745132301 :=
  node lb full 0xbc5a5989353715576745132301 0 [(0x3a,0,0xbc3a5a5989353715576745132301),(0x3c,0xbcac9b8a,0x5c5bab3989353715576745132301),(0xac,0,0xacbc5a5989353715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1243 lb,d1240 lb,d1245 lb,trivial⟩

private theorem d853 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5a5989353715576745132301 :=
  node lb full 0xab5a5989353715576745132301 0 [(0x3b,0,0x3bab5a5989353715576745132301),(0x3c,0xbcab9a89,0xbc5b5a9a38353715576745132301)] [] [(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1244 lb,d1227 lb,trivial⟩

private theorem d852 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a5a5989353715576745132301 :=
  node lb full 0x3a5a5989353715576745132301 0 [(0x3b,0,0x3b3a5a5989353715576745132301),(0x3c,0xbc,0x3b3a5a5989353715576745132301),(0xab,0xbc9b8a7a674635251403,0x8c282b6b6a488a9a784656341201),(0xac,0x9b8a7a674635251403,0x8c282b6b6a488a9a784656341201),(0xbc,0,0xbc3a5a5989353715576745132301)] [] [(0x13,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1242 lb,d1242 lb,d983 lb,d983 lb,d1243 lb,trivial⟩

private theorem d851 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab3989353715576745132301 :=
  node lb full 0x9bab3989353715576745132301 0 [(0x39,0,0x9bab3a3989353715576745132301),(0x3c,0xbcab,0x9cbc3a3989353715576745132301),(0x59,0,0x5bab593989353715576745132301),(0x9c,0,0x9c9bab3989353715576745132301)] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d1233 lb,d1235 lb,d1239 lb,d1241 lb,trivial⟩

private theorem d850 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab3989353715576745132301 :=
  node lb full 0x5bab3989353715576745132301 0 [(0x59,0,0x5bab593989353715576745132301),(0x5c,0,0x5c5bab3989353715576745132301)] [] [(0x13,24,24,true,[9]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1239 lb,d1240 lb,trivial⟩

private theorem d849 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab593989353715576745132301 :=
  node lb full 0xab593989353715576745132301 0 [(0x5b,0,0x5bab593989353715576745132301),(0x5c,0xbcab,0xbc5a593989353715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x8c6cbc686a488a9a784656341201)] [] [(0x13,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3b,8,9,false,[3,8]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1239 lb,d1238 lb,d981 lb,trivial⟩

private theorem d848 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a593989353715576745132301 :=
  node lb full 0x5a593989353715576745132301 0 [(0xab,0,0xab5a593989353715576745132301),(0xac,0xbc,0xab5a593989353715576745132301),(0xbc,0,0xbc5a593989353715576745132301)] [] [(0x13,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3b,8,9,false,[3,8]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1237 lb,d1237 lb,d1238 lb,trivial⟩

private theorem d847 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a3989353715576745132301 :=
  node lb full 0xbc3a3989353715576745132301 0 [(0x3b,0,0x3bbc3a3989353715576745132301),(0x9c,0,0x9cbc3a3989353715576745132301),(0xac,0,0xacbc3a3989353715576745132301)] [] [(0x1a,24,24,true,[9]),(0x1c,0,1,false,[0,1]),(0x59,8,9,false,[3,8]),(0x5a,10,10,false,[3]),(0x5c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1234 lb,d1235 lb,d1236 lb,trivial⟩

private theorem d846 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3a3989353715576745132301 :=
  node lb full 0xab3a3989353715576745132301 0 [(0x9b,0,0x9bab3a3989353715576745132301)] [] [(0x1c,0,1,false,[0,1]),(0x59,8,9,false,[3,8]),(0x5b,8,9,false,[3,8]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d1233 lb,trivial⟩

private theorem d845 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a38353715576745132301 :=
  node lb full 0xacbc9a38353715576745132301 0 [(0x5a,0,0xbc5b5a9a38353715576745132301),(0x5c,0,0x5cacbc9a38353715576745132301),(0x8a,0,0x8aacbc9a38353715576745132301),(0x8c,0,0x8cacbc9a38353715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x58,8,8,false,[3])]
    (by decide +kernel) ⟨d1227 lb,d1230 lb,d1231 lb,d1232 lb,trivial⟩

private theorem d844 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8a9a38353715576745132301 :=
  node lb full 0xbc8a9a38353715576745132301 0 [(0x5c,0xac9b,0x8cbc5a9a38353715576745132301),(0x8c,0,0xbc8b8a9a38353715576745132301)] [] [(0x18,25,25,true,[10]),(0x1c,0,1,false,[0,1]),(0x58,24,24,true,[8,10]),(0x5a,11,11,false,[11]),(0xac,11,11,false,[11])]
    (by decide +kernel) ⟨d1228 lb,d1229 lb,trivial⟩

private theorem d843 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab8a9a38353715576745132301 :=
  node lb full 0xab8a9a38353715576745132301 0 [] [] [(0x18,25,25,false,[]),(0x1c,12,12,false,[1]),(0x58,24,24,true,[8]),(0x5c,12,12,false,[5]),(0x8c,12,12,false,[8])]
    (by decide +kernel) trivial

private theorem d842 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b8a9a38353715576745132301 :=
  node lb full 0x8b8a9a38353715576745132301 0 [(0xbc,0,0xbc8b8a9a38353715576745132301)] [] [(0x1b,25,25,true,[10]),(0x1c,0,1,false,[0,1]),(0x5a,11,11,false,[8]),(0x5b,9,10,false,[8,9]),(0x5c,11,11,true,[10,12]),(0xab,11,11,false,[8]),(0xac,11,11,false,[8])]
    (by decide +kernel) ⟨d1229 lb,trivial⟩

private theorem d841 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a8a9a38353715576745132301 :=
  node lb full 0x5a8a9a38353715576745132301 0 [] [] [(0x18,25,25,false,[]),(0x1b,11,11,false,[1]),(0x1c,12,12,false,[1]),(0x58,24,24,true,[8]),(0x5b,11,11,false,[5]),(0x5c,12,12,false,[5]),(0x8b,11,11,false,[8]),(0x8c,12,12,false,[8]),(0xbc,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d840 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a9a38353715576745132301 :=
  node lb full 0xbc5a9a38353715576745132301 0 [(0x58,0,0xbc585a9a38353715576745132301),(0x5c,0,0xbc5b5a9a38353715576745132301),(0x8c,0,0x8cbc5a9a38353715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1225 lb,d1227 lb,d1228 lb,trivial⟩

private theorem d839 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b5a9a38353715576745132301 :=
  node lb full 0x5b5a9a38353715576745132301 0 [(0x8b,0,0x8b5b5a9a38353715576745132301),(0x8c,0xbcab9a,0x5c5bab8938353715576745132301),(0xbc,0,0xbc5b5a9a38353715576745132301)] [] [(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1226 lb,d1223 lb,d1227 lb,trivial⟩

private theorem d838 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x585a9a38353715576745132301 :=
  node lb full 0x585a9a38353715576745132301 0 [(0x8b,0xbcab9a7a6746251303,0x8c282b6b6a488a9a784656341201),(0x8c,0xab9a7a6746251303,0x8c282b6b6a488a9a784656341201),(0xbc,0,0xbc585a9a38353715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5b,9,10,false,[5,9]),(0x5c,9,10,false,[5,9])]
    (by decide +kernel) ⟨d983 lb,d983 lb,d1225 lb,trivial⟩

private theorem d837 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab8938353715576745132301 :=
  node lb full 0x9bab8938353715576745132301 0 [(0x59,0xbc9b7a6746251303,0x8c282b6b6a488a9a784656341201),(0x9c,0,0x9c9bab8938353715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d983 lb,d1224 lb,trivial⟩

private theorem d836 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab8938353715576745132301 :=
  node lb full 0x5bab8938353715576745132301 0 [(0x59,0xbc9b7a6746251303,0x8c282b6b6a488a9a784656341201),(0x5c,0,0x5c5bab8938353715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d983 lb,d1223 lb,trivial⟩

private theorem d835 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab598938353715576745132301 :=
  node lb full 0xab598938353715576745132301 0 [(0x5b,0xbc9b7a6746251303,0x8c282b6b6a488a9a784656341201),(0x5c,0xbcab,0xbc5a598938353715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x8cbc6b686a488a9a784656341201)] [] [(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d983 lb,d1222 lb,d979 lb,trivial⟩

private theorem d834 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a598938353715576745132301 :=
  node lb full 0x5a598938353715576745132301 0 [(0xab,0,0xab5a598938353715576745132301),(0xac,0xbc,0xab5a598938353715576745132301),(0xbc,0,0xbc5a598938353715576745132301)] [] [(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1221 lb,d1221 lb,d1222 lb,trivial⟩

private theorem d833 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c5c5bab597989671545132301 :=
  node lb full 0x7c5c5bab597989671545132301 0 [(0x3b,0,0x7c5c3b5bab597989671545132301),(0x3c,0,0x3c7c5c5bab597989671545132301)] [] [(0x17,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1217 lb,d1220 lb,trivial⟩

private theorem d832 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c575bab597989671545132301 :=
  node lb full 0x7c575bab597989671545132301 0 [(0x3b,0,0x7c573b5bab597989671545132301),(0x3c,0,0x3c7c575bab597989671545132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1216 lb,d1219 lb,trivial⟩

private theorem d831 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x37575bab597989671545132301 :=
  node lb full 0x37575bab597989671545132301 0 [(0x3c,0,0x3c37575bab597989671545132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,16,16,false,[]),(0x5c,6,7,false,[5,6])]
    (by decide +kernel) ⟨d1218 lb,trivial⟩

private theorem d830 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c3b5bab597989671545132301 :=
  node lb full 0x5c3b5bab597989671545132301 0 [(0x37,0,0x5c373b5bab597989671545132301),(0x7c,0,0x7c5c3b5bab597989671545132301)] [] [(0x13,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3c,16,12,false,[5])]
    (by decide +kernel) ⟨d1214 lb,d1217 lb,trivial⟩

private theorem d829 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x573b5bab597989671545132301 :=
  node lb full 0x573b5bab597989671545132301 0 [(0x3c,0,0x573c3b5bab597989671545132301),(0x7c,0,0x7c573b5bab597989671545132301)] [] [(0x13,22,22,false,[]),(0x15,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,16,16,false,[]),(0x37,22,22,true,[7]),(0x5c,6,7,false,[5,6])]
    (by decide +kernel) ⟨d1215 lb,d1216 lb,trivial⟩

private theorem d828 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b5bab597989671545132301 :=
  node lb full 0x3c3b5bab597989671545132301 0 [(0x57,0,0x573c3b5bab597989671545132301)] [] [(0x15,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x1c,0,0,false,[0]),(0x5c,16,16,false,[]),(0x7c,16,6,false,[6])]
    (by decide +kernel) ⟨d1215 lb,trivial⟩

private theorem d827 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x373b5bab597989671545132301 :=
  node lb full 0x373b5bab597989671545132301 0 [(0x5c,0,0x5c373b5bab597989671545132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x17,16,16,true,[7]),(0x1c,0,1,false,[0,1]),(0x35,6,7,false,[3,6]),(0x3c,6,7,false,[3,6]),(0x57,16,16,false,[]),(0x7c,16,22,true,[12])]
    (by decide +kernel) ⟨d1214 lb,trivial⟩

private theorem d826 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c7cbc5a597989671545132301 :=
  node lb full 0x3c7cbc5a597989671545132301 0 [] [] [(0x13,27,27,false,[]),(0x17,0,1,false,[0,1]),(0x1a,22,22,false,[]),(0x37,16,16,false,[]),(0x3a,20,22,true,[10]),(0x7a,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d825 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b7bab397989671545132301 :=
  node lb full 0x5c5b7bab397989671545132301 0 [] [] [(0x13,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1c,26,26,false,[]),(0x37,16,16,false,[]),(0x3c,20,26,true,[12]),(0x7c,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d824 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x355b7bab397989671545132301 :=
  node lb full 0x355b7bab397989671545132301 0 [(0x3c,0,0x3c355b7bab397989671545132301)] [] [(0x13,0,1,false,[0,1]),(0x15,16,16,true,[5]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x37,6,7,false,[3,6]),(0x57,16,16,false,[]),(0x5c,16,22,true,[12]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d1213 lb,trivial⟩

private theorem d823 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b3bab397989671545132301 :=
  node lb full 0x5c5b3bab397989671545132301 0 [(0x37,0,0x5c5b373bab397989671545132301)] [] [(0x13,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x1c,0,0,false,[0]),(0x3c,20,20,false,[]),(0x7c,20,6,false,[6])]
    (by decide +kernel) ⟨d1207 lb,trivial⟩

private theorem d822 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x575b3bab397989671545132301 :=
  node lb full 0x575b3bab397989671545132301 0 [(0x3c,0,0x575b3c3bab397989671545132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x17,20,20,true,[7]),(0x1c,0,1,false,[0,1]),(0x35,6,7,false,[3,6]),(0x37,20,20,false,[]),(0x5c,6,7,false,[5,6]),(0x7c,20,22,true,[12])]
    (by decide +kernel) ⟨d1210 lb,trivial⟩

private theorem d821 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c3c3bab397989671545132301 :=
  node lb full 0x7c3c3bab397989671545132301 0 [(0x5b,0,0x7c5b3c3bab397989671545132301),(0x5c,0,0x5c7c3c3bab397989671545132301)] [] [(0x17,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1211 lb,d1212 lb,trivial⟩

private theorem d820 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b3c3bab397989671545132301 :=
  node lb full 0x5b3c3bab397989671545132301 0 [(0x57,0,0x575b3c3bab397989671545132301),(0x7c,0,0x7c5b3c3bab397989671545132301)] [] [(0x15,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,20,12,false,[3])]
    (by decide +kernel) ⟨d1210 lb,d1211 lb,trivial⟩

private theorem d819 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c373bab397989671545132301 :=
  node lb full 0x7c373bab397989671545132301 0 [(0x5b,0,0x7c5b373bab397989671545132301),(0x5c,0,0x5c7c373bab397989671545132301)] [] [(0x13,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1208 lb,d1209 lb,trivial⟩

private theorem d818 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b373bab397989671545132301 :=
  node lb full 0x5b373bab397989671545132301 0 [(0x5c,0,0x5c5b373bab397989671545132301),(0x7c,0,0x7c5b373bab397989671545132301)] [] [(0x13,0,1,false,[0,1]),(0x15,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,20,20,false,[]),(0x3c,6,7,false,[3,6]),(0x57,22,22,true,[7])]
    (by decide +kernel) ⟨d1207 lb,d1208 lb,trivial⟩

private theorem d817 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x57373bab397989671545132301 :=
  node lb full 0x57373bab397989671545132301 0 [(0x5c,0,0x5c57373bab397989671545132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,20,20,false,[]),(0x3c,6,7,false,[3,6])]
    (by decide +kernel) ⟨d1206 lb,trivial⟩

private theorem d816 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c7cbc3a397989671545132301 :=
  node lb full 0x5c7cbc3a397989671545132301 0 [] [] [(0x15,27,27,false,[]),(0x17,0,1,false,[0,1]),(0x1a,22,22,false,[]),(0x57,20,20,false,[]),(0x5a,16,22,true,[10]),(0x7a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d815 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x46488cacbc9a68785614132301 :=
  node lb full 0x46488cacbc9a68785614132301 0 [(0x6a,0,0x6a46488cacbc9a68785614132301)] [] [(0x38,5,23,false,[5]),(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1205 lb,trivial⟩

private theorem d814 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a8c6aacbc9a68785614132301 :=
  node lb full 0x8a8c6aacbc9a68785614132301 0 [(0x16,0,0x8a8c166aacbc9a68785614132301),(0x38,0,0x3a6a3cacbc9a3868785614132301),(0x48,0,0x488a8c6aacbc9a68785614132301)] [] [(0x3a,0,1,false,[0,1]),(0x46,5,6,false,[4,5]),(0x4a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1196 lb,d1178 lb,d1204 lb,trivial⟩

private theorem d813 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488c6aacbc9a68785614132301 :=
  node lb full 0x488c6aacbc9a68785614132301 0 [(0x16,0,0x488c166aacbc9a68785614132301),(0x3a,0,0x488c3a6aacbc9a68785614132301),(0x4a,0,0x4a488c6aacbc9a68785614132301)] [] [(0x38,5,23,false,[5]),(0x46,20,20,true,[8]),(0x8a,5,23,false,[5])]
    (by decide +kernel) ⟨d1195 lb,d1199 lb,d1203 lb,trivial⟩

private theorem d812 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c4a6aacbc9a68785614132301 :=
  node lb full 0x8c4a6aacbc9a68785614132301 0 [(0x16,0,0x8c4a166aacbc9a68785614132301),(0x38,0,0x4a6a3cacbc9a3868785614132301),(0x3a,0,0x8c3a4a6aacbc9a68785614132301),(0x48,0,0x488c4a6aacbc9a68785614132301),(0x8a,0,0x8c8a4a6aacbc9a68785614132301)] [] [(0x46,20,20,true,[10])]
    (by decide +kernel) ⟨d1194 lb,d1179 lb,d1200 lb,d1202 lb,d1201 lb,trivial⟩

private theorem d811 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a4a6aacbc9a68785614132301 :=
  node lb full 0x8a4a6aacbc9a68785614132301 0 [(0x16,0,0x8a4a166aacbc9a68785614132301),(0x38,0,0x3a4a6aacbc9a3868785614132301),(0x3c,0x8a7b59,0xac4a6aacbc9a3868785614132301),(0x8c,0,0x8c8a4a6aacbc9a68785614132301)] [] [(0x46,20,20,false,[]),(0x48,21,21,false,[])]
    (by decide +kernel) ⟨d1193 lb,d1181 lb,d1182 lb,d1201 lb,trivial⟩

private theorem d810 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a4a6aacbc9a68785614132301 :=
  node lb full 0x3a4a6aacbc9a68785614132301 0 [(0x16,0,0x3a4a166aacbc9a68785614132301),(0x38,0,0x3a4a6aacbc9a3868785614132301),(0x3c,0xac8c7b59,0x3a4a6aacbc9a3868785614132301),(0x8c,0,0x8c3a4a6aacbc9a68785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x46,20,20,false,[])]
    (by decide +kernel) ⟨d1191 lb,d1181 lb,d1181 lb,d1200 lb,trivial⟩

private theorem d809 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c3a6aacbc9a68785614132301 :=
  node lb full 0x8c3a6aacbc9a68785614132301 0 [(0x16,0,0x8c3a166aacbc9a68785614132301),(0x34,0,0x8c343a6aacbc9a68785614132301),(0x38,0x8a,0x3a6a3cacbc9a3868785614132301),(0x48,0,0x488c3a6aacbc9a68785614132301)] [] [(0x36,16,16,false,[]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1190 lb,d1198 lb,d1178 lb,d1199 lb,trivial⟩

private theorem d808 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343a6aacbc9a68785614132301 :=
  node lb full 0x343a6aacbc9a68785614132301 0 [(0x16,0,0x343a166aacbc9a68785614132301),(0x48,0,0x48343a6aacbc9a68785614132301),(0x4c,0xac8c7b59,0x48343a6aacbc9a68785614132301),(0x8c,0,0x8c343a6aacbc9a68785614132301)] [] [(0x36,16,18,true,[4])]
    (by decide +kernel) ⟨d1189 lb,d1197 lb,d1197 lb,d1198 lb,trivial⟩

private theorem d807 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c166aacbc9a68785614132301 :=
  node lb full 0x8c166aacbc9a68785614132301 0 [(0x38,0,0x166a3cacbc9a3868785614132301),(0x3a,0,0x8c3a166aacbc9a68785614132301),(0x48,0,0x488c166aacbc9a68785614132301),(0x4a,0,0x8c4a166aacbc9a68785614132301),(0x8a,0,0x8a8c166aacbc9a68785614132301)] [] [(0x46,5,6,false,[5]),(0x68,4,4,false,[]),(0x6a,4,4,false,[])]
    (by decide +kernel) ⟨d1177 lb,d1190 lb,d1195 lb,d1194 lb,d1196 lb,trivial⟩

private theorem d806 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a166aacbc9a68785614132301 :=
  node lb full 0x4a166aacbc9a68785614132301 0 [(0x38,0,0x4a166aacbc9a3868785614132301),(0x3a,0,0x3a4a166aacbc9a68785614132301),(0x3c,0x8c7b59,0x4a166aacbc9a3868785614132301),(0x46,0,0x464a166aacbc9a68785614132301),(0x8a,0,0x8a4a166aacbc9a68785614132301),(0x8c,0,0x8c4a166aacbc9a68785614132301),(0xac,0xac8c7b59,0x8a4a166aacbc9a68785614132301)] [] []
    (by decide +kernel) ⟨d1180 lb,d1191 lb,d1180 lb,d1192 lb,d1193 lb,d1194 lb,d1193 lb,trivial⟩

private theorem d805 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a166aacbc9a68785614132301 :=
  node lb full 0x3a166aacbc9a68785614132301 0 [(0x34,0,0x343a166aacbc9a68785614132301),(0x8c,0,0x8c3a166aacbc9a68785614132301)] [] [(0x36,16,4,false,[]),(0x46,5,6,false,[5])]
    (by decide +kernel) ⟨d1189 lb,d1190 lb,trivial⟩

private theorem d804 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c3cbc3a6a9a68785614132301 :=
  node lb full 0x8c3cbc3a6a9a68785614132301 0 [(0x34,0,0x8c343cbc3a6a9a68785614132301),(0x48,0,0x488c3cbc3a6a9a68785614132301)] [] [(0x36,5,6,false,[3,5]),(0x38,21,21,false,[]),(0x46,5,6,false,[4,5]),(0x68,16,16,false,[])]
    (by decide +kernel) ⟨d1187 lb,d1188 lb,trivial⟩

private theorem d803 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343cbc3a6a9a68785614132301 :=
  node lb full 0x343cbc3a6a9a68785614132301 0 [(0x48,0,0x48343cbc3a6a9a68785614132301),(0x8c,0,0x8c343cbc3a6a9a68785614132301)] [] [(0x36,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1186 lb,d1187 lb,trivial⟩

private theorem d802 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cacbc4a496968785614132301 :=
  node lb full 0x9cacbc4a496968785614132301 0 [(0x38,0,0x9cacbc4a49693868785614132301),(0x39,0,0x3cacbc4a39496968785614132301),(0x89,0x38271605,0x3cacbc4a39496968785614132301)] [] [(0x9a,20,20,false,[])]
    (by decide +kernel) ⟨d1149 lb,d1183 lb,d1183 lb,trivial⟩

private theorem d801 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc4a496968785614132301 :=
  node lb full 0x3cacbc4a496968785614132301 0 [(0x38,0,0x3cacbc4a49693868785614132301),(0x39,0,0x3cacbc4a39496968785614132301),(0x89,0x38271605,0x8cacbc4a39496968785614132301)] [] [(0x3a,16,16,false,[])]
    (by decide +kernel) ⟨d1148 lb,d1183 lb,d1184 lb,trivial⟩

private theorem d800 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a9cbc4a496968785614132301 :=
  node lb full 0x9a9cbc4a496968785614132301 0 [(0x38,0,0x9a9cbc4a49693868785614132301),(0x3a,0,0x3a9a9cbc4a496968785614132301),(0x8a,0x38271605,0x3a9a9cbc4a496968785614132301)] [] []
    (by decide +kernel) ⟨d1146 lb,d1185 lb,d1185 lb,trivial⟩

private theorem d799 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc4a39496968785614132301 :=
  node lb full 0xacbc4a39496968785614132301 0 [(0x38,0,0xacbc4a3949693868785614132301),(0x3c,0,0x3cacbc4a39496968785614132301),(0x8c,0,0x8cacbc4a39496968785614132301)] [] [(0x3a,16,18,true,[10])]
    (by decide +kernel) ⟨d1136 lb,d1183 lb,d1184 lb,trivial⟩

private theorem d798 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a6aacbc9a3868785614132301 :=
  node lb full 0x4a6aacbc9a3868785614132301 0 [(0x16,0,0x4a166aacbc9a3868785614132301),(0x3a,0,0x3a4a6aacbc9a3868785614132301),(0x3c,0,0x4a6a3cacbc9a3868785614132301),(0xac,0,0xac4a6aacbc9a3868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[]),(0x46,20,20,true,[10])]
    (by decide +kernel) ⟨d1180 lb,d1181 lb,d1179 lb,d1182 lb,trivial⟩

private theorem d797 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x166aacbc9a3868785614132301 :=
  node lb full 0x166aacbc9a3868785614132301 0 [(0x3c,0,0x166a3cacbc9a3868785614132301),(0x4a,0,0x4a166aacbc9a3868785614132301)] [] [(0x34,4,21,false,[]),(0x36,16,4,false,[]),(0x3a,21,21,true,[10]),(0x46,5,6,false,[5]),(0x6a,4,4,false,[])]
    (by decide +kernel) ⟨d1177 lb,d1180 lb,trivial⟩

private theorem d796 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a3cacbc9a3868785614132301 :=
  node lb full 0x6a3cacbc9a3868785614132301 0 [(0x16,0,0x166a3cacbc9a3868785614132301),(0x34,0,0x6a343cacbc9a3868785614132301),(0x3a,0,0x3a6a3cacbc9a3868785614132301),(0x4a,0,0x4a6a3cacbc9a3868785614132301)] [] [(0x36,16,16,false,[]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1177 lb,d1176 lb,d1178 lb,d1179 lb,trivial⟩

private theorem d795 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343cacbc9a3868785614132301 :=
  node lb full 0x343cacbc9a3868785614132301 0 [(0x36,0,0x36343cacbc9a3868785614132301),(0x3a,0x7b6a59,0x36343cacbc9a3868785614132301),(0x6a,0,0x6a343cacbc9a3868785614132301)] [] []
    (by decide +kernel) ⟨d1175 lb,d1175 lb,d1176 lb,trivial⟩

private theorem d794 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6aacbc3a9a3868785614132301 :=
  node lb full 0x6aacbc3a9a3868785614132301 0 [(0x34,0,0x6aacbc343a9a3868785614132301),(0x3a,0,0x3a6aacbc3a9a3868785614132301),(0x4a,0,0x4a6aacbc3a9a3868785614132301)] [] [(0x36,5,6,false,[3,5]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1157 lb,d1173 lb,d1174 lb,trivial⟩

private theorem d793 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4aacbc3a9a3868785614132301 :=
  node lb full 0x4aacbc3a9a3868785614132301 0 [(0x36,0,0x4aacbc363a9a3868785614132301)] [] [(0x34,11,12,false,[3,11]),(0x46,11,12,false,[4,11])]
    (by decide +kernel) ⟨d1162 lb,trivial⟩

private theorem d792 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac6cbc3a9a3868785614132301 :=
  node lb full 0xac6cbc3a9a3868785614132301 0 [(0x34,0,0xac6cbc343a9a3868785614132301),(0x4a,0,0x4aac6cbc3a9a3868785614132301)] [] [(0x36,5,6,false,[3,5]),(0x3a,27,27,false,[]),(0x46,5,6,false,[4,5]),(0x6a,16,16,false,[])]
    (by decide +kernel) ⟨d1156 lb,d1172 lb,trivial⟩

private theorem d791 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3b3a9a3868785614132301 :=
  node lb full 0xacbc3b3a9a3868785614132301 0 [(0x46,0,0xacbc3b3a9a463868785614132301),(0x4a,0,0x4aacbc3b3a9a3868785614132301),(0x6a,0,0x6aacbc3b3a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d1126 lb,d1170 lb,d1171 lb,trivial⟩

private theorem d790 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4b6b3b3a9a3868785614132301 :=
  node lb full 0x4b6b3b3a9a3868785614132301 0 [(0x4c,0,0x4c4b6b3b3a9a3868785614132301)] [] [(0x46,5,6,false,[4,5]),(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d1169 lb,trivial⟩

private theorem d789 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab4b3b3a9a3868785614132301 :=
  node lb full 0xab4b3b3a9a3868785614132301 0 [(0x4c,0,0xab4c4b3b3a9a3868785614132301)] [] [(0x46,5,6,false,[4,5]),(0x4a,25,25,false,[]),(0x6a,21,21,true,[10]),(0x6c,5,6,false,[5,6]),(0xac,16,25,true,[12])]
    (by decide +kernel) ⟨d1167 lb,trivial⟩

private theorem d788 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b4b3b3a9a3868785614132301 :=
  node lb full 0x6b4b3b3a9a3868785614132301 0 [(0x4c,0,0x6b4c4b3b3a9a3868785614132301)] [] [(0x46,5,6,false,[4,5]),(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d1165 lb,trivial⟩

private theorem d787 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c4b3b3a9a3868785614132301 :=
  node lb full 0x4c4b3b3a9a3868785614132301 0 [(0x6b,0,0x6b4c4b3b3a9a3868785614132301),(0x6c,0,0x6c4c4b3b3a9a3868785614132301),(0xab,0,0xab4c4b3b3a9a3868785614132301),(0xac,0,0xac4c4b3b3a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d1165 lb,d1166 lb,d1167 lb,d1168 lb,trivial⟩

private theorem d786 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x464b3b3a9a3868785614132301 :=
  node lb full 0x464b3b3a9a3868785614132301 0 [(0x6c,0,0x6c464b3b3a9a3868785614132301)] [] [(0x4c,5,6,false,[4,5]),(0x6b,5,6,false,[4,5]),(0xab,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1164 lb,trivial⟩

private theorem d785 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc363a9a3868785614132301 :=
  node lb full 0xacbc363a9a3868785614132301 0 [(0x46,0,0xacbc46363a9a3868785614132301),(0x4a,0,0x4aacbc363a9a3868785614132301),(0x6a,0,0x6aacbc363a9a3868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x3a,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1159 lb,d1162 lb,d1163 lb,trivial⟩

private theorem d784 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc363a9a3868785614132301 :=
  node lb full 0x6cbc363a9a3868785614132301 0 [(0x46,0,0x466cbc363a9a3868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x36,27,27,true,[12]),(0x4c,0,1,false,[0,1]),(0xac,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1161 lb,trivial⟩

private theorem d783 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4b6b363a9a3868785614132301 :=
  node lb full 0x4b6b363a9a3868785614132301 0 [(0x4c,0,0x4c4b6b363a9a3868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x3c,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1160 lb,trivial⟩

private theorem d782 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc46363a9a3868785614132301 :=
  node lb full 0xbc46363a9a3868785614132301 0 [(0x4c,0,0xbc4b46363a9a3868785614132301),(0xac,0,0xacbc46363a9a3868785614132301)] [] [(0x34,20,20,true,[6]),(0x3c,5,6,false,[3,5]),(0x6a,11,11,false,[11]),(0x6c,11,11,false,[11])]
    (by decide +kernel) ⟨d1158 lb,d1159 lb,trivial⟩

private theorem d781 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b46363a9a3868785614132301 :=
  node lb full 0x6b46363a9a3868785614132301 0 [] [] [(0x34,20,20,false,[]),(0x3c,12,12,false,[3]),(0x4c,12,12,false,[4])]
    (by decide +kernel) trivial

private theorem d780 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a46363a9a3868785614132301 :=
  node lb full 0x6a46363a9a3868785614132301 0 [] [] [(0x34,20,20,false,[]),(0x3b,11,11,false,[3]),(0x3c,12,12,false,[3]),(0x46,16,16,false,[]),(0x4b,11,11,false,[4]),(0x4c,12,12,false,[4]),(0x6b,25,25,true,[11]),(0x6c,25,25,true,[12]),(0xbc,11,11,false,[11])]
    (by decide +kernel) trivial

private theorem d779 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4b46363a9a3868785614132301 :=
  node lb full 0x4b46363a9a3868785614132301 0 [(0xbc,0,0xbc4b46363a9a3868785614132301)] [] [(0x3b,20,20,true,[6]),(0x3c,5,6,false,[3,5]),(0x6a,11,11,false,[4]),(0x6b,11,11,false,[4]),(0x6c,11,11,false,[4])]
    (by decide +kernel) ⟨d1158 lb,trivial⟩

private theorem d778 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc343a9a3868785614132301 :=
  node lb full 0xacbc343a9a3868785614132301 0 [(0x6a,0,0x6aacbc343a9a3868785614132301)] [] [(0x36,9,10,false,[3,9]),(0x3a,9,10,false,[3,9])]
    (by decide +kernel) ⟨d1157 lb,trivial⟩

private theorem d777 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc343a9a3868785614132301 :=
  node lb full 0x6cbc343a9a3868785614132301 0 [(0x4c,0,0x4c6cbc343a9a3868785614132301),(0xac,0,0xac6cbc343a9a3868785614132301)] [] [(0x36,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1155 lb,d1156 lb,trivial⟩

private theorem d776 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c3c3bab693868785614132301 :=
  node lb full 0x4c3c3bab693868785614132301 0 [(0x49,0,0x494c3c3bab693868785614132301)] [] [(0x9c,5,6,false,[5,6]),(0xbc,5,6,false,[5,6])]
    (by decide +kernel) ⟨d1154 lb,trivial⟩

private theorem d775 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x49343bab693868785614132301 :=
  node lb full 0x49343bab693868785614132301 0 [(0x4c,0,0x4c49343bab693868785614132301)] [] [(0x34,10,11,false,[3,10]),(0x3c,10,11,false,[3,10])]
    (by decide +kernel) ⟨d1153 lb,trivial⟩

private theorem d774 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab49693868785614132301 :=
  node lb full 0x9c9bab49693868785614132301 0 [(0x3c,0,0x3c9c9bab49693868785614132301),(0x4c,0x9a8a796857,0x6c6b4b8b3a8a9a78465614132301)] [] [(0x34,4,21,false,[1])]
    (by decide +kernel) ⟨d1152 lb,d1081 lb,trivial⟩

private theorem d773 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9b3bab49693868785614132301 :=
  node lb full 0x9b3bab49693868785614132301 0 [(0x4c,0xbcab,0x9c3cbc4a49693868785614132301),(0x9c,0,0x9c9b3bab49693868785614132301)] [] [(0x34,10,11,false,[3,10]),(0x39,20,20,false,[]),(0x3c,10,11,false,[3,10]),(0x49,26,26,false,[])]
    (by decide +kernel) ⟨d1144 lb,d1151 lb,trivial⟩

private theorem d772 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab49693868785614132301 :=
  node lb full 0x3c3bab49693868785614132301 0 [(0x4c,0xbcab,0x3a3cbc4a49693868785614132301)] [] [(0x9b,10,11,false,[3,10]),(0x9c,10,11,false,[3,10])]
    (by decide +kernel) ⟨d1143 lb,trivial⟩

private theorem d771 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343bab49693868785614132301 :=
  node lb full 0x343bab49693868785614132301 0 [(0x4c,0,0x4c343bab49693868785614132301)] [] [(0x3c,10,11,false,[3,10]),(0x49,10,11,false,[3,10]),(0x9b,10,11,false,[3,10])]
    (by decide +kernel) ⟨d1150 lb,trivial⟩

private theorem d770 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc4a49693868785614132301 :=
  node lb full 0xacbc4a49693868785614132301 0 [(0x39,0,0xacbc4a3949693868785614132301),(0x3a,0,0x3aacbc4a49693868785614132301),(0x3c,0,0x3cacbc4a49693868785614132301),(0x9c,0,0x9cacbc4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1136 lb,d1147 lb,d1148 lb,d1149 lb,trivial⟩

private theorem d769 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc4a49693868785614132301 :=
  node lb full 0x9cbc4a49693868785614132301 0 [(0x39,0x9c,0x3cbc4a3949693868785614132301),(0x3a,0,0x9cbc3a4a49693868785614132301),(0x9a,0,0x9a9cbc4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1135 lb,d1141 lb,d1146 lb,trivial⟩

private theorem d768 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cbc4a49693868785614132301 :=
  node lb full 0x3cbc4a49693868785614132301 0 [(0x39,0,0x3cbc4a3949693868785614132301),(0x3a,0,0x3a3cbc4a49693868785614132301),(0x9c,0,0x9c3cbc4a49693868785614132301),(0xac,0,0xac3cbc4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1135 lb,d1143 lb,d1144 lb,d1145 lb,trivial⟩

private theorem d767 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a4a49693868785614132301 :=
  node lb full 0xbc3a4a49693868785614132301 0 [(0x3c,0,0xbc3b3a4a49693868785614132301),(0x9a,0,0xbc9a3a4a49693868785614132301),(0x9c,0,0x9cbc3a4a49693868785614132301),(0xac,0,0xacbc3a4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1139 lb,d1140 lb,d1141 lb,d1142 lb,trivial⟩

private theorem d766 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a3a4a49693868785614132301 :=
  node lb full 0x9a3a4a49693868785614132301 0 [(0x3b,0,0x9a3b3a4a49693868785614132301),(0x3c,0xbc,0x9a3b3a4a49693868785614132301),(0xbc,0,0xbc9a3a4a49693868785614132301)] [] [(0x39,20,20,false,[]),(0x9b,20,21,true,[11]),(0x9c,20,21,true,[12])]
    (by decide +kernel) ⟨d1137 lb,d1137 lb,d1140 lb,trivial⟩

private theorem d765 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b3a4a49693868785614132301 :=
  node lb full 0x3b3a4a49693868785614132301 0 [(0x9a,0,0x9a3b3a4a49693868785614132301),(0x9b,0,0x9b3b3a4a49693868785614132301),(0xbc,0,0xbc3b3a4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1137 lb,d1138 lb,d1139 lb,trivial⟩

private theorem d764 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab3949693868785614132301 :=
  node lb full 0x3bab3949693868785614132301 0 [(0x4c,0xbcab,0x3cbc4a3949693868785614132301)] [] [(0x34,10,11,false,[3,10]),(0x3c,10,11,false,[3,10])]
    (by decide +kernel) ⟨d1135 lb,trivial⟩

private theorem d763 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4a3949693868785614132301 :=
  node lb full 0xbc4a3949693868785614132301 0 [(0x3a,0,0xbc3a4a3949693868785614132301),(0x3c,0,0x3cbc4a3949693868785614132301),(0xac,0,0xacbc4a3949693868785614132301)] [] []
    (by decide +kernel) ⟨d1134 lb,d1135 lb,d1136 lb,trivial⟩

private theorem d762 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab4a3949693868785614132301 :=
  node lb full 0xab4a3949693868785614132301 0 [(0x3c,0xbcab,0xbc4b3a3949693868785614132301)] [] []
    (by decide +kernel) ⟨d1131 lb,trivial⟩

private theorem d761 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a4a3949693868785614132301 :=
  node lb full 0x3a4a3949693868785614132301 0 [(0x3b,0,0x3b3a4a3949693868785614132301),(0x3c,0xbc,0x3b3a4a3949693868785614132301),(0xbc,0,0xbc3a4a3949693868785614132301)] [] []
    (by decide +kernel) ⟨d1133 lb,d1133 lb,d1134 lb,trivial⟩

private theorem d760 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a3949693868785614132301 :=
  node lb full 0xbc3a3949693868785614132301 0 [(0x4c,0,0xbc4b3a3949693868785614132301),(0xac,0,0xacbc3a3949693868785614132301)] [] [(0x4a,4,21,false,[1])]
    (by decide +kernel) ⟨d1131 lb,d1132 lb,trivial⟩

private theorem d759 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3a3949693868785614132301 :=
  node lb full 0xab3a3949693868785614132301 0 [(0x4c,0xbc,0xac4b3a3949693868785614132301)] [] []
    (by decide +kernel) ⟨d1130 lb,trivial⟩

private theorem d758 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4b3a3949693868785614132301 :=
  node lb full 0x4b3a3949693868785614132301 0 [(0xab,0,0xab4b3a3949693868785614132301),(0xac,0,0xac4b3a3949693868785614132301),(0xbc,0,0xbc4b3a3949693868785614132301)] [] []
    (by decide +kernel) ⟨d1129 lb,d1130 lb,d1131 lb,trivial⟩

private theorem d757 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc9a463868785614132301 :=
  node lb full 0x6cacbc9a463868785614132301 0 [(0x3a,0,0x6c3aacbc9a463868785614132301)] [] [(0x34,16,16,false,[]),(0x36,20,20,true,[6]),(0x46,25,25,false,[]),(0x4a,5,6,false,[4,5]),(0x6a,20,20,false,[])]
    (by decide +kernel) ⟨d1128 lb,trivial⟩

private theorem d756 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc9a463868785614132301 :=
  node lb full 0x3cacbc9a463868785614132301 0 [(0x3a,0,0xacbc3b3a9a463868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1126 lb,trivial⟩

private theorem d755 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3aacbc9a463868785614132301 :=
  node lb full 0x3aacbc9a463868785614132301 0 [(0x6a,0,0x6a3aacbc9a463868785614132301),(0x6c,0,0x6c3aacbc9a463868785614132301),(0xac,0,0xacbc3b3a9a463868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x4a,16,16,false,[])]
    (by decide +kernel) ⟨d1127 lb,d1128 lb,d1126 lb,trivial⟩

private theorem d754 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3a9a463868785614132301 :=
  node lb full 0xacbc3a9a463868785614132301 0 [(0x3a,0,0xacbc3b3a9a463868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1126 lb,trivial⟩

private theorem d753 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a3a9a463868785614132301 :=
  node lb full 0xbc6a3a9a463868785614132301 0 [(0x3c,0,0xbc6a3b3a9a463868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x46,16,16,false,[]),(0x4c,5,6,false,[4,5]),(0x6c,20,20,true,[12])]
    (by decide +kernel) ⟨d1123 lb,trivial⟩

private theorem d752 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b6a3a9a463868785614132301 :=
  node lb full 0x6b6a3a9a463868785614132301 0 [(0x3c,0xbc,0x6c6a3b3a9a463868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x3b,20,20,false,[]),(0x4b,16,16,false,[]),(0x4c,5,6,false,[4,5]),(0xbc,20,20,true,[12])]
    (by decide +kernel) ⟨d1122 lb,trivial⟩

private theorem d751 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3b3a9a463868785614132301 :=
  node lb full 0xbc3b3a9a463868785614132301 0 [(0x6a,0,0xbc6a3b3a9a463868785614132301),(0x6c,0,0x6cbc3b3a9a463868785614132301),(0xac,0,0xacbc3b3a9a463868785614132301)] [] []
    (by decide +kernel) ⟨d1123 lb,d1125 lb,d1126 lb,trivial⟩

private theorem d750 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b3b3a9a463868785614132301 :=
  node lb full 0x6b3b3a9a463868785614132301 0 [(0x6c,0,0x6c6b3b3a9a463868785614132301)] [] [(0x46,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1124 lb,trivial⟩

private theorem d749 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a3b3a9a463868785614132301 :=
  node lb full 0x6a3b3a9a463868785614132301 0 [(0x6c,0,0x6c6a3b3a9a463868785614132301),(0xbc,0,0xbc6a3b3a9a463868785614132301)] [] [(0x46,16,16,false,[]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5]),(0x6b,25,25,true,[11])]
    (by decide +kernel) ⟨d1122 lb,d1123 lb,trivial⟩

private theorem d748 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc4a6a393868785614132301 :=
  node lb full 0xacbc4a6a393868785614132301 0 [(0x4a,0x9b8a796857,0x6c4c8c3b3a8a9a78465614132301)] [] [(0x49,16,21,true,[9]),(0x9a,16,21,true,[10])]
    (by decide +kernel) ⟨d1073 lb,trivial⟩

private theorem d747 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a4a6a393868785614132301 :=
  node lb full 0xbc9a4a6a393868785614132301 0 [(0x4c,0,0xbc9a4b4a6a393868785614132301)] [] [(0x49,16,21,false,[]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d1120 lb,trivial⟩

private theorem d746 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9b9a4a6a393868785614132301 :=
  node lb full 0x9b9a4a6a393868785614132301 0 [(0x4c,0xbc,0x9c9a4b4a6a393868785614132301)] [] [(0x4b,16,21,false,[]),(0xbc,16,21,true,[12])]
    (by decide +kernel) ⟨d1119 lb,trivial⟩

private theorem d745 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4b4a6a393868785614132301 :=
  node lb full 0xbc4b4a6a393868785614132301 0 [(0x9a,0,0xbc9a4b4a6a393868785614132301),(0x9c,0,0x9cbc4b4a6a393868785614132301),(0xac,0x9b8a796857,0x6c4c8c3b3a8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d1120 lb,d1121 lb,d1073 lb,trivial⟩

private theorem d744 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a4b4a6a393868785614132301 :=
  node lb full 0x9a4b4a6a393868785614132301 0 [(0x9b,0,0x9b9a4b4a6a393868785614132301),(0x9c,0,0x9c9a4b4a6a393868785614132301),(0xbc,0,0xbc9a4b4a6a393868785614132301)] [] []
    (by decide +kernel) ⟨d1118 lb,d1119 lb,d1120 lb,trivial⟩

private theorem d743 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6bab6946393868785614132301 :=
  node lb full 0x6bab6946393868785614132301 0 [(0x6c,0,0x6c6bab6946393868785614132301),(0xbc,0,0xbc6bab6946393868785614132301)] [] [(0x46,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1116 lb,d1117 lb,trivial⟩

private theorem d742 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a6946393868785614132301 :=
  node lb full 0xbc6a6946393868785614132301 0 [(0xac,0,0xacbc6a6946393868785614132301)] [] [(0x4a,16,16,false,[]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1115 lb,trivial⟩

private theorem d741 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab6a6946393868785614132301 :=
  node lb full 0xab6a6946393868785614132301 0 [(0xbc,0xab9b8a79675712,0x8c48242b6b6a8a9a784656341201)] [] [(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d992 lb,trivial⟩

private theorem d740 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c6c6b8b8a9a78465614132301 :=
  node lb full 0x4c6c6b8b8a9a78465614132301 0 [(0x3a,0,0x4c6c6b8b3a8a9a78465614132301),(0x3c,0,0x3c4c6c6b8b8a9a78465614132301),(0xac,0,0xac4c6c6b8b8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d1082 lb,d1113 lb,d1114 lb,trivial⟩

private theorem d739 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c6c6b8b8a9a78465614132301 :=
  node lb full 0x3c6c6b8b8a9a78465614132301 0 [(0x34,0,0x343c6c6b8b8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d1112 lb,trivial⟩

private theorem d738 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b4b8b8a9a78465614132301 :=
  node lb full 0x6c6b4b8b8a9a78465614132301 0 [(0x3a,0,0x6c6b4b8b3a8a9a78465614132301),(0x3c,0,0x3c6c6b4b8b8a9a78465614132301),(0xac,0x3a291807,0x3c6c6b4b8b8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d1081 lb,d1111 lb,d1111 lb,trivial⟩

private theorem d737 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b4b8b8a9a78465614132301 :=
  node lb full 0x3c3b4b8b8a9a78465614132301 0 [(0x6a,0,0x3c3b4b8b6a8a9a78465614132301),(0x6c,0,0x6c3c3b4b8b8a9a78465614132301),(0xac,0,0xac3c3b4b8b8a9a78465614132301)] [] [(0x4c,16,16,false,[])]
    (by decide +kernel) ⟨d1105 lb,d1109 lb,d1110 lb,trivial⟩

private theorem d736 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c8cbc6a8a9a78465614132301 :=
  node lb full 0x3c8cbc6a8a9a78465614132301 0 [(0x36,0,0x366c8cbc3a8a9a78465614132301)] [] [(0x34,4,27,false,[1]),(0x38,16,16,false,[]),(0x46,23,23,false,[]),(0x48,7,8,false,[4,7]),(0x68,20,20,false,[])]
    (by decide +kernel) ⟨d1086 lb,trivial⟩

private theorem d735 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x686cbc6a8a9a78465614132301 :=
  node lb full 0x686cbc6a8a9a78465614132301 0 [(0x38,0,0x38686cbc6a8a9a78465614132301),(0x48,0,0x48686cbc6a8a9a78465614132301)] [] [(0x3c,7,25,false,[7]),(0x46,7,8,false,[4,7])]
    (by decide +kernel) ⟨d1107 lb,d1108 lb,trivial⟩

private theorem d734 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x466cbc6a8a9a78465614132301 :=
  node lb full 0x466cbc6a8a9a78465614132301 0 [(0x68,0,0x68466cbc6a8a9a78465614132301)] [] [(0x3c,7,25,false,[7]),(0x48,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1106 lb,trivial⟩

private theorem d733 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b4b8b6a8a9a78465614132301 :=
  node lb full 0x3b4b8b6a8a9a78465614132301 0 [(0x3c,0,0x3c3b4b8b6a8a9a78465614132301),(0x6c,0xbc,0x3c4c8c6b6a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x36,21,21,true,[6]),(0x46,23,23,false,[]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1105 lb,d1103 lb,trivial⟩

private theorem d732 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c8c6b6a8a9a78465614132301 :=
  node lb full 0x4c8c6b6a8a9a78465614132301 0 [(0x3b,0,0x4c8c3b6b6a8a9a78465614132301),(0x3c,0,0x3c4c8c6b6a8a9a78465614132301),(0xbc,0,0xbc4c8c6b6a8a9a78465614132301)] [] [(0x4b,23,23,false,[])]
    (by decide +kernel) ⟨d1102 lb,d1103 lb,d1104 lb,trivial⟩

private theorem d731 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c3b6b6a8a9a78465614132301 :=
  node lb full 0x8c3b6b6a8a9a78465614132301 0 [(0x3c,0,0x3c8c3b6b6a8a9a78465614132301),(0x4c,0,0x4c8c3b6b6a8a9a78465614132301)] [] [(0x34,4,23,false,[1])]
    (by decide +kernel) ⟨d1101 lb,d1102 lb,trivial⟩

private theorem d730 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b6b6a8a9a78465614132301 :=
  node lb full 0x3c3b6b6a8a9a78465614132301 0 [(0x48,0,0x3c3b6b6a488a9a78465614132301)] [] [(0x4c,16,18,true,[12]),(0x8c,16,18,false,[])]
    (by decide +kernel) ⟨d1090 lb,trivial⟩

private theorem d729 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac8cbc488a9a78465614132301 :=
  node lb full 0xac8cbc488a9a78465614132301 0 [(0x3a,0,0x3c8cbc483a8a9a78465614132301),(0x6a,0,0x6c8cbc6a488a9a78465614132301)] [] [(0x48,27,27,false,[]),(0x8a,23,23,false,[])]
    (by decide +kernel) ⟨d1079 lb,d1098 lb,trivial⟩

private theorem d728 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c8cbc488a9a78465614132301 :=
  node lb full 0x6c8cbc488a9a78465614132301 0 [(0x3a,0,0x6c8cbc483a8a9a78465614132301),(0x6a,0,0x6c8cbc6a488a9a78465614132301)] [] [(0x48,27,27,false,[]),(0x68,20,20,false,[])]
    (by decide +kernel) ⟨d1080 lb,d1098 lb,trivial⟩

private theorem d727 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c8cbc488a9a78465614132301 :=
  node lb full 0x3c8cbc488a9a78465614132301 0 [(0x3a,0,0x3c8cbc483a8a9a78465614132301),(0x6a,0,0x3c8cbc6a488a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x38,16,16,false,[]),(0x48,27,27,false,[])]
    (by decide +kernel) ⟨d1079 lb,d1096 lb,trivial⟩

private theorem d726 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b8b488a9a78465614132301 :=
  node lb full 0x3c3b8b488a9a78465614132301 0 [(0x6a,0,0x3c3b8b6a488a9a78465614132301),(0x6c,0,0x6c3c3b8b488a9a78465614132301),(0xac,0,0xac3c3b8b488a9a78465614132301)] [] [(0x4c,16,16,false,[])]
    (by decide +kernel) ⟨d1094 lb,d1099 lb,d1100 lb,trivial⟩

private theorem d725 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc6a488a9a78465614132301 :=
  node lb full 0x8cbc6a488a9a78465614132301 0 [(0x3c,0,0x3c8cbc6a488a9a78465614132301),(0x68,0,0x688cbc6a488a9a78465614132301),(0x6c,0,0x6c8cbc6a488a9a78465614132301)] [] [(0x48,27,27,true,[12])]
    (by decide +kernel) ⟨d1096 lb,d1097 lb,d1098 lb,trivial⟩

private theorem d724 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc6a488a9a78465614132301 :=
  node lb full 0x6cbc6a488a9a78465614132301 0 [(0x68,0,0x686cbc6a488a9a78465614132301)] [] [(0x3c,7,25,false,[7]),(0x46,27,27,true,[12]),(0x8c,7,25,false,[7])]
    (by decide +kernel) ⟨d1095 lb,trivial⟩

private theorem d723 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b8b6a488a9a78465614132301 :=
  node lb full 0x3b8b6a488a9a78465614132301 0 [(0x3c,0,0x3c3b8b6a488a9a78465614132301),(0x6c,0xbc,0x3c8c6b6a488a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x36,21,21,true,[6]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1094 lb,d1092 lb,trivial⟩

private theorem d722 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c6b6a488a9a78465614132301 :=
  node lb full 0x8c6b6a488a9a78465614132301 0 [(0x3b,0,0x8c3b6b6a488a9a78465614132301),(0x3c,0,0x3c8c6b6a488a9a78465614132301),(0xbc,0,0xbc8c6b6a488a9a78465614132301)] [] []
    (by decide +kernel) ⟨d1091 lb,d1092 lb,d1093 lb,trivial⟩

private theorem d721 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b6b6a488a9a78465614132301 :=
  node lb full 0x3b6b6a488a9a78465614132301 0 [(0x3c,0,0x3c3b6b6a488a9a78465614132301),(0x8c,0,0x8c3b6b6a488a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x38,20,23,true,[8]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1090 lb,d1091 lb,trivial⟩

private theorem d720 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc686a488a9a78465614132301 :=
  node lb full 0xbc686a488a9a78465614132301 0 [(0x6c,0,0x6cbc686a488a9a78465614132301)] [] [(0x38,21,11,false,[11]),(0x4c,5,6,false,[4,5]),(0x8c,21,11,false,[11])]
    (by decide +kernel) ⟨d1089 lb,trivial⟩

private theorem d719 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b686a488a9a78465614132301 :=
  node lb full 0x6b686a488a9a78465614132301 0 [(0x3b,0,0x3b6b686a488a9a78465614132301),(0xbc,0,0xbc6b686a488a9a78465614132301)] [] [(0x38,21,11,false,[6]),(0x4c,5,6,false,[4,5]),(0x8b,21,21,true,[11]),(0x8c,21,21,true,[12])]
    (by decide +kernel) ⟨d1087 lb,d1088 lb,trivial⟩

private theorem d718 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x38686a488a9a78465614132301 :=
  node lb full 0x38686a488a9a78465614132301 0 [] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3b,21,11,false,[3]),(0x3c,21,12,false,[3]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5]),(0x6b,21,11,false,[6]),(0x6c,21,12,false,[6]),(0xbc,21,11,false,[11])]
    (by decide +kernel) trivial

private theorem d717 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c8cbc3a8a9a78465614132301 :=
  node lb full 0x6c8cbc3a8a9a78465614132301 0 [(0x36,0,0x366c8cbc3a8a9a78465614132301)] [] [(0x34,4,23,false,[1]),(0x38,16,16,false,[]),(0x46,27,27,false,[]),(0x48,7,8,false,[4,7]),(0x68,20,20,false,[])]
    (by decide +kernel) ⟨d1086 lb,trivial⟩

private theorem d716 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3cbc3a8a9a78465614132301 :=
  node lb full 0x6c3cbc3a8a9a78465614132301 0 [(0x38,0,0x6c383cbc3a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x46,20,20,true,[6]),(0x48,5,6,false,[4,5]),(0x68,16,18,false,[])]
    (by decide +kernel) ⟨d1085 lb,trivial⟩

private theorem d715 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x383cbc3a8a9a78465614132301 :=
  node lb full 0x383cbc3a8a9a78465614132301 0 [(0x48,0,0x383cbc483a8a9a78465614132301),(0x68,0,0x68383cbc3a8a9a78465614132301),(0x6c,0,0x6c383cbc3a8a9a78465614132301)] [] [(0x34,7,8,false,[3,7])]
    (by decide +kernel) ⟨d1077 lb,d1084 lb,d1085 lb,trivial⟩

private theorem d714 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343cbc3a8a9a78465614132301 :=
  node lb full 0x343cbc3a8a9a78465614132301 0 [(0x48,0,0x48343cbc3a8a9a78465614132301)] [] [(0x38,5,6,false,[3,5]),(0x6c,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1083 lb,trivial⟩

private theorem d713 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b8b3a8a9a78465614132301 :=
  node lb full 0x6c6b8b3a8a9a78465614132301 0 [(0x4c,0,0x4c6c6b8b3a8a9a78465614132301)] [] [(0x34,4,23,false,[1]),(0x3c,23,23,true,[12])]
    (by decide +kernel) ⟨d1082 lb,trivial⟩

private theorem d712 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b4b8b3a8a9a78465614132301 :=
  node lb full 0x6b4b8b3a8a9a78465614132301 0 [(0x3c,0xbc,0x6c4c8c3b3a8a9a78465614132301),(0x6c,0,0x6c6b4b8b3a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5]),(0x36,21,21,true,[6]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1073 lb,d1081 lb,trivial⟩

private theorem d711 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc483a8a9a78465614132301 :=
  node lb full 0x8cbc483a8a9a78465614132301 0 [(0x38,0,0x388cbc483a8a9a78465614132301),(0x3c,0,0x3c8cbc483a8a9a78465614132301),(0x6c,0,0x6c8cbc483a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x48,27,27,true,[12])]
    (by decide +kernel) ⟨d1078 lb,d1079 lb,d1080 lb,trivial⟩

private theorem d710 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cbc483a8a9a78465614132301 :=
  node lb full 0x3cbc483a8a9a78465614132301 0 [(0x38,0,0x383cbc483a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5]),(0x6c,5,6,false,[4,5]),(0x8c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1077 lb,trivial⟩

private theorem d709 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b8b483a8a9a78465614132301 :=
  node lb full 0x6b8b483a8a9a78465614132301 0 [(0x3c,0xbc,0x6c8c483b3a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x36,21,21,true,[6]),(0x4c,5,6,false,[4,5]),(0x6c,20,21,true,[12])]
    (by decide +kernel) ⟨d1070 lb,trivial⟩

private theorem d708 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc38483a8a9a78465614132301 :=
  node lb full 0xbc38483a8a9a78465614132301 0 [(0x3c,0,0xbc3b38483a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x4c,5,6,false,[4,5]),(0x68,5,23,false,[5]),(0x8c,5,23,false,[5])]
    (by decide +kernel) ⟨d1076 lb,trivial⟩

private theorem d707 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b38483a8a9a78465614132301 :=
  node lb full 0x3b38483a8a9a78465614132301 0 [(0x6b,0,0x6b3b38483a8a9a78465614132301),(0xbc,0,0xbc3b38483a8a9a78465614132301)] [] [(0x4b,16,16,false,[]),(0x4c,5,6,false,[4,5]),(0x68,5,23,false,[5]),(0x8b,21,21,true,[6,11]),(0x8c,21,21,true,[6,12])]
    (by decide +kernel) ⟨d1075 lb,d1076 lb,trivial⟩

private theorem d706 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c8c3b3a8a9a78465614132301 :=
  node lb full 0x6c8c3b3a8a9a78465614132301 0 [(0x46,0,0x6c4c8c3b3a8a9a78465614132301)] [] [(0x4b,16,23,true,[11]),(0x6b,23,23,true,[11])]
    (by decide +kernel) ⟨d1073 lb,trivial⟩

private theorem d705 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c8c3b3a8a9a78465614132301 :=
  node lb full 0x4c8c3b3a8a9a78465614132301 0 [(0x6b,0,0x4c8c6b3b3a8a9a78465614132301),(0x6c,0,0x6c4c8c3b3a8a9a78465614132301),(0xbc,0,0xbc4c8c3b3a8a9a78465614132301)] [] [(0x4b,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1072 lb,d1073 lb,d1074 lb,trivial⟩

private theorem d704 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c6b3b3a8a9a78465614132301 :=
  node lb full 0x8c6b3b3a8a9a78465614132301 0 [(0x4c,0,0x4c8c6b3b3a8a9a78465614132301)] [] [(0x46,16,23,false,[]),(0x6c,23,23,true,[12])]
    (by decide +kernel) ⟨d1072 lb,trivial⟩

private theorem d703 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b3b3a8a9a78465614132301 :=
  node lb full 0x6c6b3b3a8a9a78465614132301 0 [(0x48,0,0x6c6b483b3a8a9a78465614132301)] [] [(0x4c,20,20,true,[12]),(0x8c,23,23,true,[12])]
    (by decide +kernel) ⟨d1068 lb,trivial⟩

private theorem d702 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c483b3a8a9a78465614132301 :=
  node lb full 0x8c483b3a8a9a78465614132301 0 [(0x6b,0,0x8c6b483b3a8a9a78465614132301),(0x6c,0,0x6c8c483b3a8a9a78465614132301),(0xbc,0,0xbc8c483b3a8a9a78465614132301)] [] [(0x4b,16,16,false,[])]
    (by decide +kernel) ⟨d1069 lb,d1070 lb,d1071 lb,trivial⟩

private theorem d701 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b483b3a8a9a78465614132301 :=
  node lb full 0x6b483b3a8a9a78465614132301 0 [(0x6c,0,0x6c6b483b3a8a9a78465614132301),(0x8c,0,0x8c6b483b3a8a9a78465614132301)] [] [(0x46,16,16,false,[]),(0x4c,5,6,false,[4,5]),(0x68,21,21,true,[8])]
    (by decide +kernel) ⟨d1068 lb,d1069 lb,trivial⟩

private theorem d700 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7c9c9bab8947465614132301 :=
  node lb full 0xbc7c9c9bab8947465614132301 0 [(0x3b,0,0x3c7c9c3b9bab8947465614132301),(0x6b,0,0x6c7c9c6b9bab8947465614132301)] [] [(0x7b,24,24,false,[])]
    (by decide +kernel) ⟨d1056 lb,d1063 lb,trivial⟩

private theorem d699 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c7c9c9bab8947465614132301 :=
  node lb full 0x6c7c9c9bab8947465614132301 0 [(0x3b,0,0x6c7c9c3b9bab8947465614132301),(0x6b,0,0x6c7c9c6b9bab8947465614132301)] [] [(0x67,20,20,false,[])]
    (by decide +kernel) ⟨d1057 lb,d1063 lb,trivial⟩

private theorem d698 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c7c9c9bab8947465614132301 :=
  node lb full 0x3c7c9c9bab8947465614132301 0 [(0x3b,0,0x3c7c9c3b9bab8947465614132301),(0x6b,0,0x3c7c9c6b9bab8947465614132301)] [] [(0x37,16,16,false,[])]
    (by decide +kernel) ⟨d1056 lb,d1062 lb,trivial⟩

private theorem d697 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x676c9c9bab8947465614132301 :=
  node lb full 0x676c9c9bab8947465614132301 0 [(0x37,0,0x37676c9c9bab8947465614132301),(0x3b,0,0x676c9c3b9bab8947465614132301),(0x7b,0,0x7b676c9c9bab8947465614132301)] [] []
    (by decide +kernel) ⟨d1066 lb,d1055 lb,d1067 lb,trivial⟩

private theorem d696 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c39799bab8947465614132301 :=
  node lb full 0x3c39799bab8947465614132301 0 [(0x6b,0,0x3c39796b9bab8947465614132301),(0x6c,0,0x6c3c39799bab8947465614132301),(0xbc,0,0xbc3c39799bab8947465614132301)] [] [(0x7c,16,16,false,[])]
    (by decide +kernel) ⟨d1061 lb,d1064 lb,d1065 lb,trivial⟩

private theorem d695 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c9c6b9bab8947465614132301 :=
  node lb full 0x7c9c6b9bab8947465614132301 0 [(0x3c,0,0x3c7c9c6b9bab8947465614132301),(0x6c,0,0x6c7c9c6b9bab8947465614132301)] [] [(0x67,7,24,false,[4])]
    (by decide +kernel) ⟨d1062 lb,d1063 lb,trivial⟩

private theorem d694 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39796b9bab8947465614132301 :=
  node lb full 0x39796b9bab8947465614132301 0 [(0x3c,0,0x3c39796b9bab8947465614132301),(0x6c,0,0x39796c6b9bab8947465614132301)] [] [(0x36,21,21,true,[6]),(0x37,16,16,false,[]),(0x67,20,20,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d1061 lb,d1059 lb,trivial⟩

private theorem d693 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x796c6b9bab8947465614132301 :=
  node lb full 0x796c6b9bab8947465614132301 0 [(0x39,0,0x39796c6b9bab8947465614132301),(0x3c,0,0x793c6c6b9bab8947465614132301),(0x9c,0,0x9c796c6b9bab8947465614132301)] [] [(0x7c,20,20,false,[])]
    (by decide +kernel) ⟨d1059 lb,d1058 lb,d1060 lb,trivial⟩

private theorem d692 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c6c6b9bab8947465614132301 :=
  node lb full 0x3c6c6b9bab8947465614132301 0 [(0x79,0,0x793c6c6b9bab8947465614132301)] [] [(0x37,16,18,true,[7]),(0x39,16,18,false,[])]
    (by decide +kernel) ⟨d1058 lb,trivial⟩

private theorem d691 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c9c3b9bab8947465614132301 :=
  node lb full 0x7c9c3b9bab8947465614132301 0 [(0x3c,0,0x3c7c9c3b9bab8947465614132301),(0x6c,0,0x6c7c9c3b9bab8947465614132301)] [] [(0x37,16,12,false,[9])]
    (by decide +kernel) ⟨d1056 lb,d1057 lb,trivial⟩

private theorem d690 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c9c3b9bab8947465614132301 :=
  node lb full 0x6c9c3b9bab8947465614132301 0 [(0x37,0,0x6c9c373b9bab8947465614132301),(0x67,0,0x676c9c3b9bab8947465614132301)] [] [(0x36,16,12,false,[9])]
    (by decide +kernel) ⟨d1051 lb,d1055 lb,trivial⟩

private theorem d689 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x69793b9bab8947465614132301 :=
  node lb full 0x69793b9bab8947465614132301 0 [(0x3c,0,0x69793c3b9bab8947465614132301)] [] [(0x36,21,21,true,[6]),(0x37,16,16,false,[]),(0x67,20,20,false,[]),(0x6c,20,21,true,[12]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d1053 lb,trivial⟩

private theorem d688 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x793c3b9bab8947465614132301 :=
  node lb full 0x793c3b9bab8947465614132301 0 [(0x69,0,0x69793c3b9bab8947465614132301),(0x6c,0,0x796c3c3b9bab8947465614132301),(0x9c,0,0x9c793c3b9bab8947465614132301)] [] [(0x7c,16,16,false,[])]
    (by decide +kernel) ⟨d1053 lb,d1052 lb,d1054 lb,trivial⟩

private theorem d687 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c3c3b9bab8947465614132301 :=
  node lb full 0x6c3c3b9bab8947465614132301 0 [(0x79,0,0x796c3c3b9bab8947465614132301)] [] [(0x67,20,20,true,[7]),(0x69,16,18,false,[])]
    (by decide +kernel) ⟨d1052 lb,trivial⟩

private theorem d686 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c373b9bab8947465614132301 :=
  node lb full 0x9c373b9bab8947465614132301 0 [(0x3c,0,0x9c39373b9bab8947465614132301),(0x6c,0,0x6c9c373b9bab8947465614132301)] [] [(0x67,0,18,false,[0]),(0x7c,0,18,false,[0])]
    (by decide +kernel) ⟨d1049 lb,d1051 lb,trivial⟩

private theorem d685 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c373b9bab8947465614132301 :=
  node lb full 0x3c373b9bab8947465614132301 0 [(0x9c,0,0x9c3c373b9bab8947465614132301)] [] [(0x67,0,18,false,[0])]
    (by decide +kernel) ⟨d1050 lb,trivial⟩

private theorem d684 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39373b9bab8947465614132301 :=
  node lb full 0x39373b9bab8947465614132301 0 [(0x69,0,0x6939373b9bab8947465614132301),(0x9c,0,0x9c39373b9bab8947465614132301)] [] [(0x3c,8,9,false,[3,8]),(0x67,0,18,false,[0])]
    (by decide +kernel) ⟨d1048 lb,d1049 lb,trivial⟩

private theorem d683 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b7bab798947465614132301 :=
  node lb full 0x6c6b7bab798947465614132301 0 [(0x39,0,0x6c6b7bab39798947465614132301),(0x3c,0,0x3c6c6b7bab798947465614132301),(0x9c,0,0x9c6c6b7bab798947465614132301)] [] [(0x7c,20,20,false,[])]
    (by decide +kernel) ⟨d1035 lb,d1046 lb,d1047 lb,trivial⟩

private theorem d682 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b7bab798947465614132301 :=
  node lb full 0x3c3b7bab798947465614132301 0 [(0x69,0,0x3c3b7bab69798947465614132301),(0x6c,0,0x6c3c3b7bab798947465614132301),(0x9c,0,0x9c3c3b7bab798947465614132301)] [] [(0x7c,16,16,false,[])]
    (by decide +kernel) ⟨d1039 lb,d1044 lb,d1045 lb,trivial⟩

private theorem d681 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cacbc7a798947465614132301 :=
  node lb full 0x9cacbc7a798947465614132301 0 [(0x39,0,0x3cacbc7a39798947465614132301),(0x69,0,0x6cacbc7a69798947465614132301)] [] [(0x9a,23,23,false,[])]
    (by decide +kernel) ⟨d1030 lb,d1038 lb,trivial⟩

private theorem d680 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc7a798947465614132301 :=
  node lb full 0x6cacbc7a798947465614132301 0 [(0x39,0,0x6cacbc7a39798947465614132301),(0x69,0,0x6cacbc7a69798947465614132301)] [] [(0x6a,20,20,false,[])]
    (by decide +kernel) ⟨d1031 lb,d1038 lb,trivial⟩

private theorem d679 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc7a798947465614132301 :=
  node lb full 0x3cacbc7a798947465614132301 0 [(0x39,0,0x3cacbc7a39798947465614132301),(0x69,0,0x3cacbc7a69798947465614132301)] [] [(0x3a,16,16,false,[])]
    (by decide +kernel) ⟨d1030 lb,d1037 lb,trivial⟩

private theorem d678 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6bab7a798947465614132301 :=
  node lb full 0x6c6bab7a798947465614132301 0 [(0x39,0,0x6c6bab7a39798947465614132301),(0x3c,0,0x3c6c6bab7a798947465614132301),(0x9c,0,0x9c6c6bab7a798947465614132301)] [] []
    (by decide +kernel) ⟨d1028 lb,d1042 lb,d1043 lb,trivial⟩

private theorem d677 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab7a798947465614132301 :=
  node lb full 0x3c3bab7a798947465614132301 0 [(0x69,0,0x3c3bab7a69798947465614132301),(0x6c,0,0x6c3c3bab7a798947465614132301),(0x9c,0,0x9c3c3bab7a798947465614132301)] [] []
    (by decide +kernel) ⟨d1036 lb,d1040 lb,d1041 lb,trivial⟩

private theorem d676 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b7bab69798947465614132301 :=
  node lb full 0x3b7bab69798947465614132301 0 [(0x3c,0,0x3c3b7bab69798947465614132301)] [] [(0x36,21,21,true,[6]),(0x37,16,16,false,[]),(0x67,20,20,false,[]),(0x6c,20,21,true,[12]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d1039 lb,trivial⟩

private theorem d675 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7a69798947465614132301 :=
  node lb full 0xacbc7a69798947465614132301 0 [(0x3c,0,0x3cacbc7a69798947465614132301),(0x6c,0,0x6cacbc7a69798947465614132301)] [] [(0x6a,20,21,true,[10])]
    (by decide +kernel) ⟨d1037 lb,d1038 lb,trivial⟩

private theorem d674 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab7a69798947465614132301 :=
  node lb full 0x3bab7a69798947465614132301 0 [(0x3c,0,0x3c3bab7a69798947465614132301)] [] [(0x36,21,21,true,[6]),(0x6c,20,21,true,[12])]
    (by decide +kernel) ⟨d1036 lb,trivial⟩

private theorem d673 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b7bab39798947465614132301 :=
  node lb full 0x6b7bab39798947465614132301 0 [(0x3c,0xbcab,0x6c7cbc3a39798947465614132301),(0x6c,0,0x6c6b7bab39798947465614132301)] [] [(0x36,21,21,true,[6]),(0x37,16,16,false,[]),(0x67,20,20,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d1026 lb,d1035 lb,trivial⟩

private theorem d672 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab39798947465614132301 :=
  node lb full 0x3c3bab39798947465614132301 0 [(0x6c,0,0x6c3c3bab39798947465614132301),(0x7c,0,0x7c373bab39798947465614132301)] [] [(0x6b,0,18,false,[0])]
    (by decide +kernel) ⟨d1034 lb,d1033 lb,trivial⟩

private theorem d671 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x373bab39798947465614132301 :=
  node lb full 0x373bab39798947465614132301 0 [(0x67,0,0x67373bab39798947465614132301),(0x7c,0,0x7c373bab39798947465614132301)] [] [(0x3c,8,9,false,[3,8]),(0x6b,0,18,false,[0])]
    (by decide +kernel) ⟨d1032 lb,d1033 lb,trivial⟩

private theorem d670 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7a39798947465614132301 :=
  node lb full 0xacbc7a39798947465614132301 0 [(0x3c,0,0x3cacbc7a39798947465614132301),(0x6c,0,0x6cacbc7a39798947465614132301)] [] [(0x3a,16,10,false,[7])]
    (by decide +kernel) ⟨d1030 lb,d1031 lb,trivial⟩

private theorem d669 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cbc7a39798947465614132301 :=
  node lb full 0x3cbc7a39798947465614132301 0 [(0x3a,0,0x3a3cbc7a39798947465614132301)] [] [(0x6c,0,18,false,[0]),(0xac,0,18,false,[0])]
    (by decide +kernel) ⟨d1029 lb,trivial⟩

private theorem d668 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6bab7a39798947465614132301 :=
  node lb full 0x6bab7a39798947465614132301 0 [(0x3c,0xbcab,0x6cbc7b3a39798947465614132301),(0x6c,0,0x6c6bab7a39798947465614132301)] [] [(0x36,21,21,true,[6])]
    (by decide +kernel) ⟨d1024 lb,d1028 lb,trivial⟩

private theorem d667 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7cbc3a39798947465614132301 :=
  node lb full 0x7cbc3a39798947465614132301 0 [(0x6a,0,0x7cbc6a3a39798947465614132301),(0x6c,0,0x6c7cbc3a39798947465614132301),(0xac,0,0xac7cbc3a39798947465614132301)] [] [(0x7a,16,16,false,[])]
    (by decide +kernel) ⟨d1023 lb,d1026 lb,d1027 lb,trivial⟩

private theorem d666 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7b3a39798947465614132301 :=
  node lb full 0xbc7b3a39798947465614132301 0 [(0x6a,0,0xbc7b6a3a39798947465614132301),(0x6c,0,0x6cbc7b3a39798947465614132301),(0xac,0,0xacbc7b3a39798947465614132301)] [] []
    (by decide +kernel) ⟨d1022 lb,d1024 lb,d1025 lb,trivial⟩

private theorem d665 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a3a39798947465614132301 :=
  node lb full 0xbc6a3a39798947465614132301 0 [(0x7c,0,0x7cbc6a3a39798947465614132301)] [] [(0x67,16,18,false,[]),(0x6c,16,18,true,[12])]
    (by decide +kernel) ⟨d1023 lb,trivial⟩

private theorem d664 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7b6a3a39798947465614132301 :=
  node lb full 0x7b6a3a39798947465614132301 0 [(0x6c,0xbc,0x7c6b6a3a39798947465614132301),(0xbc,0,0xbc7b6a3a39798947465614132301)] [] [(0x6b,21,21,true,[11])]
    (by decide +kernel) ⟨d1021 lb,d1022 lb,trivial⟩

private theorem d663 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b6a3a39798947465614132301 :=
  node lb full 0x6b6a3a39798947465614132301 0 [(0x7c,0,0x7c6b6a3a39798947465614132301)] [] [(0x7b,21,21,true,[11]),(0xbc,16,18,true,[12])]
    (by decide +kernel) ⟨d1021 lb,trivial⟩

private theorem d662 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b7bab597989674514132301 :=
  node lb full 0x3c3b7bab597989674514132301 0 [] [] [(0x57,20,20,false,[]),(0x5c,16,26,true,[12]),(0x7c,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d661 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c5c5bab597989674514132301 :=
  node lb full 0x7c5c5bab597989674514132301 0 [(0x3b,0,0x7c5c3b5bab597989674514132301),(0x3c,0,0x3c7c5c5bab597989674514132301)] [] []
    (by decide +kernel) ⟨d1017 lb,d1020 lb,trivial⟩

private theorem d660 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c575bab597989674514132301 :=
  node lb full 0x7c575bab597989674514132301 0 [(0x3b,0,0x7c573b5bab597989674514132301),(0x3c,0,0x3c7c575bab597989674514132301)] [] []
    (by decide +kernel) ⟨d1016 lb,d1019 lb,trivial⟩

private theorem d659 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x37575bab597989674514132301 :=
  node lb full 0x37575bab597989674514132301 0 [(0x3c,0,0x3c37575bab597989674514132301)] [] [(0x35,16,16,false,[]),(0x5c,6,7,false,[5,6])]
    (by decide +kernel) ⟨d1018 lb,trivial⟩

private theorem d658 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c3b5bab597989674514132301 :=
  node lb full 0x5c3b5bab597989674514132301 0 [(0x7c,0,0x7c5c3b5bab597989674514132301)] [] [(0x37,16,18,false,[]),(0x3c,16,12,false,[5])]
    (by decide +kernel) ⟨d1017 lb,trivial⟩

private theorem d657 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x573b5bab597989674514132301 :=
  node lb full 0x573b5bab597989674514132301 0 [(0x3c,0,0x573c3b5bab597989674514132301),(0x7c,0,0x7c573b5bab597989674514132301)] [] [(0x35,16,16,false,[]),(0x37,22,22,true,[7]),(0x5c,6,7,false,[5,6])]
    (by decide +kernel) ⟨d1015 lb,d1016 lb,trivial⟩

private theorem d656 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b5bab597989674514132301 :=
  node lb full 0x3c3b5bab597989674514132301 0 [(0x57,0,0x573c3b5bab597989674514132301)] [] [(0x5c,16,16,false,[]),(0x7c,16,18,false,[])]
    (by decide +kernel) ⟨d1015 lb,trivial⟩

private theorem d655 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc7a597989674514132301 :=
  node lb full 0x3cacbc7a597989674514132301 0 [(0x35,0,0x355cacbc7a397989674514132301)] [] [(0x3a,16,16,false,[]),(0x5a,20,10,false,[7])]
    (by decide +kernel) ⟨d1004 lb,trivial⟩

private theorem d654 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a5cbc7a597989674514132301 :=
  node lb full 0x5a5cbc7a597989674514132301 0 [(0x3a,0,0x3a5a5cbc7a597989674514132301),(0x3c,0,0x5a3c5cbc7a597989674514132301)] [] []
    (by decide +kernel) ⟨d1014 lb,d1013 lb,trivial⟩

private theorem d653 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c5cbc7a597989674514132301 :=
  node lb full 0x3c5cbc7a597989674514132301 0 [(0x3a,0,0x3a3c5cbc7a597989674514132301),(0x5a,0,0x5a3c5cbc7a597989674514132301)] [] [(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d1012 lb,d1013 lb,trivial⟩

private theorem d652 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c7cbc5a597989674514132301 :=
  node lb full 0x3c7cbc5a597989674514132301 0 [] [] [(0x37,16,16,false,[]),(0x3a,20,22,true,[10]),(0x7a,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d651 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cbc7b5a597989674514132301 :=
  node lb full 0x3cbc7b5a597989674514132301 0 [] [] [(0x3a,20,22,true,[10])]
    (by decide +kernel) trivial

private theorem d650 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b7bab397989674514132301 :=
  node lb full 0x5c5b7bab397989674514132301 0 [] [] [(0x37,16,16,false,[]),(0x3c,20,26,true,[12]),(0x7c,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d649 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x355b7bab397989674514132301 :=
  node lb full 0x355b7bab397989674514132301 0 [(0x3c,0,0x3c355b7bab397989674514132301)] [] [(0x37,16,18,false,[]),(0x57,16,16,false,[]),(0x5c,16,22,true,[12]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d1011 lb,trivial⟩

private theorem d648 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b3bab397989674514132301 :=
  node lb full 0x5c5b3bab397989674514132301 0 [(0x37,0,0x5c5b373bab397989674514132301)] [] [(0x3c,20,20,false,[]),(0x7c,16,18,false,[])]
    (by decide +kernel) ⟨d1006 lb,trivial⟩

private theorem d647 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c3c3bab397989674514132301 :=
  node lb full 0x7c3c3bab397989674514132301 0 [(0x5b,0,0x7c5b3c3bab397989674514132301),(0x5c,0,0x5c7c3c3bab397989674514132301)] [] []
    (by decide +kernel) ⟨d1009 lb,d1010 lb,trivial⟩

private theorem d646 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b3c3bab397989674514132301 :=
  node lb full 0x5b3c3bab397989674514132301 0 [(0x7c,0,0x7c5b3c3bab397989674514132301)] [] [(0x57,16,18,false,[]),(0x5c,20,12,false,[3])]
    (by decide +kernel) ⟨d1009 lb,trivial⟩

private theorem d645 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c373bab397989674514132301 :=
  node lb full 0x7c373bab397989674514132301 0 [(0x5b,0,0x7c5b373bab397989674514132301),(0x5c,0,0x5c7c373bab397989674514132301)] [] []
    (by decide +kernel) ⟨d1007 lb,d1008 lb,trivial⟩

private theorem d644 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b373bab397989674514132301 :=
  node lb full 0x5b373bab397989674514132301 0 [(0x5c,0,0x5c5b373bab397989674514132301),(0x7c,0,0x7c5b373bab397989674514132301)] [] [(0x35,20,20,false,[]),(0x3c,6,7,false,[3,6]),(0x57,22,22,true,[7])]
    (by decide +kernel) ⟨d1006 lb,d1007 lb,trivial⟩

private theorem d643 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x57373bab397989674514132301 :=
  node lb full 0x57373bab397989674514132301 0 [(0x5c,0,0x5c57373bab397989674514132301)] [] [(0x35,20,20,false,[]),(0x3c,6,7,false,[3,6])]
    (by decide +kernel) ⟨d1005 lb,trivial⟩

private theorem d642 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5cacbc7a397989674514132301 :=
  node lb full 0x5cacbc7a397989674514132301 0 [(0x35,0,0x355cacbc7a397989674514132301)] [] [(0x3a,16,10,false,[7]),(0x5a,20,20,false,[])]
    (by decide +kernel) ⟨d1004 lb,trivial⟩

private theorem d641 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c3cbc7a397989674514132301 :=
  node lb full 0x5c3cbc7a397989674514132301 0 [(0x3a,0,0x5c3a3cbc7a397989674514132301),(0x5a,0,0x5a5c3cbc7a397989674514132301)] [] [(0x35,20,20,false,[])]
    (by decide +kernel) ⟨d1002 lb,d1003 lb,trivial⟩

private theorem d640 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a3cbc7a397989674514132301 :=
  node lb full 0x3a3cbc7a397989674514132301 0 [(0x5a,0,0x5a3a3cbc7a397989674514132301),(0x5c,0,0x5c3a3cbc7a397989674514132301)] [] []
    (by decide +kernel) ⟨d1001 lb,d1002 lb,trivial⟩

private theorem d639 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab7a397989674514132301 :=
  node lb full 0x5c5bab7a397989674514132301 0 [] [] [(0x3c,20,26,true,[12])]
    (by decide +kernel) trivial

private theorem d638 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x355bab7a397989674514132301 :=
  node lb full 0x355bab7a397989674514132301 0 [(0x3c,0,0x3c355bab7a397989674514132301)] [] [(0x5c,16,22,true,[12])]
    (by decide +kernel) ⟨d1000 lb,trivial⟩

private theorem d637 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c7cbc3a397989674514132301 :=
  node lb full 0x5c7cbc3a397989674514132301 0 [] [] [(0x57,20,20,false,[]),(0x5a,16,22,true,[10]),(0x7a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d636 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5cbc7b3a397989674514132301 :=
  node lb full 0x5cbc7b3a397989674514132301 0 [] [] [(0x5a,16,22,true,[10])]
    (by decide +kernel) trivial

private theorem d635 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x68466cbc6a8a9a784656341201 :=
  node lb full 0x68466cbc6a8a9a784656341201 0 [(0x28,0,0x2868466cbc6a8a9a784656341201),(0x2c,0,0x68462c6cbc6a8a9a784656341201),(0x8c,0,0x8c68466cbc6a8a9a784656341201)] [] [(0x46,3,4,false,[3,4])]
    (by decide +kernel) ⟨d998 lb,d997 lb,d999 lb,trivial⟩

private theorem d634 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x462c6cbc6a8a9a784656341201 :=
  node lb full 0x462c6cbc6a8a9a784656341201 0 [(0x26,0,0x26462c6cbc6a8a9a784656341201),(0x28,0x68594637,0x68242c6cbc6a8a9a784656341201),(0x68,0,0x68462c6cbc6a8a9a784656341201)] [] [(0x24,16,16,false,[]),(0x48,3,4,false,[3,4])]
    (by decide +kernel) ⟨d996 lb,d995 lb,d997 lb,trivial⟩

private theorem d633 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x242c6cbc6a8a9a784656341201 :=
  node lb full 0x242c6cbc6a8a9a784656341201 0 [(0x68,0,0x68242c6cbc6a8a9a784656341201)] [] [(0x26,3,4,false,[2,3]),(0x28,3,4,false,[2,3]),(0x46,16,16,false,[]),(0x48,16,16,true,[8])]
    (by decide +kernel) ⟨d995 lb,trivial⟩

private theorem d632 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c2c2b6b6a8a9a784656341201 :=
  node lb full 0x4c2c2b6b6a8a9a784656341201 0 [(0x8c,0,0x8c4c2c2b6b6a8a9a784656341201)] [] [(0x48,3,4,false,[3,4])]
    (by decide +kernel) ⟨d994 lb,trivial⟩

private theorem d631 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4c242b6b6a8a9a784656341201 :=
  node lb full 0x4c242b6b6a8a9a784656341201 0 [(0x8c,0,0x8c4c242b6b6a8a9a784656341201)] [] [(0x28,3,4,false,[2,3])]
    (by decide +kernel) ⟨d993 lb,trivial⟩

private theorem d630 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x48242b6b6a8a9a784656341201 :=
  node lb full 0x48242b6b6a8a9a784656341201 0 [(0x8c,0,0x8c48242b6b6a8a9a784656341201)] [] [(0x24,3,4,false,[2,3]),(0x2c,3,4,false,[2,3]),(0x4c,7,8,false,[4,7])]
    (by decide +kernel) ⟨d992 lb,trivial⟩

private theorem d629 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c2c2b8b488a9a784656341201 :=
  node lb full 0x6c2c2b8b488a9a784656341201 0 [(0x6a,0,0x6c2c2b8b6a488a9a784656341201)] [] [(0x46,16,16,false,[])]
    (by decide +kernel) ⟨d987 lb,trivial⟩

private theorem d628 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c8cbc6a488a9a784656341201 :=
  node lb full 0x6c8cbc6a488a9a784656341201 0 [(0x68,0,0x8c6cbc686a488a9a784656341201)] [] [(0x48,27,27,false,[])]
    (by decide +kernel) ⟨d981 lb,trivial⟩

private theorem d627 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x688cbc6a488a9a784656341201 :=
  node lb full 0x688cbc6a488a9a784656341201 0 [(0x28,0,0x28688cbc6a488a9a784656341201),(0x2c,0,0x682c8cbc6a488a9a784656341201),(0x8c,0,0x8c6cbc686a488a9a784656341201)] [] [(0x46,27,27,true,[12])]
    (by decide +kernel) ⟨d991 lb,d990 lb,d981 lb,trivial⟩

private theorem d626 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c8cbc6a488a9a784656341201 :=
  node lb full 0x2c8cbc6a488a9a784656341201 0 [(0x68,0,0x682c8cbc6a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x26,16,16,true,[6]),(0x28,16,16,false,[]),(0x48,27,27,false,[])]
    (by decide +kernel) ⟨d990 lb,trivial⟩

private theorem d625 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c6cbc6a488a9a784656341201 :=
  node lb full 0x8c6cbc6a488a9a784656341201 0 [(0x68,0,0x8c6cbc686a488a9a784656341201)] [] [(0x46,27,27,false,[])]
    (by decide +kernel) ⟨d981 lb,trivial⟩

private theorem d624 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x686cbc6a488a9a784656341201 :=
  node lb full 0x686cbc6a488a9a784656341201 0 [(0x28,0,0x28686cbc6a488a9a784656341201),(0x2c,0,0x682c6cbc6a488a9a784656341201),(0x8c,0,0x8c6cbc686a488a9a784656341201)] [] [(0x46,27,27,true,[12])]
    (by decide +kernel) ⟨d989 lb,d988 lb,d981 lb,trivial⟩

private theorem d623 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c6cbc6a488a9a784656341201 :=
  node lb full 0x2c6cbc6a488a9a784656341201 0 [(0x68,0,0x682c6cbc6a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x28,16,16,true,[8]),(0x46,27,27,false,[])]
    (by decide +kernel) ⟨d988 lb,trivial⟩

private theorem d622 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c2b8b6a488a9a784656341201 :=
  node lb full 0x2c2b8b6a488a9a784656341201 0 [(0x6c,0,0x6c2c2b8b6a488a9a784656341201)] [] [(0x4c,16,16,false,[])]
    (by decide +kernel) ⟨d987 lb,trivial⟩

private theorem d621 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x262b8b6a488a9a784656341201 :=
  node lb full 0x262b8b6a488a9a784656341201 0 [(0x2c,0,0x2c262b8b6a488a9a784656341201),(0x6c,0,0x8c282b6b6a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d986 lb,d983 lb,trivial⟩

private theorem d620 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8c6b6a488a9a784656341201 :=
  node lb full 0xbc8c6b6a488a9a784656341201 0 [(0x2b,0,0x2c8c2b6b6a488a9a784656341201)] [] []
    (by decide +kernel) ⟨d985 lb,trivial⟩

private theorem d619 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c8c6b6a488a9a784656341201 :=
  node lb full 0x2c8c6b6a488a9a784656341201 0 [(0x2b,0,0x2c8c2b6b6a488a9a784656341201)] [] [(0x24,16,16,false,[])]
    (by decide +kernel) ⟨d985 lb,trivial⟩

private theorem d618 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c2b6b6a488a9a784656341201 :=
  node lb full 0x8c2b6b6a488a9a784656341201 0 [(0x2c,0,0x2c8c2b6b6a488a9a784656341201)] [] [(0x24,16,16,false,[])]
    (by decide +kernel) ⟨d985 lb,trivial⟩

private theorem d617 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c2b6b6a488a9a784656341201 :=
  node lb full 0x2c2b6b6a488a9a784656341201 0 [(0x8c,0,0x8c2c2b6b6a488a9a784656341201)] [] [(0x4c,16,16,false,[])]
    (by decide +kernel) ⟨d984 lb,trivial⟩

private theorem d616 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x282b6b6a488a9a784656341201 :=
  node lb full 0x282b6b6a488a9a784656341201 0 [(0x2c,0,0x2c282b6b6a488a9a784656341201),(0x8c,0,0x8c282b6b6a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d982 lb,d983 lb,trivial⟩

private theorem d615 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc686a488a9a784656341201 :=
  node lb full 0x8cbc686a488a9a784656341201 0 [(0x68,0,0x8c6cbc686a488a9a784656341201)] [] [(0x48,3,4,false,[3,4])]
    (by decide +kernel) ⟨d981 lb,trivial⟩

private theorem d614 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc686a488a9a784656341201 :=
  node lb full 0x6cbc686a488a9a784656341201 0 [(0x28,0,0x6cbc28686a488a9a784656341201),(0x2c,0,0x2c6cbc686a488a9a784656341201),(0x8c,0,0x8c6cbc686a488a9a784656341201)] [] [(0x46,27,27,true,[12])]
    (by decide +kernel) ⟨d976 lb,d980 lb,d981 lb,trivial⟩

private theorem d613 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6b686a488a9a784656341201 :=
  node lb full 0xbc6b686a488a9a784656341201 0 [(0x28,0,0xbc6b28686a488a9a784656341201),(0x2c,0,0x2cbc6b686a488a9a784656341201),(0x8c,0,0x8cbc6b686a488a9a784656341201)] [] []
    (by decide +kernel) ⟨d975 lb,d978 lb,d979 lb,trivial⟩

private theorem d612 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2b6b686a488a9a784656341201 :=
  node lb full 0x2b6b686a488a9a784656341201 0 [(0x2c,0,0x2c2b6b686a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x28,11,11,false,[6]),(0x4c,3,4,false,[3,4]),(0x8c,19,21,true,[12])]
    (by decide +kernel) ⟨d977 lb,trivial⟩

private theorem d611 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc28686a488a9a784656341201 :=
  node lb full 0xbc28686a488a9a784656341201 0 [(0x6c,0,0x6cbc28686a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x2c,16,16,true,[12]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d976 lb,trivial⟩

private theorem d610 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b28686a488a9a784656341201 :=
  node lb full 0x6b28686a488a9a784656341201 0 [(0x2c,0xbc,0x6c2b28686a488a9a784656341201),(0xbc,0,0xbc6b28686a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x2b,19,21,true,[11]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d974 lb,d975 lb,trivial⟩

private theorem d609 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2b28686a488a9a784656341201 :=
  node lb full 0x2b28686a488a9a784656341201 0 [(0x6c,0,0x6c2b28686a488a9a784656341201)] [] [(0x4b,16,16,false,[]),(0x4c,3,4,false,[3,4]),(0x6b,16,16,false,[]),(0xbc,16,16,true,[12])]
    (by decide +kernel) ⟨d974 lb,trivial⟩

private theorem d608 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc2c29799bab89474656341201 :=
  node lb full 0xbc2c29799bab89474656341201 0 [(0x6b,0,0x6c2c29796b9bab89474656341201)] [] [(0x7b,16,16,false,[])]
    (by decide +kernel) ⟨d973 lb,trivial⟩

private theorem d607 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c2c29799bab89474656341201 :=
  node lb full 0x6c2c29799bab89474656341201 0 [(0x6b,0,0x6c2c29796b9bab89474656341201)] [] [(0x67,16,7,false,[4])]
    (by decide +kernel) ⟨d973 lb,trivial⟩

private theorem d606 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c7c9c6b9bab89474656341201 :=
  node lb full 0x6c7c9c6b9bab89474656341201 0 [] [] [(0x67,7,24,false,[4])]
    (by decide +kernel) trivial

private theorem d605 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c7c9c6b9bab89474656341201 :=
  node lb full 0x2c7c9c6b9bab89474656341201 0 [] [] [(0x26,16,16,true,[6]),(0x27,16,16,false,[]),(0x67,7,24,false,[4])]
    (by decide +kernel) trivial

private theorem d604 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c29796b9bab89474656341201 :=
  node lb full 0x2c29796b9bab89474656341201 0 [(0x6c,0,0x6c2c29796b9bab89474656341201)] [] [(0x67,19,19,false,[]),(0x7c,16,16,false,[])]
    (by decide +kernel) ⟨d973 lb,trivial⟩

private theorem d603 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2629796b9bab89474656341201 :=
  node lb full 0x2629796b9bab89474656341201 0 [(0x2c,0,0x2c2629796b9bab89474656341201),(0x6c,0,0x6c2629796b9bab89474656341201)] [] [(0x27,16,7,false,[4]),(0x67,16,16,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d971 lb,d972 lb,trivial⟩

private theorem d602 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c796c6b9bab89474656341201 :=
  node lb full 0x9c796c6b9bab89474656341201 0 [(0x29,0,0x29792c6c6b9bab89474656341201)] [] [(0x79,19,19,false,[])]
    (by decide +kernel) ⟨d970 lb,trivial⟩

private theorem d601 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x29796c6b9bab89474656341201 :=
  node lb full 0x29796c6b9bab89474656341201 0 [(0x2c,0,0x29792c6c6b9bab89474656341201)] [] [(0x27,16,16,false,[]),(0x7c,19,19,false,[])]
    (by decide +kernel) ⟨d970 lb,trivial⟩

private theorem d600 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x792c6c6b9bab89474656341201 :=
  node lb full 0x792c6c6b9bab89474656341201 0 [(0x29,0,0x29792c6c6b9bab89474656341201)] [] [(0x27,16,7,false,[4])]
    (by decide +kernel) ⟨d970 lb,trivial⟩

private theorem d599 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x292c6c6b9bab89474656341201 :=
  node lb full 0x292c6c6b9bab89474656341201 0 [(0x79,0,0x79292c6c6b9bab89474656341201)] [] [(0x27,8,9,false,[2,8])]
    (by decide +kernel) ⟨d969 lb,trivial⟩

private theorem d598 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x272c6c6b9bab89474656341201 :=
  node lb full 0x272c6c6b9bab89474656341201 0 [(0x29,0,0x29272c6c6b9bab89474656341201),(0x79,0,0x79272c6c6b9bab89474656341201)] [] []
    (by decide +kernel) ⟨d967 lb,d968 lb,trivial⟩

private theorem d597 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c272bab297989474656341201 :=
  node lb full 0x7c272bab297989474656341201 0 [(0x6c,0,0x6c7c272bab297989474656341201)] [] [(0x6b,16,12,false,[7]),(0xbc,16,12,false,[7])]
    (by decide +kernel) ⟨d966 lb,trivial⟩

private theorem d596 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b272bab297989474656341201 :=
  node lb full 0x6b272bab297989474656341201 0 [] [] [(0x26,19,19,false,[]),(0x2c,8,9,false,[2,8]),(0x67,16,23,true,[7]),(0x6c,16,12,false,[6]),(0x7c,16,12,false,[7])]
    (by decide +kernel) trivial

private theorem d595 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc7a297989474656341201 :=
  node lb full 0x6cacbc7a297989474656341201 0 [] [] [(0x26,19,19,true,[6]),(0x2a,16,10,false,[7]),(0x6a,19,19,false,[])]
    (by decide +kernel) trivial

private theorem d594 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2cacbc7a297989474656341201 :=
  node lb full 0x2cacbc7a297989474656341201 0 [] [] [(0x2a,16,10,false,[7])]
    (by decide +kernel) trivial

private theorem d593 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2a2cbc7a297989474656341201 :=
  node lb full 0x2a2cbc7a297989474656341201 0 [(0x6a,0,0x6a2a2cbc7a297989474656341201)] [] [(0x6c,16,10,false,[7]),(0xac,16,10,false,[7])]
    (by decide +kernel) ⟨d965 lb,trivial⟩

private theorem d592 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xac7cbc2a297989474656341201 :=
  node lb full 0xac7cbc2a297989474656341201 0 [] [] [(0x7a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d591 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7b2a297989474656341201 :=
  node lb full 0xacbc7b2a297989474656341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d590 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7cbc6a2a297989474656341201 :=
  node lb full 0x7cbc6a2a297989474656341201 0 [] [] [(0x67,16,7,false,[4])]
    (by decide +kernel) trivial

private theorem d589 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc6a2a297989474656341201 :=
  node lb full 0x6cbc6a2a297989474656341201 0 [(0x67,0,0x676cbc6a2a297989474656341201)] [] []
    (by decide +kernel) ⟨d964 lb,trivial⟩

private theorem d588 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7b6a2a297989474656341201 :=
  node lb full 0xbc7b6a2a297989474656341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d587 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b7b6a2a297989474656341201 :=
  node lb full 0x6b7b6a2a297989474656341201 0 [(0x6c,0,0x6c6b7b6a2a297989474656341201)] [] []
    (by decide +kernel) ⟨d963 lb,trivial⟩

private theorem d586 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6b6a2a297989474656341201 :=
  node lb full 0xbc6b6a2a297989474656341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d585 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c6b6a2a297989474656341201 :=
  node lb full 0x7c6b6a2a297989474656341201 0 [] [] [(0xbc,19,19,true,[12])]
    (by decide +kernel) trivial

private theorem d584 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b9bab8937576745132301 :=
  node lb full 0x3c3b9bab8937576745132301 0 [(0x15,0,0x3c3b9bab893715576745132301),(0x19,0x6a5948,0x3c3b9bab893715576745132301),(0x1c,0,0x1c3c3b9bab8937576745132301),(0x59,0x6a59482a1908,0x3c3b9bab893715576745132301),(0x5c,0x261504,0x1c3c3b9bab8937576745132301),(0x9c,0x6a5948261504,0x1c3c3b9bab8937576745132301)] [] []
    (by decide +kernel) ⟨d922 lb,d922 lb,d962 lb,d922 lb,d962 lb,d962 lb,trivial⟩

private theorem d583 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab398937576745132301 :=
  node lb full 0x9c9bab398937576745132301 0 [(0x13,0,0x9c9bab13398937576745132301),(0x15,0,0x9c9bab39893715576745132301),(0x1c,0,0x1c9c9bab398937576745132301),(0x35,0x35261504,0x9c9bab13398937576745132301),(0x3c,0,0x9c9bab3a398937576745132301),(0x5c,0x261504,0x1c9c9bab398937576745132301)] [] []
    (by decide +kernel) ⟨d950 lb,d902 lb,d961 lb,d950 lb,d953 lb,d961 lb,trivial⟩

private theorem d582 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x199bab398937576745132301 :=
  node lb full 0x199bab398937576745132301 0 [(0x35,0x35261504,0x599bab13398937576745132301),(0x39,0,0x39199bab398937576745132301),(0x3c,0xbcab,0x199cbc3a398937576745132301),(0x59,0,0x59199bab398937576745132301),(0x5c,0xbcab9a8978675645271605,0x6aacbc3a9a3868785614132301),(0x9c,0,0x9c199bab398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d949 lb,d958 lb,d954 lb,d959 lb,d794 lb,d960 lb,trivial⟩

private theorem d581 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3a398937576745132301 :=
  node lb full 0xacbc3a398937576745132301 0 [(0x15,0,0xacbc3a39893715576745132301),(0x1a,0,0x1aacbc3a398937576745132301),(0x5a,0x261504,0x1aacbc3a398937576745132301),(0x9c,0,0x9cacbc3a398937576745132301)] [] []
    (by decide +kernel) ⟨d894 lb,d956 lb,d956 lb,d957 lb,trivial⟩

private theorem d580 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc3a398937576745132301 :=
  node lb full 0x9cbc3a398937576745132301 0 [(0x15,0,0x9cbc3a39893715576745132301),(0x19,0,0x199cbc3a398937576745132301),(0x1a,0,0x9cbc1a3a398937576745132301),(0x59,0x261504,0x199cbc3a398937576745132301),(0x5a,0x261504,0x9cbc1a3a398937576745132301),(0x9a,0,0x9a9cbc3a398937576745132301)] [] []
    (by decide +kernel) ⟨d893 lb,d954 lb,d951 lb,d954 lb,d951 lb,d955 lb,trivial⟩

private theorem d579 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab3a398937576745132301 :=
  node lb full 0x9bab3a398937576745132301 0 [(0x15,0,0x9bab3a39893715576745132301),(0x19,0,0x199bab3a398937576745132301),(0x1c,0xbcab9a8978675645,0xacbc3b3a9a3868785614132301),(0x59,0x261504,0x199bab3a398937576745132301),(0x5c,0xbcab9a8978675645271605,0xacbc3b3a9a3868785614132301),(0x9c,0,0x9c9bab3a398937576745132301)] [] []
    (by decide +kernel) ⟨d891 lb,d952 lb,d791 lb,d952 lb,d791 lb,d953 lb,trivial⟩

private theorem d578 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc1a3a398937576745132301 :=
  node lb full 0xbc1a3a398937576745132301 0 [(0x5c,0xbcac9b8a79685746281706,0x7c3c3bab397989671545132301),(0x9c,0,0x9cbc1a3a398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d821 lb,d951 lb,trivial⟩

private theorem d577 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab13398937576745132301 :=
  node lb full 0x9bab13398937576745132301 0 [(0x35,0,0x9bab3513398937576745132301),(0x39,0,0x399bab13398937576745132301),(0x3c,0xbcab,0x9cbc3a13398937576745132301),(0x59,0,0x599bab13398937576745132301),(0x5c,0xbcab9a897867564536271305,0xacbc363a9a3868785614132301),(0x9c,0,0x9c9bab13398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d942 lb,d948 lb,d943 lb,d949 lb,d785 lb,d950 lb,trivial⟩

private theorem d576 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab13398937576745132301 :=
  node lb full 0x3bab13398937576745132301 0 [(0x35,0,0x353bab13398937576745132301),(0x3c,0,0x3c3bab13398937576745132301),(0x5b,0,0x5b3bab13398937576745132301),(0x5c,0xbcab9a897867564536271305,0x6cbc363a9a3868785614132301),(0x9b,0,0x9b3bab13398937576745132301)] [] [(0x13,26,26,true,[11]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d944 lb,d945 lb,d946 lb,d784 lb,d947 lb,trivial⟩

private theorem d575 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a13398937576745132301 :=
  node lb full 0xbc3a13398937576745132301 0 [(0x5c,0xbcac9b8a7968574637281306,0x7c373bab397989671545132301),(0x9c,0,0x9cbc3a13398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5a,16,18,true,[10]),(0xac,16,18,true,[12])]
    (by decide +kernel) ⟨d819 lb,d943 lb,trivial⟩

private theorem d574 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3513398937576745132301 :=
  node lb full 0xab3513398937576745132301 0 [(0x59,0,0xab593513398937576745132301),(0x5b,0,0x5bab3513398937576745132301),(0x9b,0,0x9bab3513398937576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x68466cbc6a8a9a784656341201)] [] [(0x13,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3b,4,5,false,[3,4]),(0x3c,4,5,false,[3,4]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d940 lb,d941 lb,d942 lb,d635 lb,trivial⟩

private theorem d573 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x593513398937576745132301 :=
  node lb full 0x593513398937576745132301 0 [(0x5a,0,0x5a593513398937576745132301),(0x5b,0xab,0x5a593513398937576745132301),(0x5c,0xbcab,0x5a593513398937576745132301),(0xab,0,0xab593513398937576745132301),(0xac,0xbc,0xab593513398937576745132301),(0xbc,0xbcac,0xab593513398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3a,4,5,false,[3,4]),(0x3b,4,5,false,[3,4]),(0x3c,4,5,false,[3,4])]
    (by decide +kernel) ⟨d939 lb,d939 lb,d939 lb,d940 lb,d940 lb,d940 lb,trivial⟩

private theorem d572 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a3837576745132301 :=
  node lb full 0x8cacbc9a3837576745132301 0 [(0x15,0,0x8cacbc9a383715576745132301),(0x18,0,0x188cacbc9a3837576745132301),(0x1a,0xab9b8b7b6a5948,0x7c3c3b9bab8915576745132301),(0x58,0x261504,0x188cacbc9a3837576745132301),(0x5a,0xab9b8b7b6a59482a1908,0x7c3c3b9bab8915576745132301)] [] [(0x8a,16,20,false,[])]
    (by decide +kernel) ⟨d870 lb,d938 lb,d935 lb,d938 lb,d935 lb,trivial⟩

private theorem d571 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b9bab8915576745132301 :=
  node lb full 0x5c5b9bab8915576745132301 0 [(0x37,0,0x5c5b9bab893715576745132301),(0x9c,0,0x9c5c5b9bab8915576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1c,24,24,false,[])]
    (by decide +kernel) ⟨d925 lb,d937 lb,trivial⟩

private theorem d570 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39599bab8915576745132301 :=
  node lb full 0x39599bab8915576745132301 0 [(0x37,0,0x39599bab893715576745132301),(0x3b,0,0x3bab5a39598915576745132301),(0x7b,0x372604,0x79593b9bab8915576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,16,16,false,[]),(0x3c,16,18,true,[12]),(0x5c,8,9,false,[5,8])]
    (by decide +kernel) ⟨d924 lb,d926 lb,d936 lb,trivial⟩

private theorem d569 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x593b9bab8915576745132301 :=
  node lb full 0x593b9bab8915576745132301 0 [(0x37,0,0x593b9bab893715576745132301),(0x39,0,0x3bab5a39598915576745132301),(0x3c,0,0x593c3b9bab8915576745132301),(0x79,0,0x79593b9bab8915576745132301)] [] [(0x13,24,24,false,[]),(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,16,16,false,[]),(0x5c,8,9,false,[5,8]),(0x9c,16,18,true,[12])]
    (by decide +kernel) ⟨d923 lb,d926 lb,d934 lb,d936 lb,trivial⟩

private theorem d568 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b9bab8915576745132301 :=
  node lb full 0x3c3b9bab8915576745132301 0 [(0x59,0,0x593c3b9bab8915576745132301),(0x7c,0,0x7c3c3b9bab8915576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1c,24,24,false,[]),(0x5c,16,16,true,[12]),(0x9c,16,16,false,[])]
    (by decide +kernel) ⟨d934 lb,d935 lb,trivial⟩

private theorem d567 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab598915576745132301 :=
  node lb full 0x9c9bab598915576745132301 0 [(0x37,0,0x9c9bab59893715576745132301),(0x5c,0,0x9c9bab5a598915576745132301)] [] [(0x15,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d919 lb,d930 lb,trivial⟩

private theorem d566 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc5a598915576745132301 :=
  node lb full 0xacbc5a598915576745132301 0 [(0x37,0,0xacbc5a59893715576745132301),(0x39,0,0xacbc5a39598915576745132301),(0x3c,0,0x3cacbc5a598915576745132301),(0x79,0x372604,0xacbc5a39598915576745132301),(0x7c,0x372604,0x3cacbc5a598915576745132301),(0x9c,0,0x9cacbc5a598915576745132301)] [] [(0x1a,0,1,false,[0,1])]
    (by decide +kernel) ⟨d918 lb,d928 lb,d932 lb,d928 lb,d932 lb,d933 lb,trivial⟩

private theorem d565 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc5a598915576745132301 :=
  node lb full 0x9cbc5a598915576745132301 0 [(0x37,0,0x9cbc5a59893715576745132301),(0x9a,0,0x9a9cbc5a598915576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,24,24,false,[])]
    (by decide +kernel) ⟨d917 lb,d931 lb,trivial⟩

private theorem d564 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab5a598915576745132301 :=
  node lb full 0x9bab5a598915576745132301 0 [(0x37,0,0x9bab5a59893715576745132301),(0x39,0,0x3bab5a39598915576745132301),(0x79,0x372604,0x3bab5a39598915576745132301),(0x9c,0,0x9c9bab5a598915576745132301)] [] [(0x19,24,24,false,[]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d916 lb,d926 lb,d926 lb,d930 lb,trivial⟩

private theorem d563 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab5a598915576745132301 :=
  node lb full 0x3bab5a598915576745132301 0 [(0x37,0,0x3bab5a59893715576745132301),(0x39,0,0x3bab5a39598915576745132301),(0x3c,0,0x3c3bab5a598915576745132301),(0x79,0x372604,0x7bab5a39598915576745132301)] [] [(0x13,24,24,true,[9]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d915 lb,d926 lb,d929 lb,d927 lb,trivial⟩

private theorem d562 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a39598915576745132301 :=
  node lb full 0xbc5a39598915576745132301 0 [(0x37,0,0xbc5a3959893715576745132301),(0xac,0,0xacbc5a39598915576745132301)] [] [(0x1a,24,24,false,[]),(0x1c,0,1,false,[0,1]),(0x3a,16,18,true,[10]),(0x3c,16,16,true,[12])]
    (by decide +kernel) ⟨d910 lb,d928 lb,trivial⟩

private theorem d561 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5a39598915576745132301 :=
  node lb full 0xab5a39598915576745132301 0 [(0x37,0,0xab5a3959893715576745132301),(0x3b,0,0x3bab5a39598915576745132301),(0x7b,0,0x7bab5a39598915576745132301)] [] [(0x1c,0,1,false,[0,1]),(0x3c,16,18,true,[12])]
    (by decide +kernel) ⟨d909 lb,d926 lb,d927 lb,trivial⟩

private theorem d560 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a5815576745132301 :=
  node lb full 0x8cacbc9a5815576745132301 0 [(0x37,0,0x8cacbc9a583715576745132301)] [] [(0x18,25,25,false,[]),(0x1a,0,1,false,[0,1]),(0x8a,16,18,true,[3])]
    (by decide +kernel) ⟨d879 lb,trivial⟩

private theorem d559 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc9a5815576745132301 :=
  node lb full 0x3cacbc9a5815576745132301 0 [(0x37,0,0x3cacbc9a583715576745132301)] [] [(0x13,25,25,false,[]),(0x1a,0,1,false,[0,1]),(0x38,16,16,true,[8]),(0x3a,16,16,false,[]),(0x8a,16,18,true,[10])]
    (by decide +kernel) ⟨d878 lb,trivial⟩

private theorem d558 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b9bab893715576745132301 :=
  node lb full 0x5b9bab893715576745132301 0 [(0x35,0,0x3b9bab89353715576745132301),(0x39,0,0x5b399bab893715576745132301),(0x3c,0xbcab9a89,0x5cacbc9a383715576745132301),(0x59,0,0x9bab5a59893715576745132301),(0x5c,0,0x5c5b9bab893715576745132301),(0x9c,0xbc9b7a6b584938271605,0x8c3a6aacbc9a68785614132301)] [] [(0x15,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d857 lb,d921 lb,d869 lb,d916 lb,d925 lb,d809 lb,trivial⟩

private theorem d557 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x599bab893715576745132301 :=
  node lb full 0x599bab893715576745132301 0 [(0x39,0,0x39599bab893715576745132301),(0x3b,0,0x593b9bab893715576745132301),(0x3c,0xbcab9a89,0x5aacbc9a383715576745132301),(0x9b,0,0x9bab5a59893715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x5c,8,9,false,[5,8]),(0x9c,16,18,true,[12])]
    (by decide +kernel) ⟨d924 lb,d923 lb,d868 lb,d916 lb,trivial⟩

private theorem d556 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b9bab893715576745132301 :=
  node lb full 0x3b9bab893715576745132301 0 [(0x35,0,0x3b9bab89353715576745132301),(0x39,0,0x9bab3a39893715576745132301),(0x3c,0,0x3c3b9bab893715576745132301),(0x59,0,0x593b9bab893715576745132301),(0x5c,0xbcab9a89,0x3cacbc9a583715576745132301),(0x9c,0xbc9b8a786b5a49271605,0x6a3cacbc9a3868785614132301)] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d857 lb,d891 lb,d922 lb,d923 lb,d878 lb,d796 lb,trivial⟩

private theorem d555 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x399bab893715576745132301 :=
  node lb full 0x399bab893715576745132301 0 [(0x59,0,0x59399bab893715576745132301),(0x5b,0,0x5b399bab893715576745132301),(0x5c,0xbcab9a89,0x3aacbc9a583715576745132301),(0x9b,0,0x9bab3a39893715576745132301)] [] [(0x13,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x9c,16,20,true,[12])]
    (by decide +kernel) ⟨d920 lb,d921 lb,d877 lb,d891 lb,trivial⟩

private theorem d554 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab59893715576745132301 :=
  node lb full 0x9bab59893715576745132301 0 [(0x35,0,0x9bab3559893715576745132301),(0x39,0x8a,0x3b5bab39893715576745132301),(0x3c,0xbcab9a89,0xacbc5a9a383715576745132301),(0x59,0,0x9bab5a59893715576745132301),(0x5c,0xbcab,0x9cbc5a59893715576745132301),(0x9c,0,0x9c9bab59893715576745132301)] [] [(0x15,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d904 lb,d899 lb,d867 lb,d916 lb,d917 lb,d919 lb,trivial⟩

private theorem d553 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a59893715576745132301 :=
  node lb full 0xbc5a59893715576745132301 0 [(0x39,0,0xbc5a3959893715576745132301),(0x3a,0,0xbc3a5a59893715576745132301),(0x3c,0xbcac9b8a,0x5c5bab39893715576745132301),(0x9c,0,0x9cbc5a59893715576745132301),(0xac,0,0xacbc5a59893715576745132301)] [] [(0x1a,24,24,true,[9]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d910 lb,d914 lb,d900 lb,d917 lb,d918 lb,trivial⟩

private theorem d552 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5a59893715576745132301 :=
  node lb full 0xab5a59893715576745132301 0 [(0x39,0,0xab5a3959893715576745132301),(0x3b,0,0x3bab5a59893715576745132301),(0x3c,0xbcab9a89,0xbc5b5a9a383715576745132301),(0x9b,0,0x9bab5a59893715576745132301)] [] [(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d909 lb,d915 lb,d864 lb,d916 lb,trivial⟩

private theorem d551 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a5a59893715576745132301 :=
  node lb full 0x3a5a59893715576745132301 0 [(0x3b,0,0x3b3a5a59893715576745132301),(0x3c,0xbc,0x3b3a5a59893715576745132301),(0x9a,0,0x9a3a5a59893715576745132301),(0xab,0,0xab3a5a59893715576745132301),(0xac,0xbc,0xab3a5a59893715576745132301),(0xbc,0,0xbc3a5a59893715576745132301)] [] [(0x13,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d911 lb,d911 lb,d912 lb,d913 lb,d913 lb,d914 lb,trivial⟩

private theorem d550 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3959893715576745132301 :=
  node lb full 0xab3959893715576745132301 0 [(0x35,0,0xab593989353715576745132301),(0x3b,0x9b8a,0x3b5bab39893715576745132301),(0x3c,0xbcab,0xbc3a3959893715576745132301),(0x5b,0,0xab5a3959893715576745132301),(0x5c,0xbcab,0xbc5a3959893715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x6c8cbc6a488a9a784656341201)] [] [(0x15,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d849 lb,d899 lb,d907 lb,d909 lb,d910 lb,d628 lb,trivial⟩

private theorem d549 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a3959893715576745132301 :=
  node lb full 0x5a3959893715576745132301 0 [(0x3a,0,0x3a5a3959893715576745132301),(0x3b,0xab,0x5b3a3959893715576745132301),(0x3c,0xbcab,0x5b3a3959893715576745132301),(0xab,0,0xab5a3959893715576745132301),(0xac,0xbc,0xab5a3959893715576745132301),(0xbc,0,0xbc5a3959893715576745132301)] [] [(0x1a,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d908 lb,d905 lb,d905 lb,d909 lb,d909 lb,d910 lb,trivial⟩

private theorem d548 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a3959893715576745132301 :=
  node lb full 0x3a3959893715576745132301 0 [(0x5a,0x35,0x5a593989353715576745132301),(0x5b,0,0x5b3a3959893715576745132301),(0x5c,0xbc,0x5b3a3959893715576745132301),(0xab,0,0xab3a3959893715576745132301),(0xac,0xbc,0xab3a3959893715576745132301),(0xbc,0,0xbc3a3959893715576745132301)] [] [(0x15,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d848 lb,d905 lb,d905 lb,d906 lb,d906 lb,d907 lb,trivial⟩

private theorem d547 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3559893715576745132301 :=
  node lb full 0xab3559893715576745132301 0 [(0x59,0,0xab593989353715576745132301),(0x5b,0,0x5bab3559893715576745132301),(0x9b,0,0x9bab3559893715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x688cbc6a488a9a784656341201)] [] [(0x13,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3b,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x5c,16,20,true,[12])]
    (by decide +kernel) ⟨d849 lb,d903 lb,d904 lb,d627 lb,trivial⟩

private theorem d546 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab39893715576745132301 :=
  node lb full 0x9bab39893715576745132301 0 [(0x35,0,0x9bab3539893715576745132301),(0x39,0,0x9bab3a39893715576745132301),(0x3c,0xbcab,0x9cbc3a39893715576745132301),(0x59,0x9b,0x5bab5939893715576745132301),(0x5c,0xbcab9a89,0xacbc3a9a583715576745132301),(0x9c,0,0x9c9bab39893715576745132301)] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d881 lb,d891 lb,d893 lb,d897 lb,d876 lb,d902 lb,trivial⟩

private theorem d545 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab39893715576745132301 :=
  node lb full 0x5bab39893715576745132301 0 [(0x35,0,0x355bab39893715576745132301),(0x3b,0,0x3b5bab39893715576745132301),(0x3c,0xbcab,0x5cbc3a39893715576745132301),(0x59,0,0x5bab5939893715576745132301),(0x5c,0,0x5c5bab39893715576745132301),(0x9b,0,0x9b5bab39893715576745132301)] [] [(0x13,24,24,true,[9]),(0x15,26,26,true,[11]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d898 lb,d899 lb,d892 lb,d897 lb,d900 lb,d901 lb,trivial⟩

private theorem d544 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5939893715576745132301 :=
  node lb full 0xab5939893715576745132301 0 [(0x35,0,0xab593989353715576745132301),(0x3b,0,0xab593a39893715576745132301),(0x3c,0xbcab,0xbc593a39893715576745132301),(0x5b,0,0x5bab5939893715576745132301),(0x5c,0xbcab,0xbc5a5939893715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x8c6cbc6a488a9a784656341201)] [] [(0x13,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d849 lb,d884 lb,d885 lb,d897 lb,d896 lb,d625 lb,trivial⟩

private theorem d543 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a5939893715576745132301 :=
  node lb full 0x5a5939893715576745132301 0 [(0x3a,0,0x5a593989353715576745132301),(0x3b,0xab,0x5b593a39893715576745132301),(0x3c,0xbcab,0x5b593a39893715576745132301),(0xab,0,0xab5a5939893715576745132301),(0xac,0xbc,0xab5a5939893715576745132301),(0xbc,0,0xbc5a5939893715576745132301)] [] [(0x13,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d848 lb,d883 lb,d883 lb,d895 lb,d895 lb,d896 lb,trivial⟩

private theorem d542 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a39893715576745132301 :=
  node lb full 0xbc3a39893715576745132301 0 [(0x59,0,0xbc593a39893715576745132301),(0x5a,0,0xbc5a3a39893715576745132301),(0x5c,0,0x5cbc3a39893715576745132301),(0x9c,0,0x9cbc3a39893715576745132301),(0xac,0,0xacbc3a39893715576745132301)] [] [(0x1a,24,24,true,[9]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d885 lb,d889 lb,d892 lb,d893 lb,d894 lb,trivial⟩

private theorem d541 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3a39893715576745132301 :=
  node lb full 0xab3a39893715576745132301 0 [(0x59,0,0xab593a39893715576745132301),(0x5b,0,0x5bab3a39893715576745132301),(0x5c,0xbcab9a89,0xbc3b3a9a583715576745132301),(0x9b,0,0x9bab3a39893715576745132301)] [] [(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d884 lb,d890 lb,d873 lb,d891 lb,trivial⟩

private theorem d540 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a3a39893715576745132301 :=
  node lb full 0x5a3a39893715576745132301 0 [(0x5b,0,0x5b5a3a39893715576745132301),(0x5c,0xbc,0x5b5a3a39893715576745132301),(0x9a,0,0x9a5a3a39893715576745132301),(0xab,0,0xab5a3a39893715576745132301),(0xac,0xbc,0xab5a3a39893715576745132301),(0xbc,0,0xbc5a3a39893715576745132301)] [] [(0x15,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d886 lb,d886 lb,d887 lb,d888 lb,d888 lb,d889 lb,trivial⟩

private theorem d539 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x593a39893715576745132301 :=
  node lb full 0x593a39893715576745132301 0 [(0x5a,0,0x5a593a39893715576745132301),(0x5b,0,0x5b593a39893715576745132301),(0x5c,0xbc,0x5b593a39893715576745132301),(0xab,0,0xab593a39893715576745132301),(0xac,0xbc,0xab593a39893715576745132301),(0xbc,0,0xbc593a39893715576745132301)] [] [(0x1a,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d882 lb,d883 lb,d883 lb,d884 lb,d884 lb,d885 lb,trivial⟩

private theorem d538 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3539893715576745132301 :=
  node lb full 0xab3539893715576745132301 0 [(0x59,0,0xab593989353715576745132301),(0x5b,0,0x5bab3539893715576745132301),(0x9b,0,0x9bab3539893715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x686cbc6a488a9a784656341201)] [] [(0x13,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3b,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d849 lb,d880 lb,d881 lb,d624 lb,trivial⟩

private theorem d537 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a583715576745132301 :=
  node lb full 0xacbc9a583715576745132301 0 [(0x3a,0,0x3aacbc9a583715576745132301),(0x3c,0,0x3cacbc9a583715576745132301),(0x8c,0,0x8cacbc9a583715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x38,16,18,true,[8]),(0x8a,16,18,true,[10])]
    (by decide +kernel) ⟨d877 lb,d878 lb,d879 lb,trivial⟩

private theorem d536 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a9a583715576745132301 :=
  node lb full 0xbc3a9a583715576745132301 0 [(0x3c,0,0xbc3b3a9a583715576745132301),(0x8a,0,0xbc8a3a9a583715576745132301),(0xac,0,0xacbc3a9a583715576745132301)] [] [(0x13,25,25,true,[10]),(0x1c,0,1,false,[0,1]),(0x38,16,18,true,[8]),(0x8c,16,18,true,[12])]
    (by decide +kernel) ⟨d873 lb,d875 lb,d876 lb,trivial⟩

private theorem d535 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a3a9a583715576745132301 :=
  node lb full 0x8a3a9a583715576745132301 0 [(0x3b,0,0x8a3b3a9a583715576745132301),(0x3c,0xbc,0x8a3b3a9a583715576745132301),(0x8b,0,0x8b8a3a9a583715576745132301),(0x8c,0xbc,0x8b8a3a9a583715576745132301),(0xbc,0,0xbc8a3a9a583715576745132301)] [] [(0x13,25,25,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x38,16,18,false,[])]
    (by decide +kernel) ⟨d871 lb,d871 lb,d874 lb,d874 lb,d875 lb,trivial⟩

private theorem d534 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b3a9a583715576745132301 :=
  node lb full 0x3b3a9a583715576745132301 0 [(0x8a,0,0x8a3b3a9a583715576745132301),(0x8b,0,0x8b3b3a9a583715576745132301),(0xbc,0,0xbc3b3a9a583715576745132301)] [] [(0x1b,25,25,true,[10]),(0x1c,0,1,false,[0,1]),(0x8c,16,18,true,[12])]
    (by decide +kernel) ⟨d871 lb,d872 lb,d873 lb,trivial⟩

private theorem d533 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a383715576745132301 :=
  node lb full 0xacbc9a383715576745132301 0 [(0x5a,0,0x5aacbc9a383715576745132301),(0x5c,0,0x5cacbc9a383715576745132301),(0x8c,0,0x8cacbc9a383715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x58,16,20,true,[8]),(0x8a,16,20,true,[10])]
    (by decide +kernel) ⟨d868 lb,d869 lb,d870 lb,trivial⟩

private theorem d532 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a9a383715576745132301 :=
  node lb full 0xbc5a9a383715576745132301 0 [(0x5c,0,0xbc5b5a9a383715576745132301),(0x8a,0,0xbc8a5a9a383715576745132301),(0xac,0,0xacbc5a9a383715576745132301)] [] [(0x15,25,25,true,[10]),(0x1c,0,1,false,[0,1]),(0x58,16,20,true,[8]),(0x8c,16,20,true,[12])]
    (by decide +kernel) ⟨d864 lb,d866 lb,d867 lb,trivial⟩

private theorem d531 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a5a9a383715576745132301 :=
  node lb full 0x8a5a9a383715576745132301 0 [(0x5b,0,0x8a5b5a9a383715576745132301),(0x5c,0xbc,0x8a5b5a9a383715576745132301),(0x8b,0,0x8b8a5a9a383715576745132301),(0x8c,0xbc,0x8b8a5a9a383715576745132301),(0xbc,0,0xbc8a5a9a383715576745132301)] [] [(0x15,25,25,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x58,16,20,false,[])]
    (by decide +kernel) ⟨d862 lb,d862 lb,d865 lb,d865 lb,d866 lb,trivial⟩

private theorem d530 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b5a9a383715576745132301 :=
  node lb full 0x5b5a9a383715576745132301 0 [(0x8a,0,0x8a5b5a9a383715576745132301),(0x8b,0,0x8b5b5a9a383715576745132301),(0xbc,0,0xbc5b5a9a383715576745132301)] [] [(0x1b,25,25,true,[10]),(0x1c,0,1,false,[0,1]),(0x8c,16,20,true,[12])]
    (by decide +kernel) ⟨d862 lb,d863 lb,d864 lb,trivial⟩

private theorem d529 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab8959383715576745132301 :=
  node lb full 0xab8959383715576745132301 0 [(0x8b,0,0x8bab8959383715576745132301),(0x8c,0xbcab,0xbc8a8959383715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0xbc8c6b6a488a9a784656341201)] [] [(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d861 lb,d860 lb,d620 lb,trivial⟩

private theorem d528 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a8959383715576745132301 :=
  node lb full 0x8a8959383715576745132301 0 [(0xab,0,0xab8a8959383715576745132301),(0xac,0xbc,0xab8a8959383715576745132301),(0xbc,0,0xbc8a8959383715576745132301)] [] [(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d859 lb,d859 lb,d860 lb,trivial⟩

private theorem d527 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab89353715576745132301 :=
  node lb full 0x9bab89353715576745132301 0 [(0x39,0,0x399bab89353715576745132301),(0x3b,0,0x3b9bab89353715576745132301),(0x3c,0xbcab9a89,0xacbc9a38353715576745132301),(0x59,0,0x5bab5989353715576745132301),(0x5b,0,0x5b9bab89353715576745132301),(0x9c,0xbcac9b8a7c6b5a4938271605,0x8a8c6aacbc9a68785614132301)] [] [(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d856 lb,d857 lb,d845 lb,d855 lb,d858 lb,d814 lb,trivial⟩

private theorem d526 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5989353715576745132301 :=
  node lb full 0xab5989353715576745132301 0 [(0x35,0,0xab593989353715576745132301),(0x3b,0x9b8a,0x5bab3989353715576745132301),(0x3c,0xbcab9a89,0xbc5a9a38353715576745132301),(0x5b,0,0x5bab5989353715576745132301),(0x5c,0xbcab,0xbc5a5989353715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x8cbc686a488a9a784656341201)] [] [(0x15,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d849 lb,d850 lb,d840 lb,d855 lb,d854 lb,d615 lb,trivial⟩

private theorem d525 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a5989353715576745132301 :=
  node lb full 0x5a5989353715576745132301 0 [(0x3a,0,0x3a5a5989353715576745132301),(0x3b,0xab9a89,0x5b5a9a38353715576745132301),(0x3c,0xbcab9a89,0x5b5a9a38353715576745132301),(0xab,0,0xab5a5989353715576745132301),(0xac,0xbc,0xab5a5989353715576745132301),(0xbc,0,0xbc5a5989353715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d852 lb,d839 lb,d839 lb,d853 lb,d853 lb,d854 lb,trivial⟩

private theorem d524 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3989353715576745132301 :=
  node lb full 0xab3989353715576745132301 0 [(0x3b,0,0xab3a3989353715576745132301),(0x3c,0xbcab,0xbc3a3989353715576745132301),(0x59,0,0xab593989353715576745132301),(0x5b,0,0x5bab3989353715576745132301),(0x9b,0,0x9bab3989353715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x6cbc686a488a9a784656341201)] [] [(0x13,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d846 lb,d847 lb,d849 lb,d850 lb,d851 lb,d614 lb,trivial⟩

private theorem d523 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x593989353715576745132301 :=
  node lb full 0x593989353715576745132301 0 [(0x5a,0,0x5a593989353715576745132301),(0x5b,0xab,0x5a593989353715576745132301),(0x5c,0xbcab,0x5a593989353715576745132301),(0xab,0,0xab593989353715576745132301),(0xac,0xbc,0xab593989353715576745132301),(0xbc,0xbcac,0xab593989353715576745132301)] [] [(0x13,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3a,8,9,false,[3,8]),(0x3b,8,9,false,[3,8]),(0x3c,8,9,false,[3,8])]
    (by decide +kernel) ⟨d848 lb,d848 lb,d848 lb,d849 lb,d849 lb,d849 lb,trivial⟩

private theorem d522 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a3989353715576745132301 :=
  node lb full 0x3a3989353715576745132301 0 [(0xab,0,0xab3a3989353715576745132301),(0xac,0xbc,0xab3a3989353715576745132301),(0xbc,0,0xbc3a3989353715576745132301)] [] [(0x1a,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x59,8,9,false,[3,8]),(0x5a,10,10,false,[3]),(0x5b,16,18,true,[11]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d846 lb,d846 lb,d847 lb,trivial⟩

private theorem d521 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a38353715576745132301 :=
  node lb full 0xbc9a38353715576745132301 0 [(0x5a,0,0xbc5a9a38353715576745132301),(0x5c,0xac9b,0xbc5a9a38353715576745132301),(0x8a,0,0xbc8a9a38353715576745132301),(0x8c,0xac9b,0xbc8a9a38353715576745132301),(0xac,0,0xacbc9a38353715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x58,8,8,false,[3])]
    (by decide +kernel) ⟨d840 lb,d840 lb,d844 lb,d844 lb,d845 lb,trivial⟩

private theorem d520 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a9a38353715576745132301 :=
  node lb full 0x8a9a38353715576745132301 0 [(0x5a,0,0x5a8a9a38353715576745132301),(0x8b,0,0x8b8a9a38353715576745132301),(0x8c,0xbc,0x8b8a9a38353715576745132301),(0xab,0,0xab8a9a38353715576745132301),(0xac,0xbc,0xab8a9a38353715576745132301),(0xbc,0,0xbc8a9a38353715576745132301)] [] [(0x18,25,25,true,[10]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x58,24,24,true,[8,10]),(0x5b,16,18,true,[11]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d841 lb,d842 lb,d842 lb,d843 lb,d843 lb,d844 lb,trivial⟩

private theorem d519 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a9a38353715576745132301 :=
  node lb full 0x5a9a38353715576745132301 0 [(0x58,0,0x585a9a38353715576745132301),(0x5b,0,0x5b5a9a38353715576745132301),(0x5c,0xbc,0x5b5a9a38353715576745132301),(0x8b,0xab9a,0x5bab8938353715576745132301),(0x8c,0xbcab9a,0x5bab8938353715576745132301),(0xbc,0,0xbc5a9a38353715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d838 lb,d839 lb,d839 lb,d836 lb,d836 lb,d840 lb,trivial⟩

private theorem d518 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab8938353715576745132301 :=
  node lb full 0xab8938353715576745132301 0 [(0x59,0,0xab598938353715576745132301),(0x5b,0,0x5bab8938353715576745132301),(0x9b,0,0x9bab8938353715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0xbc6b686a488a9a784656341201)] [] [(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d835 lb,d836 lb,d837 lb,d613 lb,trivial⟩

private theorem d517 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x598938353715576745132301 :=
  node lb full 0x598938353715576745132301 0 [(0x5a,0,0x5a598938353715576745132301),(0x5b,0xab,0x5a598938353715576745132301),(0x5c,0xbcab,0x5a598938353715576745132301),(0xab,0,0xab598938353715576745132301),(0xac,0xbc,0xab598938353715576745132301),(0xbc,0xbcac,0xab598938353715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d834 lb,d834 lb,d834 lb,d835 lb,d835 lb,d835 lb,trivial⟩

private theorem d516 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b7bab7989671545132301 :=
  node lb full 0x5c5b7bab7989671545132301 0 [(0x39,0,0x5c5b7bab397989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1c,26,26,false,[]),(0x7c,20,20,false,[])]
    (by decide +kernel) ⟨d825 lb,trivial⟩

private theorem d515 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b7bab597989671545132301 :=
  node lb full 0x3b7bab597989671545132301 0 [(0x35,0,0x355b7bab397989671545132301),(0x3c,0xbcab4b35281706,0x3c7cbc5a597989671545132301),(0x5c,0xbcab,0x3c7cbc5a597989671545132301)] [] [(0x13,26,26,false,[]),(0x15,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x37,16,16,false,[]),(0x57,20,20,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d824 lb,d826 lb,d826 lb,trivial⟩

private theorem d514 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab597989671545132301 :=
  node lb full 0x5c5bab597989671545132301 0 [(0x3b,0,0x5c3b5bab597989671545132301),(0x7c,0,0x7c5c5bab597989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d830 lb,d833 lb,trivial⟩

private theorem d513 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x575bab597989671545132301 :=
  node lb full 0x575bab597989671545132301 0 [(0x37,0,0x37575bab597989671545132301),(0x3b,0,0x573b5bab597989671545132301),(0x7c,0,0x7c575bab597989671545132301)] [] [(0x15,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,6,7,false,[5,6])]
    (by decide +kernel) ⟨d831 lb,d829 lb,d832 lb,trivial⟩

private theorem d512 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b5bab597989671545132301 :=
  node lb full 0x3b5bab597989671545132301 0 [(0x37,0,0x373b5bab597989671545132301),(0x3c,0,0x3c3b5bab597989671545132301),(0x57,0,0x573b5bab597989671545132301),(0x5c,0,0x5c3b5bab597989671545132301),(0x7c,0xbcab9a7868584938271605,0x8c3cbc3a6a9a68785614132301)] [] [(0x13,22,22,false,[]),(0x15,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d827 lb,d828 lb,d829 lb,d830 lb,d804 lb,trivial⟩

private theorem d511 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7cbc5a597989671545132301 :=
  node lb full 0x7cbc5a597989671545132301 0 [(0x3c,0,0x3c7cbc5a597989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1a,22,22,false,[]),(0x7a,20,20,false,[])]
    (by decide +kernel) ⟨d826 lb,trivial⟩

private theorem d510 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b7bab397989671545132301 :=
  node lb full 0x5b7bab397989671545132301 0 [(0x35,0,0x355b7bab397989671545132301),(0x3c,0xbcab,0x5c7cbc3a397989671545132301),(0x5c,0,0x5c5b7bab397989671545132301)] [] [(0x13,22,22,false,[]),(0x15,26,26,false,[]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x37,16,16,false,[]),(0x57,20,20,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d824 lb,d816 lb,d825 lb,trivial⟩

private theorem d509 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b3bab397989671545132301 :=
  node lb full 0x5b3bab397989671545132301 0 [(0x37,0,0x5b373bab397989671545132301),(0x3c,0,0x5b3c3bab397989671545132301),(0x57,0,0x575b3bab397989671545132301),(0x5c,0,0x5c5b3bab397989671545132301),(0x7c,0xbc9a8a7a6a5a4b271605,0xac6cbc3a9a3868785614132301)] [] [(0x13,0,1,false,[0,1]),(0x15,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,20,20,false,[])]
    (by decide +kernel) ⟨d818 lb,d820 lb,d822 lb,d823 lb,d792 lb,trivial⟩

private theorem d508 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab397989671545132301 :=
  node lb full 0x3c3bab397989671545132301 0 [(0x5b,0,0x5b3c3bab397989671545132301),(0x7c,0,0x7c3c3bab397989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d820 lb,d821 lb,trivial⟩

private theorem d507 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x373bab397989671545132301 :=
  node lb full 0x373bab397989671545132301 0 [(0x57,0,0x57373bab397989671545132301),(0x5b,0,0x5b373bab397989671545132301),(0x7c,0,0x7c373bab397989671545132301)] [] [(0x13,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3c,6,7,false,[3,6])]
    (by decide +kernel) ⟨d817 lb,d818 lb,d819 lb,trivial⟩

private theorem d506 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7cbc3a397989671545132301 :=
  node lb full 0x7cbc3a397989671545132301 0 [(0x5c,0,0x5c7cbc3a397989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1a,22,22,false,[]),(0x7a,16,16,false,[])]
    (by decide +kernel) ⟨d816 lb,trivial⟩

private theorem d505 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488cacbc9a68785614132301 :=
  node lb full 0x488cacbc9a68785614132301 0 [(0x46,0,0x46488cacbc9a68785614132301),(0x4a,0x7b6a59,0x46488cacbc9a68785614132301),(0x6a,0,0x488c6aacbc9a68785614132301)] [] [(0x38,5,23,false,[5])]
    (by decide +kernel) ⟨d815 lb,d815 lb,d813 lb,trivial⟩

private theorem d504 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c6aacbc9a68785614132301 :=
  node lb full 0x8c6aacbc9a68785614132301 0 [(0x16,0,0x8c166aacbc9a68785614132301),(0x38,0,0x6a3cacbc9a3868785614132301),(0x3a,0,0x8c3a6aacbc9a68785614132301),(0x48,0,0x488c6aacbc9a68785614132301),(0x4a,0,0x8c4a6aacbc9a68785614132301),(0x8a,0,0x8a8c6aacbc9a68785614132301)] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d807 lb,d796 lb,d809 lb,d813 lb,d812 lb,d814 lb,trivial⟩

private theorem d503 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a6aacbc9a68785614132301 :=
  node lb full 0x4a6aacbc9a68785614132301 0 [(0x16,0,0x4a166aacbc9a68785614132301),(0x38,0,0x4a6aacbc9a3868785614132301),(0x3a,0,0x3a4a6aacbc9a68785614132301),(0x3c,0x8c7b59,0x4a6aacbc9a3868785614132301),(0x8a,0,0x8a4a6aacbc9a68785614132301),(0x8c,0,0x8c4a6aacbc9a68785614132301),(0xac,0xac8c7b59,0x8a4a6aacbc9a68785614132301)] [] [(0x46,20,20,true,[10])]
    (by decide +kernel) ⟨d806 lb,d798 lb,d810 lb,d798 lb,d811 lb,d812 lb,d811 lb,trivial⟩

private theorem d502 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a6aacbc9a68785614132301 :=
  node lb full 0x3a6aacbc9a68785614132301 0 [(0x16,0,0x3a166aacbc9a68785614132301),(0x34,0,0x343a6aacbc9a68785614132301),(0x8c,0,0x8c3a6aacbc9a68785614132301)] [] [(0x36,16,16,false,[]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d805 lb,d808 lb,d809 lb,trivial⟩

private theorem d501 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x166aacbc9a68785614132301 :=
  node lb full 0x166aacbc9a68785614132301 0 [(0x38,0,0x166aacbc9a3868785614132301),(0x3a,0,0x3a166aacbc9a68785614132301),(0x3c,0x8c7b59,0x166aacbc9a3868785614132301),(0x4a,0,0x4a166aacbc9a68785614132301),(0x8c,0,0x8c166aacbc9a68785614132301)] [] [(0x46,5,6,false,[5]),(0x6a,4,4,false,[])]
    (by decide +kernel) ⟨d797 lb,d805 lb,d797 lb,d806 lb,d807 lb,trivial⟩

private theorem d500 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cbc3a6a9a68785614132301 :=
  node lb full 0x3cbc3a6a9a68785614132301 0 [(0x34,0,0x343cbc3a6a9a68785614132301),(0x8c,0,0x8c3cbc3a6a9a68785614132301)] [] [(0x36,5,6,false,[3,5]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d803 lb,d804 lb,trivial⟩

private theorem d499 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab496968785614132301 :=
  node lb full 0x9c9bab496968785614132301 0 [(0x38,0,0x9c9bab49693868785614132301),(0x4c,0x9a8a796857,0x6c6b4b8b8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d774 lb,d738 lb,trivial⟩

private theorem d498 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc4a496968785614132301 :=
  node lb full 0xacbc4a496968785614132301 0 [(0x38,0,0xacbc4a49693868785614132301),(0x39,0,0xacbc4a39496968785614132301),(0x3c,0,0x3cacbc4a496968785614132301),(0x89,0x38271605,0xacbc4a39496968785614132301),(0x8c,0x38271605,0x3cacbc4a496968785614132301),(0x9c,0,0x9cacbc4a496968785614132301)] [] []
    (by decide +kernel) ⟨d770 lb,d799 lb,d801 lb,d799 lb,d801 lb,d802 lb,trivial⟩

private theorem d497 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cbc4a496968785614132301 :=
  node lb full 0x9cbc4a496968785614132301 0 [(0x38,0,0x9cbc4a49693868785614132301),(0x9a,0,0x9a9cbc4a496968785614132301)] [] []
    (by decide +kernel) ⟨d769 lb,d800 lb,trivial⟩

private theorem d496 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4a39496968785614132301 :=
  node lb full 0xbc4a39496968785614132301 0 [(0x38,0,0xbc4a3949693868785614132301),(0xac,0,0xacbc4a39496968785614132301)] [] [(0x3a,20,20,true,[10]),(0x3c,16,16,true,[12])]
    (by decide +kernel) ⟨d763 lb,d799 lb,trivial⟩

private theorem d495 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab4a39496968785614132301 :=
  node lb full 0xab4a39496968785614132301 0 [(0x38,0,0xab4a3949693868785614132301)] [] [(0x3c,16,18,true,[12])]
    (by decide +kernel) ⟨d762 lb,trivial⟩

private theorem d494 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a4668785614132301 :=
  node lb full 0x8cacbc9a4668785614132301 0 [(0x38,0,0x3cacbc9a463868785614132301)] [] [(0x48,25,25,false,[]),(0x4a,5,6,false,[4,5]),(0x8a,21,21,false,[])]
    (by decide +kernel) ⟨d756 lb,trivial⟩

private theorem d493 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc9a4668785614132301 :=
  node lb full 0x6cacbc9a4668785614132301 0 [(0x38,0,0x6cacbc9a463868785614132301)] [] [(0x46,25,25,false,[]),(0x4a,5,6,false,[4,5]),(0x6a,20,20,false,[])]
    (by decide +kernel) ⟨d757 lb,trivial⟩

private theorem d492 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6aacbc9a3868785614132301 :=
  node lb full 0x6aacbc9a3868785614132301 0 [(0x16,0,0x166aacbc9a3868785614132301),(0x3c,0,0x6a3cacbc9a3868785614132301),(0x4a,0,0x4a6aacbc9a3868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[]),(0x3a,21,21,true,[10]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d797 lb,d796 lb,d798 lb,trivial⟩

private theorem d491 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4aacbc9a3868785614132301 :=
  node lb full 0x4aacbc9a3868785614132301 0 [(0x3c,0x7b6a59,0x3cacbc9a463868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[]),(0x46,9,10,false,[4,9])]
    (by decide +kernel) ⟨d756 lb,trivial⟩

private theorem d490 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc9a3868785614132301 :=
  node lb full 0x3cacbc9a3868785614132301 0 [(0x34,0,0x343cacbc9a3868785614132301),(0x36,0x7b6a59,0xacbc3b3a9a3868785614132301),(0x3a,0,0xacbc3b3a9a3868785614132301),(0x46,0,0x3cacbc9a463868785614132301),(0x4a,0x7b6a59,0x3cacbc9a463868785614132301),(0x6a,0,0x6a3cacbc9a3868785614132301)] [] []
    (by decide +kernel) ⟨d795 lb,d791 lb,d791 lb,d756 lb,d756 lb,d796 lb,trivial⟩

private theorem d489 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3aacbc9a3868785614132301 :=
  node lb full 0x3aacbc9a3868785614132301 0 [(0x46,0,0x3aacbc9a463868785614132301),(0xac,0,0xacbc3b3a9a3868785614132301)] [] [(0x34,9,10,false,[3,9]),(0x36,9,10,false,[3,9]),(0x4a,16,16,true,[10]),(0x6a,16,16,false,[])]
    (by decide +kernel) ⟨d755 lb,d791 lb,trivial⟩

private theorem d488 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc3a9a3868785614132301 :=
  node lb full 0xacbc3a9a3868785614132301 0 [(0x34,0,0xacbc343a9a3868785614132301),(0x36,0,0xacbc363a9a3868785614132301),(0x3a,0,0xacbc3b3a9a3868785614132301),(0x46,0,0xacbc3a9a463868785614132301),(0x4a,0,0x4aacbc3a9a3868785614132301),(0x6a,0,0x6aacbc3a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d778 lb,d785 lb,d791 lb,d754 lb,d793 lb,d794 lb,trivial⟩

private theorem d487 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc3a9a3868785614132301 :=
  node lb full 0x6cbc3a9a3868785614132301 0 [(0x34,0,0x6cbc343a9a3868785614132301),(0xac,0,0xac6cbc3a9a3868785614132301)] [] [(0x36,5,6,false,[3,5]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d777 lb,d792 lb,trivial⟩

private theorem d486 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3b3a9a3868785614132301 :=
  node lb full 0xbc3b3a9a3868785614132301 0 [(0x46,0,0xbc3b3a9a463868785614132301),(0xac,0,0xacbc3b3a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d751 lb,d791 lb,trivial⟩

private theorem d485 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b3b3a9a3868785614132301 :=
  node lb full 0x6b3b3a9a3868785614132301 0 [(0x4b,0,0x4b6b3b3a9a3868785614132301),(0x4c,0xbcab9a89786756,0x7c3c3bab397989674514132301)] [] [(0x46,5,6,false,[4,5]),(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d790 lb,d647 lb,trivial⟩

private theorem d484 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4b3b3a9a3868785614132301 :=
  node lb full 0x4b3b3a9a3868785614132301 0 [(0x46,0,0x464b3b3a9a3868785614132301),(0x4c,0,0x4c4b3b3a9a3868785614132301),(0x6b,0,0x6b4b3b3a9a3868785614132301),(0x6c,0xbcab9a,0x4c3c3bab693868785614132301),(0xab,0,0xab4b3b3a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d786 lb,d787 lb,d788 lb,d776 lb,d789 lb,trivial⟩

private theorem d483 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc363a9a3868785614132301 :=
  node lb full 0xbc363a9a3868785614132301 0 [(0x46,0,0xbc46363a9a3868785614132301),(0x4c,0xac9b8a796857,0x383cbc3a8a9a78465614132301),(0x6c,0,0x6cbc363a9a3868785614132301),(0xac,0,0xacbc363a9a3868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x3c,5,6,false,[3,5])]
    (by decide +kernel) ⟨d782 lb,d715 lb,d784 lb,d785 lb,trivial⟩

private theorem d482 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b363a9a3868785614132301 :=
  node lb full 0x6b363a9a3868785614132301 0 [(0x4b,0,0x4b6b363a9a3868785614132301),(0x4c,0xbcab9a89786756,0x7c373bab397989674514132301)] [] [(0x34,5,6,false,[3,5]),(0x3c,5,6,false,[3,5]),(0xbc,21,23,true,[12])]
    (by decide +kernel) ⟨d783 lb,d645 lb,trivial⟩

private theorem d481 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x46363a9a3868785614132301 :=
  node lb full 0x46363a9a3868785614132301 0 [(0x4b,0,0x4b46363a9a3868785614132301),(0x4c,0xbc,0x4b46363a9a3868785614132301),(0x6a,0,0x6a46363a9a3868785614132301),(0x6b,0,0x6b46363a9a3868785614132301),(0x6c,0xbc,0x6b46363a9a3868785614132301),(0xbc,0,0xbc46363a9a3868785614132301)] [] [(0x34,20,20,true,[6]),(0x3b,5,6,false,[3,5]),(0x3c,5,6,false,[3,5])]
    (by decide +kernel) ⟨d779 lb,d779 lb,d780 lb,d781 lb,d781 lb,d782 lb,trivial⟩

private theorem d480 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc343a9a3868785614132301 :=
  node lb full 0xbc343a9a3868785614132301 0 [(0x6c,0,0x6cbc343a9a3868785614132301),(0xac,0,0xacbc343a9a3868785614132301)] [] [(0x36,9,10,false,[3,9]),(0x3c,9,10,false,[3,9])]
    (by decide +kernel) ⟨d777 lb,d778 lb,trivial⟩

private theorem d479 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab693868785614132301 :=
  node lb full 0x3c3bab693868785614132301 0 [(0x49,0,0x3c3bab49693868785614132301),(0x4c,0,0x4c3c3bab693868785614132301),(0x9c,0x49271605,0x4c3c3bab693868785614132301)] [] []
    (by decide +kernel) ⟨d772 lb,d776 lb,d776 lb,trivial⟩

private theorem d478 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343bab693868785614132301 :=
  node lb full 0x343bab693868785614132301 0 [(0x49,0,0x49343bab693868785614132301),(0x9c,0xbcab9a897867564a281706,0x3a3cbc7a397989674514132301)] [] [(0x39,10,11,false,[3,10]),(0x3c,10,11,false,[3,10])]
    (by decide +kernel) ⟨d775 lb,d640 lb,trivial⟩

private theorem d477 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab49693868785614132301 :=
  node lb full 0x9bab49693868785614132301 0 [(0x39,0x9b,0x3bab3949693868785614132301),(0x3c,0xbcab9a,0xacbc4a6a393868785614132301),(0x49,0x9a8a796857,0x6b4b8b3a8a9a78465614132301),(0x4c,0xbcab,0x9cbc4a49693868785614132301),(0x9c,0,0x9c9bab49693868785614132301)] [] [(0x34,4,21,false,[1])]
    (by decide +kernel) ⟨d764 lb,d748 lb,d712 lb,d769 lb,d774 lb,trivial⟩

private theorem d476 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab49693868785614132301 :=
  node lb full 0x3bab49693868785614132301 0 [(0x34,0,0x343bab49693868785614132301),(0x39,0,0x3bab3949693868785614132301),(0x3c,0,0x3c3bab49693868785614132301),(0x4c,0xbcab,0x3cbc4a49693868785614132301),(0x9b,0,0x9b3bab49693868785614132301)] [] []
    (by decide +kernel) ⟨d771 lb,d764 lb,d772 lb,d768 lb,d773 lb,trivial⟩

private theorem d475 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4a49693868785614132301 :=
  node lb full 0xbc4a49693868785614132301 0 [(0x39,0,0xbc4a3949693868785614132301),(0x3a,0,0xbc3a4a49693868785614132301),(0x3c,0,0x3cbc4a49693868785614132301),(0x9c,0,0x9cbc4a49693868785614132301),(0xac,0,0xacbc4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d763 lb,d767 lb,d768 lb,d769 lb,d770 lb,trivial⟩

private theorem d474 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab4a49693868785614132301 :=
  node lb full 0xab4a49693868785614132301 0 [(0x39,0,0xab4a3949693868785614132301),(0x3c,0xbcab9a,0xbc4b4a6a393868785614132301),(0x9b,0x9a8a796857,0x6b4b8b3a8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d762 lb,d745 lb,d712 lb,trivial⟩

private theorem d473 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a4a49693868785614132301 :=
  node lb full 0x3a4a49693868785614132301 0 [(0x3b,0,0x3b3a4a49693868785614132301),(0x3c,0xbc,0x3b3a4a49693868785614132301),(0x9a,0,0x9a3a4a49693868785614132301),(0xbc,0,0xbc3a4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d765 lb,d765 lb,d766 lb,d767 lb,trivial⟩

private theorem d472 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3949693868785614132301 :=
  node lb full 0xab3949693868785614132301 0 [(0x3b,0,0x3bab3949693868785614132301),(0x3c,0xbcab,0xbc3a3949693868785614132301),(0x4b,0,0xab4a3949693868785614132301),(0x4c,0xbcab,0xbc4a3949693868785614132301),(0xbc,0xbcac9c8b7a69584736251403,0x6c7c9c6b9bab89474656341201)] [] [(0x34,4,21,false,[1])]
    (by decide +kernel) ⟨d764 lb,d760 lb,d762 lb,d763 lb,d606 lb,trivial⟩

private theorem d471 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a3949693868785614132301 :=
  node lb full 0x4a3949693868785614132301 0 [(0x3a,0,0x3a4a3949693868785614132301),(0x3b,0xab,0x4b3a3949693868785614132301),(0x3c,0xbcab,0x4b3a3949693868785614132301),(0xab,0,0xab4a3949693868785614132301),(0xac,0xbc,0xab4a3949693868785614132301),(0xbc,0,0xbc4a3949693868785614132301)] [] []
    (by decide +kernel) ⟨d761 lb,d758 lb,d758 lb,d762 lb,d762 lb,d763 lb,trivial⟩

private theorem d470 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a3949693868785614132301 :=
  node lb full 0x3a3949693868785614132301 0 [(0x4b,0,0x4b3a3949693868785614132301),(0x4c,0xbc,0x4b3a3949693868785614132301),(0xab,0,0xab3a3949693868785614132301),(0xac,0xbc,0xab3a3949693868785614132301),(0xbc,0,0xbc3a3949693868785614132301)] [] [(0x4a,4,21,false,[1])]
    (by decide +kernel) ⟨d758 lb,d758 lb,d759 lb,d759 lb,d760 lb,trivial⟩

private theorem d469 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a463868785614132301 :=
  node lb full 0xacbc9a463868785614132301 0 [(0x3a,0,0x3aacbc9a463868785614132301),(0x3c,0,0x3cacbc9a463868785614132301),(0x6c,0,0x6cacbc9a463868785614132301)] [] [(0x34,16,16,false,[]),(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d755 lb,d756 lb,d757 lb,trivial⟩

private theorem d468 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a9a463868785614132301 :=
  node lb full 0xbc3a9a463868785614132301 0 [(0x3c,0,0xbc3b3a9a463868785614132301),(0x6a,0,0xbc6a3a9a463868785614132301),(0xac,0,0xacbc3a9a463868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d751 lb,d753 lb,d754 lb,trivial⟩

private theorem d467 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a3a9a463868785614132301 :=
  node lb full 0x6a3a9a463868785614132301 0 [(0x3b,0,0x6a3b3a9a463868785614132301),(0x3c,0xbc,0x6a3b3a9a463868785614132301),(0x6b,0,0x6b6a3a9a463868785614132301),(0x6c,0xbc,0x6b6a3a9a463868785614132301),(0xbc,0,0xbc6a3a9a463868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x36,20,20,false,[]),(0x46,16,16,false,[]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d749 lb,d749 lb,d752 lb,d752 lb,d753 lb,trivial⟩

private theorem d466 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b3a9a463868785614132301 :=
  node lb full 0x3b3a9a463868785614132301 0 [(0x6a,0,0x6a3b3a9a463868785614132301),(0x6b,0,0x6b3b3a9a463868785614132301),(0xbc,0,0xbc3b3a9a463868785614132301)] [] [(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d749 lb,d750 lb,d751 lb,trivial⟩

private theorem d465 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4a6a393868785614132301 :=
  node lb full 0xbc4a6a393868785614132301 0 [(0x4c,0,0xbc4b4a6a393868785614132301),(0x9a,0,0xbc9a4a6a393868785614132301),(0xac,0,0xacbc4a6a393868785614132301)] [] [(0x49,16,21,true,[9]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d745 lb,d747 lb,d748 lb,trivial⟩

private theorem d464 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a4a6a393868785614132301 :=
  node lb full 0x9a4a6a393868785614132301 0 [(0x4b,0,0x9a4b4a6a393868785614132301),(0x4c,0xbc,0x9a4b4a6a393868785614132301),(0x9b,0,0x9b9a4a6a393868785614132301),(0x9c,0xbc,0x9b9a4a6a393868785614132301),(0xbc,0,0xbc9a4a6a393868785614132301)] [] [(0x49,16,21,false,[])]
    (by decide +kernel) ⟨d744 lb,d744 lb,d746 lb,d746 lb,d747 lb,trivial⟩

private theorem d463 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4b4a6a393868785614132301 :=
  node lb full 0x4b4a6a393868785614132301 0 [(0x9a,0,0x9a4b4a6a393868785614132301),(0xbc,0,0xbc4b4a6a393868785614132301)] [] [(0x9b,16,21,true,[11]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d744 lb,d745 lb,trivial⟩

private theorem d462 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab6946393868785614132301 :=
  node lb full 0xab6946393868785614132301 0 [(0x6b,0,0x6bab6946393868785614132301),(0x6c,0xbcab,0xbc6a6946393868785614132301),(0xbc,0xbcac9c8b7a69584736251403,0x9c796c6b9bab89474656341201)] [] [(0x46,16,16,false,[]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d743 lb,d742 lb,d602 lb,trivial⟩

private theorem d461 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a6946393868785614132301 :=
  node lb full 0x6a6946393868785614132301 0 [(0xab,0,0xab6a6946393868785614132301),(0xac,0xbc,0xab6a6946393868785614132301),(0xbc,0,0xbc6a6946393868785614132301)] [] [(0x4a,16,16,false,[]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d741 lb,d741 lb,d742 lb,trivial⟩

private theorem d460 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c8cbc8a9a78465614132301 :=
  node lb full 0x6c8cbc8a9a78465614132301 0 [(0x3a,0,0x6c8cbc3a8a9a78465614132301)] [] [(0x46,27,27,false,[]),(0x48,7,8,false,[4,7]),(0x68,20,20,false,[])]
    (by decide +kernel) ⟨d717 lb,trivial⟩

private theorem d459 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c8cbc8a9a78465614132301 :=
  node lb full 0x3c8cbc8a9a78465614132301 0 [(0x6a,0,0x3c8cbc6a8a9a78465614132301)] [] [(0x34,4,27,false,[1]),(0x38,16,16,false,[]),(0x48,7,8,false,[4,7])]
    (by decide +kernel) ⟨d736 lb,trivial⟩

private theorem d458 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b8b8a9a78465614132301 :=
  node lb full 0x6c6b8b8a9a78465614132301 0 [(0x3a,0,0x6c6b8b3a8a9a78465614132301),(0x3c,0,0x3c6c6b8b8a9a78465614132301),(0x4c,0,0x4c6c6b8b8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d713 lb,d739 lb,d740 lb,trivial⟩

private theorem d457 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b4b8b8a9a78465614132301 :=
  node lb full 0x6b4b8b8a9a78465614132301 0 [(0x3a,0,0x6b4b8b3a8a9a78465614132301),(0x6c,0,0x6c6b4b8b8a9a78465614132301)] [] [(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d712 lb,d738 lb,trivial⟩

private theorem d456 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b4b8b8a9a78465614132301 :=
  node lb full 0x3b4b8b8a9a78465614132301 0 [(0x3c,0,0x3c3b4b8b8a9a78465614132301),(0x6a,0,0x3b4b8b6a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d737 lb,d733 lb,trivial⟩

private theorem d455 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc6a8a9a78465614132301 :=
  node lb full 0x8cbc6a8a9a78465614132301 0 [(0x3c,0,0x3c8cbc6a8a9a78465614132301)] [] [(0x46,23,23,false,[]),(0x48,7,8,false,[4,7]),(0x68,20,20,false,[])]
    (by decide +kernel) ⟨d736 lb,trivial⟩

private theorem d454 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc6a8a9a78465614132301 :=
  node lb full 0x6cbc6a8a9a78465614132301 0 [(0x46,0,0x466cbc6a8a9a78465614132301),(0x48,0,0x6cbc6a488a9a78465614132301),(0x68,0,0x686cbc6a8a9a78465614132301)] [] [(0x3c,7,25,false,[7])]
    (by decide +kernel) ⟨d734 lb,d724 lb,d735 lb,trivial⟩

private theorem d453 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4b8b6a8a9a78465614132301 :=
  node lb full 0x4b8b6a8a9a78465614132301 0 [(0x3b,0,0x3b4b8b6a8a9a78465614132301),(0x6c,0xbc,0x4c8c6b6a8a9a78465614132301)] [] [(0x46,23,23,false,[]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d733 lb,d732 lb,trivial⟩

private theorem d452 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c6b6a8a9a78465614132301 :=
  node lb full 0x8c6b6a8a9a78465614132301 0 [(0x3b,0,0x8c3b6b6a8a9a78465614132301),(0x4c,0,0x4c8c6b6a8a9a78465614132301)] [] [(0x4b,21,21,true,[11]),(0xbc,23,23,true,[12])]
    (by decide +kernel) ⟨d731 lb,d732 lb,trivial⟩

private theorem d451 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b6b6a8a9a78465614132301 :=
  node lb full 0x3b6b6a8a9a78465614132301 0 [(0x3c,0,0x3c3b6b6a8a9a78465614132301),(0x48,0,0x3b6b6a488a9a78465614132301),(0x4c,0xbcab9a8978,0x3c6c6b9bab8947465614132301),(0x8c,0,0x8c3b6b6a8a9a78465614132301)] [] [(0x34,4,23,false,[1]),(0x38,16,18,false,[])]
    (by decide +kernel) ⟨d730 lb,d721 lb,d692 lb,d731 lb,trivial⟩

private theorem d450 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc488a9a78465614132301 :=
  node lb full 0x8cbc488a9a78465614132301 0 [(0x3a,0,0x8cbc483a8a9a78465614132301),(0x3c,0,0x3c8cbc488a9a78465614132301),(0x6a,0,0x8cbc6a488a9a78465614132301),(0x6c,0,0x6c8cbc488a9a78465614132301),(0xac,0,0xac8cbc488a9a78465614132301)] [] [(0x48,27,27,true,[12])]
    (by decide +kernel) ⟨d711 lb,d727 lb,d725 lb,d728 lb,d729 lb,trivial⟩

private theorem d449 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b8b488a9a78465614132301 :=
  node lb full 0x6b8b488a9a78465614132301 0 [(0x3a,0,0x6b8b483a8a9a78465614132301)] [] [(0x4c,5,6,false,[4,5]),(0x6c,20,21,true,[12])]
    (by decide +kernel) ⟨d709 lb,trivial⟩

private theorem d448 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b8b488a9a78465614132301 :=
  node lb full 0x3b8b488a9a78465614132301 0 [(0x3c,0,0x3c3b8b488a9a78465614132301),(0x6a,0,0x3b8b6a488a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d726 lb,d723 lb,trivial⟩

private theorem d447 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a488a9a78465614132301 :=
  node lb full 0xbc6a488a9a78465614132301 0 [(0x68,0,0xbc686a488a9a78465614132301),(0x6c,0,0x6cbc6a488a9a78465614132301),(0x8c,0,0x8cbc6a488a9a78465614132301)] [] [(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d720 lb,d724 lb,d725 lb,trivial⟩

private theorem d446 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b6a488a9a78465614132301 :=
  node lb full 0x8b6a488a9a78465614132301 0 [(0x3b,0,0x3b8b6a488a9a78465614132301),(0x6c,0xbc,0x8c6b6a488a9a78465614132301)] [] [(0x4c,5,6,false,[4,5]),(0x6b,21,21,true,[11]),(0xbc,20,21,true,[12])]
    (by decide +kernel) ⟨d723 lb,d722 lb,trivial⟩

private theorem d445 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b6a488a9a78465614132301 :=
  node lb full 0x6b6a488a9a78465614132301 0 [(0x3b,0,0x3b6b6a488a9a78465614132301),(0x8c,0,0x8c6b6a488a9a78465614132301)] [] [(0x4c,5,6,false,[4,5]),(0x8b,21,21,true,[11]),(0xbc,20,23,true,[12])]
    (by decide +kernel) ⟨d721 lb,d722 lb,trivial⟩

private theorem d444 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x686a488a9a78465614132301 :=
  node lb full 0x686a488a9a78465614132301 0 [(0x38,0,0x38686a488a9a78465614132301),(0x6b,0,0x6b686a488a9a78465614132301),(0x6c,0xbc,0x6b686a488a9a78465614132301),(0xbc,0,0xbc686a488a9a78465614132301)] [] [(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5]),(0x8b,21,21,true,[11]),(0x8c,21,21,true,[12])]
    (by decide +kernel) ⟨d718 lb,d719 lb,d719 lb,d720 lb,trivial⟩

private theorem d443 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc3a8a9a78465614132301 :=
  node lb full 0x8cbc3a8a9a78465614132301 0 [(0x6c,0,0x6c8cbc3a8a9a78465614132301)] [] [(0x34,4,23,false,[1]),(0x38,16,16,false,[]),(0x48,7,8,false,[4,7])]
    (by decide +kernel) ⟨d717 lb,trivial⟩

private theorem d442 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cbc3a8a9a78465614132301 :=
  node lb full 0x3cbc3a8a9a78465614132301 0 [(0x34,0,0x343cbc3a8a9a78465614132301),(0x38,0,0x383cbc3a8a9a78465614132301),(0x48,0,0x3cbc483a8a9a78465614132301),(0x6c,0,0x6c3cbc3a8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d714 lb,d715 lb,d710 lb,d716 lb,trivial⟩

private theorem d441 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b8b3a8a9a78465614132301 :=
  node lb full 0x6b8b3a8a9a78465614132301 0 [(0x3c,0xbc,0x6c8c3b3a8a9a78465614132301),(0x46,0,0x6b4b8b3a8a9a78465614132301),(0x4c,0xbcab9a8978,0x6c9c3b9bab8947465614132301),(0x6c,0,0x6c6b8b3a8a9a78465614132301)] [] [(0x34,4,23,false,[1]),(0x36,16,11,false,[8])]
    (by decide +kernel) ⟨d706 lb,d712 lb,d690 lb,d713 lb,trivial⟩

private theorem d440 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4b8b3a8a9a78465614132301 :=
  node lb full 0x4b8b3a8a9a78465614132301 0 [(0x3c,0xbc,0x4c8c3b3a8a9a78465614132301),(0x6b,0,0x6b4b8b3a8a9a78465614132301)] [] [(0x34,5,6,false,[3,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d705 lb,d712 lb,trivial⟩

private theorem d439 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc483a8a9a78465614132301 :=
  node lb full 0xbc483a8a9a78465614132301 0 [(0x38,0,0xbc38483a8a9a78465614132301),(0x3c,0,0x3cbc483a8a9a78465614132301),(0x8c,0,0x8cbc483a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d708 lb,d710 lb,d711 lb,trivial⟩

private theorem d438 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b483a8a9a78465614132301 :=
  node lb full 0x8b483a8a9a78465614132301 0 [(0x3c,0xbc,0x8c483b3a8a9a78465614132301),(0x6b,0,0x6b8b483a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x3b,21,21,true,[6,11]),(0x4c,5,6,false,[4,5]),(0xbc,20,21,true,[6,12])]
    (by decide +kernel) ⟨d702 lb,d709 lb,trivial⟩

private theorem d437 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x38483a8a9a78465614132301 :=
  node lb full 0x38483a8a9a78465614132301 0 [(0x3b,0,0x3b38483a8a9a78465614132301),(0x3c,0xbc,0x3b38483a8a9a78465614132301),(0xbc,0,0xbc38483a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5]),(0x68,5,23,false,[5]),(0x8b,21,21,true,[6,11]),(0x8c,21,21,true,[6,12])]
    (by decide +kernel) ⟨d707 lb,d707 lb,d708 lb,trivial⟩

private theorem d436 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c3b3a8a9a78465614132301 :=
  node lb full 0x8c3b3a8a9a78465614132301 0 [(0x4c,0,0x4c8c3b3a8a9a78465614132301),(0x6b,0,0x8c6b3b3a8a9a78465614132301),(0x6c,0,0x6c8c3b3a8a9a78465614132301)] [] [(0x4b,16,23,true,[11]),(0xbc,23,23,true,[12])]
    (by decide +kernel) ⟨d705 lb,d704 lb,d706 lb,trivial⟩

private theorem d435 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b3b3a8a9a78465614132301 :=
  node lb full 0x6b3b3a8a9a78465614132301 0 [(0x48,0,0x6b483b3a8a9a78465614132301),(0x4c,0xbcab9a8978,0x6c3c3b9bab8947465614132301),(0x6c,0,0x6c6b3b3a8a9a78465614132301),(0x8c,0,0x8c6b3b3a8a9a78465614132301)] [] [(0x46,16,23,false,[]),(0x68,16,18,false,[])]
    (by decide +kernel) ⟨d701 lb,d687 lb,d703 lb,d704 lb,trivial⟩

private theorem d434 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x483b3a8a9a78465614132301 :=
  node lb full 0x483b3a8a9a78465614132301 0 [(0x6b,0,0x6b483b3a8a9a78465614132301),(0x8c,0,0x8c483b3a8a9a78465614132301)] [] [(0x4b,16,16,false,[]),(0x4c,5,6,false,[4,5]),(0x8b,21,21,true,[6,11]),(0xbc,16,23,true,[12])]
    (by decide +kernel) ⟨d701 lb,d702 lb,trivial⟩

private theorem d433 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a4878465614132301 :=
  node lb full 0x8cacbc9a4878465614132301 0 [] [] [(0x48,25,25,false,[]),(0x4a,5,6,false,[4,5]),(0x8a,23,23,false,[])]
    (by decide +kernel) trivial

private theorem d432 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc9a4878465614132301 :=
  node lb full 0x6cacbc9a4878465614132301 0 [] [] [(0x46,25,25,false,[]),(0x4a,5,6,false,[4,5]),(0x6a,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d431 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc9a4878465614132301 :=
  node lb full 0x3cacbc9a4878465614132301 0 [] [] [(0x34,5,6,false,[3,5]),(0x3a,16,16,false,[]),(0x4a,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d430 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c9c9bab8947465614132301 :=
  node lb full 0x7c9c9bab8947465614132301 0 [(0x3b,0,0x7c9c3b9bab8947465614132301),(0x3c,0,0x3c7c9c9bab8947465614132301),(0x6b,0,0x7c9c6b9bab8947465614132301),(0x6c,0,0x6c7c9c9bab8947465614132301),(0xbc,0,0xbc7c9c9bab8947465614132301)] [] []
    (by decide +kernel) ⟨d691 lb,d698 lb,d695 lb,d699 lb,d700 lb,trivial⟩

private theorem d429 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c9c9bab8947465614132301 :=
  node lb full 0x6c9c9bab8947465614132301 0 [(0x3b,0,0x6c9c3b9bab8947465614132301),(0x67,0,0x676c9c9bab8947465614132301)] [] []
    (by decide +kernel) ⟨d690 lb,d697 lb,trivial⟩

private theorem d428 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x69799bab8947465614132301 :=
  node lb full 0x69799bab8947465614132301 0 [(0x3b,0,0x69793b9bab8947465614132301)] [] [(0x67,20,20,false,[]),(0x6c,20,21,true,[12]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d689 lb,trivial⟩

private theorem d427 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39799bab8947465614132301 :=
  node lb full 0x39799bab8947465614132301 0 [(0x3c,0,0x3c39799bab8947465614132301),(0x6b,0,0x39796b9bab8947465614132301)] [] [(0x37,16,16,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d696 lb,d694 lb,trivial⟩

private theorem d426 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c6b9bab8947465614132301 :=
  node lb full 0x9c6b9bab8947465614132301 0 [(0x7c,0,0x7c9c6b9bab8947465614132301)] [] [(0x67,21,21,true,[7]),(0x6c,24,24,true,[12])]
    (by decide +kernel) ⟨d695 lb,trivial⟩

private theorem d425 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x796b9bab8947465614132301 :=
  node lb full 0x796b9bab8947465614132301 0 [(0x39,0,0x39796b9bab8947465614132301),(0x6c,0,0x796c6b9bab8947465614132301)] [] [(0x67,20,20,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d694 lb,d693 lb,trivial⟩

private theorem d424 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b9bab8947465614132301 :=
  node lb full 0x6c6b9bab8947465614132301 0 [(0x3c,0,0x3c6c6b9bab8947465614132301),(0x79,0,0x796c6b9bab8947465614132301)] [] [(0x7c,20,20,true,[12]),(0x9c,20,20,false,[])]
    (by decide +kernel) ⟨d692 lb,d693 lb,trivial⟩

private theorem d423 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c3b9bab8947465614132301 :=
  node lb full 0x9c3b9bab8947465614132301 0 [(0x37,0,0x9c373b9bab8947465614132301),(0x6c,0,0x6c9c3b9bab8947465614132301),(0x7c,0,0x7c9c3b9bab8947465614132301)] [] [(0x3c,16,12,false,[9])]
    (by decide +kernel) ⟨d686 lb,d690 lb,d691 lb,trivial⟩

private theorem d422 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x793b9bab8947465614132301 :=
  node lb full 0x793b9bab8947465614132301 0 [(0x3c,0,0x793c3b9bab8947465614132301),(0x69,0,0x69793b9bab8947465614132301)] [] [(0x37,16,16,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d688 lb,d689 lb,trivial⟩

private theorem d421 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b9bab8947465614132301 :=
  node lb full 0x3c3b9bab8947465614132301 0 [(0x6c,0,0x6c3c3b9bab8947465614132301),(0x79,0,0x793c3b9bab8947465614132301)] [] [(0x7c,16,16,true,[12]),(0x9c,16,16,false,[])]
    (by decide +kernel) ⟨d687 lb,d688 lb,trivial⟩

private theorem d420 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x373b9bab8947465614132301 :=
  node lb full 0x373b9bab8947465614132301 0 [(0x39,0,0x39373b9bab8947465614132301),(0x3c,0,0x3c373b9bab8947465614132301),(0x9c,0,0x9c373b9bab8947465614132301)] [] [(0x67,0,18,false,[0])]
    (by decide +kernel) ⟨d684 lb,d685 lb,d686 lb,trivial⟩

private theorem d419 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b7bab798947465614132301 :=
  node lb full 0x6b7bab798947465614132301 0 [(0x39,0,0x6b7bab39798947465614132301),(0x6c,0,0x6c6b7bab798947465614132301)] [] [(0x67,20,20,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d673 lb,d683 lb,trivial⟩

private theorem d418 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b7bab798947465614132301 :=
  node lb full 0x3b7bab798947465614132301 0 [(0x3c,0,0x3c3b7bab798947465614132301),(0x69,0,0x3b7bab69798947465614132301)] [] [(0x37,16,16,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d682 lb,d676 lb,trivial⟩

private theorem d417 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7a798947465614132301 :=
  node lb full 0xacbc7a798947465614132301 0 [(0x39,0,0xacbc7a39798947465614132301),(0x3c,0,0x3cacbc7a798947465614132301),(0x69,0,0xacbc7a69798947465614132301),(0x6c,0,0x6cacbc7a798947465614132301),(0x9c,0,0x9cacbc7a798947465614132301)] [] []
    (by decide +kernel) ⟨d670 lb,d679 lb,d675 lb,d680 lb,d681 lb,trivial⟩

private theorem d416 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6bab7a798947465614132301 :=
  node lb full 0x6bab7a798947465614132301 0 [(0x39,0,0x6bab7a39798947465614132301),(0x6c,0,0x6c6bab7a798947465614132301)] [] []
    (by decide +kernel) ⟨d668 lb,d678 lb,trivial⟩

private theorem d415 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab7a798947465614132301 :=
  node lb full 0x3bab7a798947465614132301 0 [(0x3c,0,0x3c3bab7a798947465614132301),(0x69,0,0x3bab7a69798947465614132301)] [] []
    (by decide +kernel) ⟨d677 lb,d674 lb,trivial⟩

private theorem d414 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab69798947465614132301 :=
  node lb full 0x7bab69798947465614132301 0 [(0x3b,0,0x3b7bab69798947465614132301)] [] [(0x67,20,20,false,[]),(0x6c,20,21,true,[12]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d676 lb,trivial⟩

private theorem d413 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7a69798947465614132301 :=
  node lb full 0xbc7a69798947465614132301 0 [(0xac,0,0xacbc7a69798947465614132301)] [] [(0x6a,23,23,true,[10]),(0x6c,21,21,true,[12])]
    (by decide +kernel) ⟨d675 lb,trivial⟩

private theorem d412 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7a69798947465614132301 :=
  node lb full 0xab7a69798947465614132301 0 [(0x3b,0,0x3bab7a69798947465614132301)] [] [(0x6c,20,21,true,[12])]
    (by decide +kernel) ⟨d674 lb,trivial⟩

private theorem d411 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab39798947465614132301 :=
  node lb full 0x7bab39798947465614132301 0 [(0x3c,0xbcab,0x7cbc3a39798947465614132301),(0x6b,0,0x6b7bab39798947465614132301)] [] [(0x37,16,16,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d667 lb,d673 lb,trivial⟩

private theorem d410 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab39798947465614132301 :=
  node lb full 0x3bab39798947465614132301 0 [(0x37,0,0x373bab39798947465614132301),(0x3c,0,0x3c3bab39798947465614132301),(0x7c,0xbcab,0x3cbc7a39798947465614132301)] [] [(0x6b,0,18,false,[0])]
    (by decide +kernel) ⟨d671 lb,d672 lb,d669 lb,trivial⟩

private theorem d409 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7a39798947465614132301 :=
  node lb full 0xbc7a39798947465614132301 0 [(0x3c,0,0x3cbc7a39798947465614132301),(0xac,0,0xacbc7a39798947465614132301)] [] [(0x3a,16,10,false,[7])]
    (by decide +kernel) ⟨d669 lb,d670 lb,trivial⟩

private theorem d408 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7a39798947465614132301 :=
  node lb full 0xab7a39798947465614132301 0 [(0x3c,0xbcab,0xbc7b3a39798947465614132301),(0x6b,0,0x6bab7a39798947465614132301)] [] []
    (by decide +kernel) ⟨d666 lb,d668 lb,trivial⟩

private theorem d407 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a39798947465614132301 :=
  node lb full 0xbc3a39798947465614132301 0 [(0x6a,0,0xbc6a3a39798947465614132301),(0x7c,0,0x7cbc3a39798947465614132301)] [] [(0x7a,16,16,false,[]),(0xac,16,16,true,[12])]
    (by decide +kernel) ⟨d665 lb,d667 lb,trivial⟩

private theorem d406 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7b3a39798947465614132301 :=
  node lb full 0x7b3a39798947465614132301 0 [(0x6a,0,0x7b6a3a39798947465614132301),(0xbc,0,0xbc7b3a39798947465614132301)] [] [(0xab,21,21,true,[6,11]),(0xac,16,23,true,[12])]
    (by decide +kernel) ⟨d664 lb,d666 lb,trivial⟩

private theorem d405 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a3a39798947465614132301 :=
  node lb full 0x6a3a39798947465614132301 0 [(0x6b,0,0x6b6a3a39798947465614132301),(0x6c,0xbc,0x6b6a3a39798947465614132301),(0x7b,0,0x7b6a3a39798947465614132301),(0x7c,0xbc,0x7b6a3a39798947465614132301),(0xbc,0,0xbc6a3a39798947465614132301)] [] [(0x67,16,18,false,[])]
    (by decide +kernel) ⟨d663 lb,d663 lb,d664 lb,d664 lb,d665 lb,trivial⟩

private theorem d404 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a7847465614132301 :=
  node lb full 0x8cacbc9a7847465614132301 0 [] [] [(0x8a,23,23,false,[])]
    (by decide +kernel) trivial

private theorem d403 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc9a7847465614132301 :=
  node lb full 0x6cacbc9a7847465614132301 0 [] [] [(0x6a,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d402 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc9a7847465614132301 :=
  node lb full 0x3cacbc9a7847465614132301 0 [] [] [(0x3a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d401 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5b7bab7989674514132301 :=
  node lb full 0x5c5b7bab7989674514132301 0 [(0x39,0,0x5c5b7bab397989674514132301)] [] [(0x7c,20,20,false,[])]
    (by decide +kernel) ⟨d650 lb,trivial⟩

private theorem d400 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3b7bab7989674514132301 :=
  node lb full 0x3c3b7bab7989674514132301 0 [(0x59,0,0x3c3b7bab597989674514132301)] [] [(0x7c,16,16,false,[])]
    (by decide +kernel) ⟨d662 lb,trivial⟩

private theorem d399 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5cacbc7a7989674514132301 :=
  node lb full 0x5cacbc7a7989674514132301 0 [(0x39,0,0x5cacbc7a397989674514132301)] [] [(0x5a,20,20,false,[])]
    (by decide +kernel) ⟨d642 lb,trivial⟩

private theorem d398 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cacbc7a7989674514132301 :=
  node lb full 0x3cacbc7a7989674514132301 0 [(0x59,0,0x3cacbc7a597989674514132301)] [] [(0x3a,16,16,false,[])]
    (by decide +kernel) ⟨d655 lb,trivial⟩

private theorem d397 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab7a7989674514132301 :=
  node lb full 0x5c5bab7a7989674514132301 0 [(0x39,0,0x5c5bab7a397989674514132301)] [] []
    (by decide +kernel) ⟨d639 lb,trivial⟩

private theorem d396 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b7bab597989674514132301 :=
  node lb full 0x3b7bab597989674514132301 0 [(0x35,0,0x355b7bab397989674514132301),(0x3c,0,0x3c3b7bab597989674514132301),(0x5c,0xbcab,0x3c7cbc5a597989674514132301)] [] [(0x37,16,16,false,[]),(0x57,20,20,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d649 lb,d662 lb,d652 lb,trivial⟩

private theorem d395 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5c5bab597989674514132301 :=
  node lb full 0x5c5bab597989674514132301 0 [(0x3b,0,0x5c3b5bab597989674514132301),(0x7c,0,0x7c5c5bab597989674514132301)] [] []
    (by decide +kernel) ⟨d658 lb,d661 lb,trivial⟩

private theorem d394 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x575bab597989674514132301 :=
  node lb full 0x575bab597989674514132301 0 [(0x37,0,0x37575bab597989674514132301),(0x3b,0,0x573b5bab597989674514132301),(0x7c,0,0x7c575bab597989674514132301)] [] [(0x5c,6,7,false,[5,6])]
    (by decide +kernel) ⟨d659 lb,d657 lb,d660 lb,trivial⟩

private theorem d393 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b5bab597989674514132301 :=
  node lb full 0x3b5bab597989674514132301 0 [(0x3c,0,0x3c3b5bab597989674514132301),(0x57,0,0x573b5bab597989674514132301),(0x5c,0,0x5c3b5bab597989674514132301),(0x7c,0xbcab,0x3c5cbc7a597989674514132301)] [] [(0x35,16,16,false,[]),(0x37,16,18,false,[])]
    (by decide +kernel) ⟨d656 lb,d657 lb,d658 lb,d653 lb,trivial⟩

private theorem d392 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7a597989674514132301 :=
  node lb full 0xacbc7a597989674514132301 0 [(0x3c,0,0x3cacbc7a597989674514132301)] [] [(0x5a,20,10,false,[7])]
    (by decide +kernel) ⟨d655 lb,trivial⟩

private theorem d391 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5cbc7a597989674514132301 :=
  node lb full 0x5cbc7a597989674514132301 0 [(0x3c,0,0x3c5cbc7a597989674514132301),(0x5a,0,0x5a5cbc7a597989674514132301)] [] []
    (by decide +kernel) ⟨d653 lb,d654 lb,trivial⟩

private theorem d390 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab7a597989674514132301 :=
  node lb full 0x3bab7a597989674514132301 0 [(0x35,0,0x355bab7a397989674514132301),(0x3c,0xbcab4b35281706,0x3cbc7b5a597989674514132301),(0x5c,0xbcab,0x3cbc7b5a597989674514132301)] [] []
    (by decide +kernel) ⟨d638 lb,d651 lb,d651 lb,trivial⟩

private theorem d389 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7cbc5a597989674514132301 :=
  node lb full 0x7cbc5a597989674514132301 0 [(0x3c,0,0x3c7cbc5a597989674514132301)] [] [(0x7a,20,20,false,[])]
    (by decide +kernel) ⟨d652 lb,trivial⟩

private theorem d388 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7b5a597989674514132301 :=
  node lb full 0xbc7b5a597989674514132301 0 [(0x3c,0,0x3cbc7b5a597989674514132301)] [] []
    (by decide +kernel) ⟨d651 lb,trivial⟩

private theorem d387 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b7bab397989674514132301 :=
  node lb full 0x5b7bab397989674514132301 0 [(0x35,0,0x355b7bab397989674514132301),(0x3c,0xbcab,0x5c7cbc3a397989674514132301),(0x5c,0,0x5c5b7bab397989674514132301)] [] [(0x37,16,16,false,[]),(0x57,20,20,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d649 lb,d637 lb,d650 lb,trivial⟩

private theorem d386 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b3bab397989674514132301 :=
  node lb full 0x5b3bab397989674514132301 0 [(0x37,0,0x5b373bab397989674514132301),(0x3c,0,0x5b3c3bab397989674514132301),(0x5c,0,0x5c5b3bab397989674514132301),(0x7c,0xbcab,0x5c3cbc7a397989674514132301)] [] [(0x35,20,20,false,[]),(0x57,16,18,false,[])]
    (by decide +kernel) ⟨d644 lb,d646 lb,d648 lb,d641 lb,trivial⟩

private theorem d385 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3c3bab397989674514132301 :=
  node lb full 0x3c3bab397989674514132301 0 [(0x5b,0,0x5b3c3bab397989674514132301),(0x7c,0,0x7c3c3bab397989674514132301)] [] []
    (by decide +kernel) ⟨d646 lb,d647 lb,trivial⟩

private theorem d384 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x373bab397989674514132301 :=
  node lb full 0x373bab397989674514132301 0 [(0x57,0,0x57373bab397989674514132301),(0x5b,0,0x5b373bab397989674514132301),(0x7c,0,0x7c373bab397989674514132301)] [] [(0x3c,6,7,false,[3,6])]
    (by decide +kernel) ⟨d643 lb,d644 lb,d645 lb,trivial⟩

private theorem d383 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7a397989674514132301 :=
  node lb full 0xacbc7a397989674514132301 0 [(0x5c,0,0x5cacbc7a397989674514132301)] [] [(0x3a,16,10,false,[7])]
    (by decide +kernel) ⟨d642 lb,trivial⟩

private theorem d382 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3cbc7a397989674514132301 :=
  node lb full 0x3cbc7a397989674514132301 0 [(0x3a,0,0x3a3cbc7a397989674514132301),(0x5c,0,0x5c3cbc7a397989674514132301)] [] []
    (by decide +kernel) ⟨d640 lb,d641 lb,trivial⟩

private theorem d381 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab7a397989674514132301 :=
  node lb full 0x5bab7a397989674514132301 0 [(0x35,0,0x355bab7a397989674514132301),(0x3c,0xbcab,0x5cbc7b3a397989674514132301),(0x5c,0,0x5c5bab7a397989674514132301)] [] []
    (by decide +kernel) ⟨d638 lb,d636 lb,d639 lb,trivial⟩

private theorem d380 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7cbc3a397989674514132301 :=
  node lb full 0x7cbc3a397989674514132301 0 [(0x5c,0,0x5c7cbc3a397989674514132301)] [] [(0x7a,16,16,false,[])]
    (by decide +kernel) ⟨d637 lb,trivial⟩

private theorem d379 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7b3a397989674514132301 :=
  node lb full 0xbc7b3a397989674514132301 0 [(0x5c,0,0x5cbc7b3a397989674514132301)] [] []
    (by decide +kernel) ⟨d636 lb,trivial⟩

private theorem d378 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x466cbc6a8a9a784656341201 :=
  node lb full 0x466cbc6a8a9a784656341201 0 [(0x2c,0,0x462c6cbc6a8a9a784656341201),(0x68,0,0x68466cbc6a8a9a784656341201)] [] [(0x48,3,4,false,[3,4])]
    (by decide +kernel) ⟨d634 lb,d635 lb,trivial⟩

private theorem d377 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c6cbc6a8a9a784656341201 :=
  node lb full 0x2c6cbc6a8a9a784656341201 0 [(0x24,0,0x242c6cbc6a8a9a784656341201),(0x28,0x594837,0x242c6cbc6a8a9a784656341201),(0x46,0,0x462c6cbc6a8a9a784656341201),(0x48,0,0x2c6cbc6a488a9a784656341201),(0x68,0x68594837,0x462c6cbc6a8a9a784656341201)] [] [(0x26,16,16,false,[])]
    (by decide +kernel) ⟨d633 lb,d633 lb,d634 lb,d623 lb,d634 lb,trivial⟩

private theorem d376 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c2b6b6a8a9a784656341201 :=
  node lb full 0x2c2b6b6a8a9a784656341201 0 [(0x48,0,0x2c2b6b6a488a9a784656341201),(0x4c,0,0x4c2c2b6b6a8a9a784656341201),(0x8c,0x594837,0x4c2c2b6b6a8a9a784656341201)] [] []
    (by decide +kernel) ⟨d617 lb,d632 lb,d632 lb,trivial⟩

private theorem d375 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x242b6b6a8a9a784656341201 :=
  node lb full 0x242b6b6a8a9a784656341201 0 [(0x48,0,0x48242b6b6a8a9a784656341201),(0x4c,0,0x4c242b6b6a8a9a784656341201),(0x8c,0xbcab9a89785a4938,0x292c6c6b9bab89474656341201)] [] [(0x28,3,4,false,[2,3]),(0x2c,3,4,false,[2,3])]
    (by decide +kernel) ⟨d630 lb,d631 lb,d599 lb,trivial⟩

private theorem d374 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c8cbc488a9a784656341201 :=
  node lb full 0x6c8cbc488a9a784656341201 0 [(0x6a,0,0x6c8cbc6a488a9a784656341201)] [] [(0x48,27,27,false,[]),(0x68,19,19,false,[])]
    (by decide +kernel) ⟨d628 lb,trivial⟩

private theorem d373 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c8cbc488a9a784656341201 :=
  node lb full 0x2c8cbc488a9a784656341201 0 [(0x6a,0,0x2c8cbc6a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x28,16,16,false,[]),(0x48,27,27,false,[])]
    (by decide +kernel) ⟨d626 lb,trivial⟩

private theorem d372 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c2b8b488a9a784656341201 :=
  node lb full 0x2c2b8b488a9a784656341201 0 [(0x6a,0,0x2c2b8b6a488a9a784656341201),(0x6c,0,0x6c2c2b8b488a9a784656341201),(0xac,0x6a5937,0x6c2c2b8b488a9a784656341201)] [] [(0x4c,16,16,false,[])]
    (by decide +kernel) ⟨d622 lb,d629 lb,d629 lb,trivial⟩

private theorem d371 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc6a488a9a784656341201 :=
  node lb full 0x8cbc6a488a9a784656341201 0 [(0x2c,0,0x2c8cbc6a488a9a784656341201),(0x68,0,0x688cbc6a488a9a784656341201),(0x6c,0,0x6c8cbc6a488a9a784656341201)] [] [(0x48,27,27,true,[12])]
    (by decide +kernel) ⟨d626 lb,d627 lb,d628 lb,trivial⟩

private theorem d370 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc6a488a9a784656341201 :=
  node lb full 0x6cbc6a488a9a784656341201 0 [(0x2c,0,0x2c6cbc6a488a9a784656341201),(0x68,0,0x686cbc6a488a9a784656341201),(0x8c,0,0x8c6cbc6a488a9a784656341201)] [] [(0x46,27,27,true,[12])]
    (by decide +kernel) ⟨d623 lb,d624 lb,d625 lb,trivial⟩

private theorem d369 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2b8b6a488a9a784656341201 :=
  node lb full 0x2b8b6a488a9a784656341201 0 [(0x26,0,0x262b8b6a488a9a784656341201),(0x2c,0,0x2c2b8b6a488a9a784656341201),(0x6c,0xbc,0x2c8c6b6a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d621 lb,d622 lb,d619 lb,trivial⟩

private theorem d368 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8c6b6a488a9a784656341201 :=
  node lb full 0x8c6b6a488a9a784656341201 0 [(0x2b,0,0x8c2b6b6a488a9a784656341201),(0x2c,0,0x2c8c6b6a488a9a784656341201),(0xbc,0,0xbc8c6b6a488a9a784656341201)] [] []
    (by decide +kernel) ⟨d618 lb,d619 lb,d620 lb,trivial⟩

private theorem d367 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2b6b6a488a9a784656341201 :=
  node lb full 0x2b6b6a488a9a784656341201 0 [(0x28,0,0x282b6b6a488a9a784656341201),(0x2c,0,0x2c2b6b6a488a9a784656341201),(0x8c,0,0x8c2b6b6a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d616 lb,d617 lb,d618 lb,trivial⟩

private theorem d366 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc686a488a9a784656341201 :=
  node lb full 0xbc686a488a9a784656341201 0 [(0x28,0,0xbc28686a488a9a784656341201),(0x6c,0,0x6cbc686a488a9a784656341201),(0x8c,0,0x8cbc686a488a9a784656341201)] [] [(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d611 lb,d614 lb,d615 lb,trivial⟩

private theorem d365 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b686a488a9a784656341201 :=
  node lb full 0x6b686a488a9a784656341201 0 [(0x28,0,0x6b28686a488a9a784656341201),(0x2b,0,0x2b6b686a488a9a784656341201),(0xbc,0,0xbc6b686a488a9a784656341201)] [] [(0x4c,3,4,false,[3,4]),(0x8b,11,11,false,[6]),(0x8c,19,21,true,[12])]
    (by decide +kernel) ⟨d610 lb,d612 lb,d613 lb,trivial⟩

private theorem d364 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x28686a488a9a784656341201 :=
  node lb full 0x28686a488a9a784656341201 0 [(0x2b,0,0x2b28686a488a9a784656341201),(0x2c,0xbc,0x2b28686a488a9a784656341201),(0x6b,0,0x6b28686a488a9a784656341201),(0x6c,0xbc,0x6b28686a488a9a784656341201),(0xbc,0,0xbc28686a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x26,16,16,false,[]),(0x4b,3,4,false,[3,4]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d609 lb,d609 lb,d610 lb,d610 lb,d611 lb,trivial⟩

private theorem d363 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c7c9c9bab89474656341201 :=
  node lb full 0x6c7c9c9bab89474656341201 0 [(0x6b,0,0x6c7c9c6b9bab89474656341201)] [] [(0x67,19,19,false,[])]
    (by decide +kernel) ⟨d606 lb,trivial⟩

private theorem d362 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c7c9c9bab89474656341201 :=
  node lb full 0x2c7c9c9bab89474656341201 0 [(0x6b,0,0x2c7c9c6b9bab89474656341201)] [] [(0x27,16,16,false,[])]
    (by decide +kernel) ⟨d605 lb,trivial⟩

private theorem d361 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c29799bab89474656341201 :=
  node lb full 0x2c29799bab89474656341201 0 [(0x6b,0,0x2c29796b9bab89474656341201),(0x6c,0,0x6c2c29799bab89474656341201),(0xbc,0,0xbc2c29799bab89474656341201)] [] [(0x7c,16,16,false,[])]
    (by decide +kernel) ⟨d604 lb,d607 lb,d608 lb,trivial⟩

private theorem d360 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c9c6b9bab89474656341201 :=
  node lb full 0x7c9c6b9bab89474656341201 0 [(0x2c,0,0x2c7c9c6b9bab89474656341201),(0x6c,0,0x6c7c9c6b9bab89474656341201)] [] [(0x67,7,24,false,[4])]
    (by decide +kernel) ⟨d605 lb,d606 lb,trivial⟩

private theorem d359 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x29796b9bab89474656341201 :=
  node lb full 0x29796b9bab89474656341201 0 [(0x26,0,0x2629796b9bab89474656341201),(0x2c,0,0x2c29796b9bab89474656341201),(0x6c,0,0x29796c6b9bab89474656341201)] [] [(0x27,16,16,false,[]),(0x67,19,19,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d603 lb,d604 lb,d601 lb,trivial⟩

private theorem d358 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x796c6b9bab89474656341201 :=
  node lb full 0x796c6b9bab89474656341201 0 [(0x29,0,0x29796c6b9bab89474656341201),(0x2c,0,0x792c6c6b9bab89474656341201),(0x9c,0,0x9c796c6b9bab89474656341201)] [] [(0x7c,19,19,false,[])]
    (by decide +kernel) ⟨d601 lb,d600 lb,d602 lb,trivial⟩

private theorem d357 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c6c6b9bab89474656341201 :=
  node lb full 0x2c6c6b9bab89474656341201 0 [(0x27,0,0x272c6c6b9bab89474656341201),(0x29,0,0x292c6c6b9bab89474656341201),(0x79,0,0x792c6c6b9bab89474656341201)] [] []
    (by decide +kernel) ⟨d598 lb,d599 lb,d600 lb,trivial⟩

private theorem d356 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9cacbc7a7989474656341201 :=
  node lb full 0x9cacbc7a7989474656341201 0 [(0x29,0,0x2cacbc7a297989474656341201)] [] [(0x9a,23,23,false,[])]
    (by decide +kernel) ⟨d594 lb,trivial⟩

private theorem d355 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc7a7989474656341201 :=
  node lb full 0x6cacbc7a7989474656341201 0 [(0x29,0,0x6cacbc7a297989474656341201)] [] [(0x6a,19,19,false,[])]
    (by decide +kernel) ⟨d595 lb,trivial⟩

private theorem d354 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2cacbc7a7989474656341201 :=
  node lb full 0x2cacbc7a7989474656341201 0 [(0x29,0,0x2cacbc7a297989474656341201)] [] [(0x2a,16,16,false,[])]
    (by decide +kernel) ⟨d594 lb,trivial⟩

private theorem d353 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b2bab297989474656341201 :=
  node lb full 0x6b2bab297989474656341201 0 [(0x27,0,0x6b272bab297989474656341201)] [] [(0x26,19,19,false,[]),(0x2c,16,12,false,[2]),(0x67,16,7,false,[4]),(0x6c,16,12,false,[6]),(0x7c,16,12,false,[7])]
    (by decide +kernel) ⟨d596 lb,trivial⟩

private theorem d352 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2c2bab297989474656341201 :=
  node lb full 0x2c2bab297989474656341201 0 [(0x7c,0,0x7c272bab297989474656341201)] [] [(0x6b,16,12,false,[2])]
    (by decide +kernel) ⟨d597 lb,trivial⟩

private theorem d351 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x272bab297989474656341201 :=
  node lb full 0x272bab297989474656341201 0 [(0x6b,0,0x6b272bab297989474656341201),(0x7c,0,0x7c272bab297989474656341201)] [] [(0x2c,8,9,false,[2,8])]
    (by decide +kernel) ⟨d596 lb,d597 lb,trivial⟩

private theorem d350 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7a297989474656341201 :=
  node lb full 0xacbc7a297989474656341201 0 [(0x2c,0,0x2cacbc7a297989474656341201),(0x6c,0,0x6cacbc7a297989474656341201)] [] [(0x2a,16,10,false,[7])]
    (by decide +kernel) ⟨d594 lb,d595 lb,trivial⟩

private theorem d349 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2cbc7a297989474656341201 :=
  node lb full 0x2cbc7a297989474656341201 0 [(0x2a,0,0x2a2cbc7a297989474656341201)] [] [(0x6c,16,10,false,[7]),(0xac,16,10,false,[7])]
    (by decide +kernel) ⟨d593 lb,trivial⟩

private theorem d348 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7cbc2a297989474656341201 :=
  node lb full 0x7cbc2a297989474656341201 0 [(0x6a,0,0x7cbc6a2a297989474656341201),(0xac,0,0xac7cbc2a297989474656341201)] [] [(0x7a,16,16,false,[])]
    (by decide +kernel) ⟨d590 lb,d592 lb,trivial⟩

private theorem d347 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7b2a297989474656341201 :=
  node lb full 0xbc7b2a297989474656341201 0 [(0x6a,0,0xbc7b6a2a297989474656341201),(0xac,0,0xacbc7b2a297989474656341201)] [] []
    (by decide +kernel) ⟨d588 lb,d591 lb,trivial⟩

private theorem d346 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a2a297989474656341201 :=
  node lb full 0xbc6a2a297989474656341201 0 [(0x6c,0,0x6cbc6a2a297989474656341201),(0x7c,0,0x7cbc6a2a297989474656341201)] [] [(0x67,16,7,false,[4])]
    (by decide +kernel) ⟨d589 lb,d590 lb,trivial⟩

private theorem d345 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7b6a2a297989474656341201 :=
  node lb full 0x7b6a2a297989474656341201 0 [(0x6b,0,0x6b7b6a2a297989474656341201),(0x6c,0xbc,0x7c6b6a2a297989474656341201),(0xbc,0,0xbc7b6a2a297989474656341201)] [] []
    (by decide +kernel) ⟨d587 lb,d585 lb,d588 lb,trivial⟩

private theorem d344 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b6a2a297989474656341201 :=
  node lb full 0x6b6a2a297989474656341201 0 [(0x7c,0,0x7c6b6a2a297989474656341201),(0xbc,0,0xbc6b6a2a297989474656341201)] [] [(0x7b,16,7,false,[4])]
    (by decide +kernel) ⟨d585 lb,d586 lb,trivial⟩

private theorem d343 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b9bab8937576745132301 :=
  node lb full 0x3b9bab8937576745132301 0 [(0x13,0x6a5948392a1308,0x9bab3a398937576745132301),(0x15,0,0x3b9bab893715576745132301),(0x19,0x6a5948,0x3b9bab893715576745132301),(0x1c,0xbcab9a8978675645,0x3cacbc9a3868785614132301),(0x35,0x6a5948,0x9bab3a398937576745132301),(0x39,0,0x9bab3a398937576745132301),(0x3c,0,0x3c3b9bab8937576745132301),(0x59,0x6a59482a1908,0x3b9bab893715576745132301),(0x5c,0xbcab9a8978675645271605,0x3cacbc9a3868785614132301),(0x9c,0xbc9b8a786b5a49271605,0x3cacbc9a3868785614132301)] [] []
    (by decide +kernel) ⟨d579 lb,d556 lb,d556 lb,d490 lb,d579 lb,d579 lb,d584 lb,d556 lb,d490 lb,d490 lb,trivial⟩

private theorem d342 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x399bab8937576745132301 :=
  node lb full 0x399bab8937576745132301 0 [(0x15,0,0x399bab893715576745132301),(0x1c,0xbcab9a8978675645,0x3aacbc9a3868785614132301),(0x5c,0xbcab9a8978675645271605,0x3aacbc9a3868785614132301),(0x9b,0,0x9bab3a398937576745132301)] [] [(0x13,8,9,false,[1,8]),(0x19,16,16,true,[9]),(0x35,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x59,16,16,false,[]),(0x9c,16,20,true,[12])]
    (by decide +kernel) ⟨d555 lb,d489 lb,d489 lb,d579 lb,trivial⟩

private theorem d341 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab398937576745132301 :=
  node lb full 0x9bab398937576745132301 0 [(0x13,0,0x9bab13398937576745132301),(0x15,0,0x9bab39893715576745132301),(0x19,0,0x199bab398937576745132301),(0x1c,0xbcab9a8978675645,0xacbc3a9a3868785614132301),(0x35,0x35261504,0x9bab13398937576745132301),(0x39,0,0x9bab3a398937576745132301),(0x3c,0xbcab,0x9cbc3a398937576745132301),(0x59,0x261504,0x199bab398937576745132301),(0x5c,0xbcab9a8978675645271605,0xacbc3a9a3868785614132301),(0x9c,0,0x9c9bab398937576745132301)] [] []
    (by decide +kernel) ⟨d577 lb,d546 lb,d582 lb,d488 lb,d577 lb,d579 lb,d580 lb,d582 lb,d488 lb,d583 lb,trivial⟩

private theorem d340 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a398937576745132301 :=
  node lb full 0xbc3a398937576745132301 0 [(0x15,0,0xbc3a39893715576745132301),(0x1a,0,0xbc1a3a398937576745132301),(0x1c,0xbcac9b8a79685746,0x3c3bab397989671545132301),(0x5a,0x261504,0xbc1a3a398937576745132301),(0x5c,0xbcac9b8a79685746281706,0x3c3bab397989671545132301),(0x9c,0,0x9cbc3a398937576745132301),(0xac,0,0xacbc3a398937576745132301)] [] []
    (by decide +kernel) ⟨d542 lb,d578 lb,d508 lb,d578 lb,d508 lb,d580 lb,d581 lb,trivial⟩

private theorem d339 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab3a398937576745132301 :=
  node lb full 0xab3a398937576745132301 0 [(0x15,0,0xab3a39893715576745132301),(0x1c,0xbcab9a8978675645,0xbc3b3a9a3868785614132301),(0x5c,0xbcab9a8978675645271605,0xbc3b3a9a3868785614132301),(0x9b,0,0x9bab3a398937576745132301)] [] []
    (by decide +kernel) ⟨d541 lb,d486 lb,d486 lb,d579 lb,trivial⟩

private theorem d338 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x1a3a398937576745132301 :=
  node lb full 0x1a3a398937576745132301 0 [(0x5b,0xab9a8978675645271605,0x6b3b3a9a3868785614132301),(0x5c,0xbcab9a8978675645271605,0x6b3b3a9a3868785614132301),(0xbc,0,0xbc1a3a398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d485 lb,d485 lb,d578 lb,trivial⟩

private theorem d337 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab13398937576745132301 :=
  node lb full 0xab13398937576745132301 0 [(0x35,0,0xab3513398937576745132301),(0x3b,0,0x3bab13398937576745132301),(0x3c,0xbcab,0xbc3a13398937576745132301),(0x5b,0x9b8a7968574637281306,0x373bab397989671545132301),(0x5c,0xbcab9a897867564536271305,0xbc363a9a3868785614132301),(0x9b,0,0x9bab13398937576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x466cbc6a8a9a784656341201)] [] [(0x15,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d574 lb,d576 lb,d575 lb,d507 lb,d483 lb,d577 lb,d378 lb,trivial⟩

private theorem d336 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a13398937576745132301 :=
  node lb full 0x3a13398937576745132301 0 [(0x5b,0xab9a897867564536271305,0x6b363a9a3868785614132301),(0x5c,0xbcab9a897867564536271305,0x6b363a9a3868785614132301),(0xbc,0,0xbc3a13398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5a,16,18,true,[10]),(0xab,16,18,true,[11]),(0xac,16,18,true,[12])]
    (by decide +kernel) ⟨d482 lb,d482 lb,d575 lb,trivial⟩

private theorem d335 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3513398937576745132301 :=
  node lb full 0x3513398937576745132301 0 [(0x59,0,0x593513398937576745132301),(0xab,0,0xab3513398937576745132301),(0xac,0xbc,0xab3513398937576745132301),(0xbc,0xbcac,0xab3513398937576745132301)] [] [(0x13,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3a,4,5,false,[3,4]),(0x3b,4,5,false,[3,4]),(0x3c,4,5,false,[3,4]),(0x5a,16,18,true,[10]),(0x5b,16,18,true,[11]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d573 lb,d574 lb,d574 lb,d574 lb,trivial⟩

private theorem d334 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a3837576745132301 :=
  node lb full 0xacbc9a3837576745132301 0 [(0x15,0,0xacbc9a383715576745132301),(0x1a,0xbcac9c8c7b6a5948,0x3c3b9bab8915576745132301),(0x5a,0xbcac9c8c7b6a59482a1908,0x3c3b9bab8915576745132301),(0x8c,0,0x8cacbc9a3837576745132301)] [] [(0x18,20,20,false,[]),(0x58,16,16,false,[]),(0x8a,16,20,true,[10])]
    (by decide +kernel) ⟨d533 lb,d568 lb,d568 lb,d572 lb,trivial⟩

private theorem d333 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b9bab8915576745132301 :=
  node lb full 0x5b9bab8915576745132301 0 [(0x37,0,0x5b9bab893715576745132301),(0x59,0,0x9bab5a598915576745132301),(0x5c,0,0x5c5b9bab8915576745132301),(0x9c,0xbcac9b7c6b584938271605,0x3a6aacbc9a68785614132301)] [] [(0x15,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d558 lb,d564 lb,d571 lb,d502 lb,trivial⟩

private theorem d332 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x599bab8915576745132301 :=
  node lb full 0x599bab8915576745132301 0 [(0x37,0,0x599bab893715576745132301),(0x39,0,0x39599bab8915576745132301),(0x3b,0,0x593b9bab8915576745132301),(0x79,0x372604,0x39599bab8915576745132301),(0x7b,0x372604,0x593b9bab8915576745132301),(0x9b,0,0x9bab5a598915576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,8,9,false,[5,8]),(0x9c,16,18,true,[3,12])]
    (by decide +kernel) ⟨d557 lb,d570 lb,d569 lb,d570 lb,d569 lb,d564 lb,trivial⟩

private theorem d331 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b9bab8915576745132301 :=
  node lb full 0x3b9bab8915576745132301 0 [(0x37,0,0x3b9bab893715576745132301),(0x3c,0,0x3c3b9bab8915576745132301),(0x59,0,0x593b9bab8915576745132301),(0x5c,0xbcab9a89,0x3cacbc9a5815576745132301),(0x9c,0xbcac9b8a7c6b5a49271605,0x6aacbc9a3868785614132301)] [] [(0x13,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,16,16,true,[5]),(0x39,16,16,false,[])]
    (by decide +kernel) ⟨d556 lb,d568 lb,d569 lb,d559 lb,d492 lb,trivial⟩

private theorem d330 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab598915576745132301 :=
  node lb full 0x9bab598915576745132301 0 [(0x37,0,0x9bab59893715576745132301),(0x59,0,0x9bab5a598915576745132301),(0x5c,0xbcab,0x9cbc5a598915576745132301),(0x9c,0,0x9c9bab598915576745132301)] [] [(0x15,24,24,false,[]),(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d554 lb,d564 lb,d565 lb,d567 lb,trivial⟩

private theorem d329 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a598915576745132301 :=
  node lb full 0xbc5a598915576745132301 0 [(0x37,0,0xbc5a59893715576745132301),(0x39,0,0xbc5a39598915576745132301),(0x79,0x372604,0xbc5a39598915576745132301),(0x9c,0,0x9cbc5a598915576745132301),(0xac,0,0xacbc5a598915576745132301)] [] [(0x1a,24,24,true,[9]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d553 lb,d562 lb,d562 lb,d565 lb,d566 lb,trivial⟩

private theorem d328 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab5a598915576745132301 :=
  node lb full 0xab5a598915576745132301 0 [(0x37,0,0xab5a59893715576745132301),(0x39,0,0xab5a39598915576745132301),(0x3b,0,0x3bab5a598915576745132301),(0x79,0x372604,0xab5a39598915576745132301),(0x7b,0x372604,0x3bab5a598915576745132301),(0x9b,0,0x9bab5a598915576745132301)] [] [(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d552 lb,d561 lb,d563 lb,d561 lb,d563 lb,d564 lb,trivial⟩

private theorem d327 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab39598915576745132301 :=
  node lb full 0xab39598915576745132301 0 [(0x37,0,0xab3959893715576745132301),(0x5b,0,0xab5a39598915576745132301),(0x5c,0xbcab,0xbc5a39598915576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x6c8cbc488a9a784656341201)] [] [(0x15,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,16,16,false,[]),(0x3b,16,16,true,[11]),(0x3c,16,18,true,[12])]
    (by decide +kernel) ⟨d550 lb,d561 lb,d562 lb,d374 lb,trivial⟩

private theorem d326 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a39598915576745132301 :=
  node lb full 0x5a39598915576745132301 0 [(0x37,0,0x5a3959893715576745132301),(0xab,0,0xab5a39598915576745132301),(0xac,0xbc,0xab5a39598915576745132301),(0xbc,0,0xbc5a39598915576745132301)] [] [(0x1a,24,24,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3a,16,18,true,[10]),(0x3b,16,18,true,[11]),(0x3c,16,18,true,[12])]
    (by decide +kernel) ⟨d549 lb,d561 lb,d561 lb,d562 lb,trivial⟩

private theorem d325 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a5815576745132301 :=
  node lb full 0xacbc9a5815576745132301 0 [(0x37,0,0xacbc9a583715576745132301),(0x3c,0,0x3cacbc9a5815576745132301),(0x7c,0x372604,0x3cacbc9a5815576745132301),(0x8c,0,0x8cacbc9a5815576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x8a,16,18,true,[3,10])]
    (by decide +kernel) ⟨d537 lb,d559 lb,d559 lb,d560 lb,trivial⟩

private theorem d324 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab893715576745132301 :=
  node lb full 0x9bab893715576745132301 0 [(0x35,0,0x9bab89353715576745132301),(0x39,0,0x399bab893715576745132301),(0x3b,0,0x3b9bab893715576745132301),(0x3c,0xbcab9a89,0xacbc9a383715576745132301),(0x59,0,0x599bab893715576745132301),(0x5b,0,0x5b9bab893715576745132301),(0x5c,0xbcab9a89,0xacbc9a583715576745132301),(0x9c,0xbcac9b8a7c6b5a4938271605,0x8c6aacbc9a68785614132301)] [] [(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d527 lb,d555 lb,d556 lb,d533 lb,d557 lb,d558 lb,d537 lb,d504 lb,trivial⟩

private theorem d323 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab59893715576745132301 :=
  node lb full 0xab59893715576745132301 0 [(0x35,0,0xab3559893715576745132301),(0x39,0,0xab3959893715576745132301),(0x3b,0x9b8a,0x5bab39893715576745132301),(0x3c,0xbcab9a89,0xbc5a9a383715576745132301),(0x5b,0,0xab5a59893715576745132301),(0x5c,0xbcab,0xbc5a59893715576745132301),(0x9b,0,0x9bab59893715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x8cbc6a488a9a784656341201)] [] [(0x15,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d547 lb,d550 lb,d545 lb,d532 lb,d552 lb,d553 lb,d554 lb,d371 lb,trivial⟩

private theorem d322 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a59893715576745132301 :=
  node lb full 0x5a59893715576745132301 0 [(0x39,0,0x5a3959893715576745132301),(0x3a,0,0x3a5a59893715576745132301),(0x3b,0xab9a89,0x5b5a9a383715576745132301),(0x3c,0xbcab9a89,0x5b5a9a383715576745132301),(0xab,0,0xab5a59893715576745132301),(0xac,0xbc,0xab5a59893715576745132301),(0xbc,0,0xbc5a59893715576745132301)] [] [(0x1a,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d549 lb,d551 lb,d530 lb,d530 lb,d552 lb,d552 lb,d553 lb,trivial⟩

private theorem d321 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3959893715576745132301 :=
  node lb full 0x3959893715576745132301 0 [(0x35,0,0x593989353715576745132301),(0x3a,0,0x3a3959893715576745132301),(0x3b,0xab,0x3a3959893715576745132301),(0x3c,0xbcab,0x3a3959893715576745132301),(0x5a,0,0x5a3959893715576745132301),(0x5b,0xab,0x5a3959893715576745132301),(0x5c,0xbcab,0x5a3959893715576745132301),(0xab,0,0xab3959893715576745132301),(0xac,0xbc,0xab3959893715576745132301),(0xbc,0xbcac,0xab3959893715576745132301)] [] [(0x15,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d523 lb,d548 lb,d548 lb,d548 lb,d549 lb,d549 lb,d549 lb,d550 lb,d550 lb,d550 lb,trivial⟩

private theorem d320 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3559893715576745132301 :=
  node lb full 0x3559893715576745132301 0 [(0x59,0,0x593989353715576745132301),(0xab,0,0xab3559893715576745132301),(0xac,0xbc,0xab3559893715576745132301),(0xbc,0xbcac,0xab3559893715576745132301)] [] [(0x13,24,24,true,[9]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3a,8,9,false,[3,8]),(0x3b,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x5a,16,20,true,[10]),(0x5b,16,20,true,[11]),(0x5c,16,20,true,[12])]
    (by decide +kernel) ⟨d523 lb,d547 lb,d547 lb,d547 lb,trivial⟩

private theorem d319 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab39893715576745132301 :=
  node lb full 0xab39893715576745132301 0 [(0x35,0,0xab3539893715576745132301),(0x3b,0,0xab3a39893715576745132301),(0x3c,0xbcab,0xbc3a39893715576745132301),(0x59,0,0xab5939893715576745132301),(0x5b,0,0x5bab39893715576745132301),(0x5c,0xbcab9a89,0xbc3a9a583715576745132301),(0x9b,0,0x9bab39893715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x6cbc6a488a9a784656341201)] [] [(0x13,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d538 lb,d541 lb,d542 lb,d544 lb,d545 lb,d536 lb,d546 lb,d370 lb,trivial⟩

private theorem d318 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5939893715576745132301 :=
  node lb full 0x5939893715576745132301 0 [(0x35,0,0x593989353715576745132301),(0x3a,0,0x593a39893715576745132301),(0x3b,0xab,0x593a39893715576745132301),(0x3c,0xbcab,0x593a39893715576745132301),(0x5a,0,0x5a5939893715576745132301),(0x5b,0xab,0x5a5939893715576745132301),(0x5c,0xbcab,0x5a5939893715576745132301),(0xab,0,0xab5939893715576745132301),(0xac,0xbc,0xab5939893715576745132301),(0xbc,0xbcac,0xab5939893715576745132301)] [] [(0x13,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d523 lb,d539 lb,d539 lb,d539 lb,d543 lb,d543 lb,d543 lb,d544 lb,d544 lb,d544 lb,trivial⟩

private theorem d317 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a39893715576745132301 :=
  node lb full 0x3a39893715576745132301 0 [(0x59,0,0x593a39893715576745132301),(0x5a,0,0x5a3a39893715576745132301),(0x5b,0xab9a89,0x3b3a9a583715576745132301),(0x5c,0xbcab9a89,0x3b3a9a583715576745132301),(0xab,0,0xab3a39893715576745132301),(0xac,0xbc,0xab3a39893715576745132301),(0xbc,0,0xbc3a39893715576745132301)] [] [(0x1a,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d539 lb,d540 lb,d534 lb,d534 lb,d541 lb,d541 lb,d542 lb,trivial⟩

private theorem d316 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3539893715576745132301 :=
  node lb full 0x3539893715576745132301 0 [(0x59,0,0x593989353715576745132301),(0xab,0,0xab3539893715576745132301),(0xac,0xbc,0xab3539893715576745132301),(0xbc,0xbcac,0xab3539893715576745132301)] [] [(0x13,24,24,true,[9]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x3a,8,9,false,[3,8]),(0x3b,8,9,false,[3,8]),(0x3c,8,9,false,[3,8]),(0x5a,16,18,true,[10]),(0x5b,16,18,true,[11]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d523 lb,d538 lb,d538 lb,d538 lb,trivial⟩

private theorem d315 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a583715576745132301 :=
  node lb full 0xbc9a583715576745132301 0 [(0x3a,0,0xbc3a9a583715576745132301),(0x3c,0xac9b,0xbc3a9a583715576745132301),(0xac,0,0xacbc9a583715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x38,16,18,true,[8]),(0x8a,16,18,true,[10]),(0x8c,16,18,true,[12])]
    (by decide +kernel) ⟨d536 lb,d536 lb,d537 lb,trivial⟩

private theorem d314 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a9a583715576745132301 :=
  node lb full 0x3a9a583715576745132301 0 [(0x3b,0,0x3b3a9a583715576745132301),(0x3c,0xbc,0x3b3a9a583715576745132301),(0x8a,0,0x8a3a9a583715576745132301),(0xbc,0,0xbc3a9a583715576745132301)] [] [(0x13,25,25,true,[10]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x38,16,18,true,[8]),(0x8b,16,18,true,[11]),(0x8c,16,18,true,[12])]
    (by decide +kernel) ⟨d534 lb,d534 lb,d535 lb,d536 lb,trivial⟩

private theorem d313 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a383715576745132301 :=
  node lb full 0xbc9a383715576745132301 0 [(0x5a,0,0xbc5a9a383715576745132301),(0x5c,0xac9b,0xbc5a9a383715576745132301),(0xac,0,0xacbc9a383715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x58,16,20,true,[8]),(0x8a,16,20,true,[10]),(0x8c,16,20,true,[12])]
    (by decide +kernel) ⟨d532 lb,d532 lb,d533 lb,trivial⟩

private theorem d312 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a9a383715576745132301 :=
  node lb full 0x5a9a383715576745132301 0 [(0x5b,0,0x5b5a9a383715576745132301),(0x5c,0xbc,0x5b5a9a383715576745132301),(0x8a,0,0x8a5a9a383715576745132301),(0xbc,0,0xbc5a9a383715576745132301)] [] [(0x15,25,25,true,[10]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x58,16,20,true,[8]),(0x8b,16,20,true,[11]),(0x8c,16,20,true,[12])]
    (by decide +kernel) ⟨d530 lb,d530 lb,d531 lb,d532 lb,trivial⟩

private theorem d311 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab59383715576745132301 :=
  node lb full 0xab59383715576745132301 0 [(0x89,0,0xab8959383715576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x8c6b6a488a9a784656341201)] [] [(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x8b,16,20,true,[11]),(0x8c,16,20,true,[12]),(0x9b,16,18,true,[11]),(0x9c,16,18,true,[12])]
    (by decide +kernel) ⟨d529 lb,d368 lb,trivial⟩

private theorem d310 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8959383715576745132301 :=
  node lb full 0x8959383715576745132301 0 [(0x8a,0,0x8a8959383715576745132301),(0x8b,0xab,0x8a8959383715576745132301),(0x8c,0xbcab,0x8a8959383715576745132301),(0xab,0,0xab8959383715576745132301),(0xac,0xbc,0xab8959383715576745132301),(0xbc,0xbcac,0xab8959383715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d528 lb,d528 lb,d528 lb,d529 lb,d529 lb,d529 lb,trivial⟩

private theorem d309 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab89353715576745132301 :=
  node lb full 0xab89353715576745132301 0 [(0x39,0,0xab3989353715576745132301),(0x3b,0x9b8a,0xab3989353715576745132301),(0x3c,0xbcab9a89,0xbc9a38353715576745132301),(0x59,0,0xab5989353715576745132301),(0x5b,0x9b8a,0xab5989353715576745132301),(0x9b,0,0x9bab89353715576745132301),(0x9c,0xbcab9a897a69584736251403,0xbc686a488a9a784656341201),(0xbc,0xbcac9c8b7a69584736251403,0xbc686a488a9a784656341201)] [] [(0x19,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d524 lb,d524 lb,d521 lb,d526 lb,d526 lb,d527 lb,d366 lb,d366 lb,trivial⟩

private theorem d308 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5989353715576745132301 :=
  node lb full 0x5989353715576745132301 0 [(0x35,0,0x593989353715576745132301),(0x3a,0x9a89,0x5a9a38353715576745132301),(0x3b,0xab9a89,0x5a9a38353715576745132301),(0x3c,0xbcab9a89,0x5a9a38353715576745132301),(0x5a,0,0x5a5989353715576745132301),(0x5b,0xab,0x5a5989353715576745132301),(0x5c,0xbcab,0x5a5989353715576745132301),(0xab,0,0xab5989353715576745132301),(0xac,0xbc,0xab5989353715576745132301),(0xbc,0xbcac,0xab5989353715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d523 lb,d519 lb,d519 lb,d519 lb,d525 lb,d525 lb,d525 lb,d526 lb,d526 lb,d526 lb,trivial⟩

private theorem d307 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3989353715576745132301 :=
  node lb full 0x3989353715576745132301 0 [(0x3a,0,0x3a3989353715576745132301),(0x3b,0xab,0x3a3989353715576745132301),(0x3c,0xbcab,0x3a3989353715576745132301),(0x59,0,0x593989353715576745132301),(0xab,0,0xab3989353715576745132301),(0xac,0xbc,0xab3989353715576745132301),(0xbc,0xbcac,0xab3989353715576745132301)] [] [(0x13,24,24,true,[9]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5a,16,18,true,[10]),(0x5b,16,18,true,[11]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d522 lb,d522 lb,d522 lb,d523 lb,d524 lb,d524 lb,d524 lb,trivial⟩

private theorem d306 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a38353715576745132301 :=
  node lb full 0x9a38353715576745132301 0 [(0x5a,0,0x5a9a38353715576745132301),(0x8a,0,0x8a9a38353715576745132301),(0x8b,0xab9a,0xab8938353715576745132301),(0x8c,0xbcab9a,0xab8938353715576745132301),(0xab,0x8b7a69584736251403,0x6b686a488a9a784656341201),(0xac,0xbc8b7a69584736251403,0x6b686a488a9a784656341201),(0xbc,0,0xbc9a38353715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x58,8,8,false,[3]),(0x5b,16,18,true,[11]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d519 lb,d520 lb,d518 lb,d518 lb,d365 lb,d365 lb,d521 lb,trivial⟩

private theorem d305 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8938353715576745132301 :=
  node lb full 0x8938353715576745132301 0 [(0x59,0,0x598938353715576745132301),(0xab,0,0xab8938353715576745132301),(0xac,0xbc,0xab8938353715576745132301),(0xbc,0xbcac,0xab8938353715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5a,16,18,true,[10]),(0x5b,16,18,true,[11]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d517 lb,d518 lb,d518 lb,d518 lb,trivial⟩

private theorem d304 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b7bab7989671545132301 :=
  node lb full 0x5b7bab7989671545132301 0 [(0x39,0,0x5b7bab397989671545132301),(0x5c,0,0x5c5b7bab7989671545132301)] [] [(0x15,26,26,false,[]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x57,20,20,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d510 lb,d516 lb,trivial⟩

private theorem d303 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab597989671545132301 :=
  node lb full 0x7bab597989671545132301 0 [(0x3b,0,0x3b7bab597989671545132301),(0x5c,0xbcab,0x7cbc5a597989671545132301)] [] [(0x15,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x57,20,20,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d515 lb,d511 lb,trivial⟩

private theorem d302 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab597989671545132301 :=
  node lb full 0x5bab597989671545132301 0 [(0x3b,0,0x3b5bab597989671545132301),(0x57,0,0x575bab597989671545132301),(0x5c,0,0x5c5bab597989671545132301),(0x7c,0xbcab9a7868584938271605,0x3cbc3a6a9a68785614132301)] [] [(0x15,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d512 lb,d513 lb,d514 lb,d500 lb,trivial⟩

private theorem d301 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a597989671545132301 :=
  node lb full 0xbc5a597989671545132301 0 [(0x7c,0,0x7cbc5a597989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1a,22,22,false,[]),(0x1c,0,1,false,[0,1]),(0x7a,20,20,false,[]),(0xac,20,22,true,[12])]
    (by decide +kernel) ⟨d511 lb,trivial⟩

private theorem d300 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab397989671545132301 :=
  node lb full 0x7bab397989671545132301 0 [(0x3c,0xbcab,0x7cbc3a397989671545132301),(0x5b,0,0x5b7bab397989671545132301)] [] [(0x13,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x37,16,16,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d506 lb,d510 lb,trivial⟩

private theorem d299 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab397989671545132301 :=
  node lb full 0x3bab397989671545132301 0 [(0x37,0,0x373bab397989671545132301),(0x3c,0,0x3c3bab397989671545132301),(0x5b,0,0x5b3bab397989671545132301),(0x7c,0xbcac9c8c7c6c5c4b271605,0x6cbc3a9a3868785614132301)] [] [(0x13,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d507 lb,d508 lb,d509 lb,d487 lb,trivial⟩

private theorem d298 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a397989671545132301 :=
  node lb full 0xbc3a397989671545132301 0 [(0x7c,0,0x7cbc3a397989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1a,22,22,false,[]),(0x1c,0,1,false,[0,1]),(0x7a,16,16,false,[]),(0xac,16,22,true,[12])]
    (by decide +kernel) ⟨d506 lb,trivial⟩

private theorem d297 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a68785614132301 :=
  node lb full 0x8cacbc9a68785614132301 0 [(0x38,0,0x3cacbc9a3868785614132301),(0x46,0,0x8cacbc9a4668785614132301),(0x48,0,0x488cacbc9a68785614132301),(0x4a,0x7b6a59,0x8cacbc9a4668785614132301),(0x6a,0,0x8c6aacbc9a68785614132301)] [] [(0x68,25,25,false,[]),(0x8a,21,21,false,[])]
    (by decide +kernel) ⟨d490 lb,d494 lb,d505 lb,d494 lb,d504 lb,trivial⟩

private theorem d296 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6aacbc9a68785614132301 :=
  node lb full 0x6aacbc9a68785614132301 0 [(0x16,0,0x166aacbc9a68785614132301),(0x38,0,0x6aacbc9a3868785614132301),(0x3a,0,0x3a6aacbc9a68785614132301),(0x3c,0x8c7b59,0x6aacbc9a3868785614132301),(0x4a,0,0x4a6aacbc9a68785614132301),(0x8c,0,0x8c6aacbc9a68785614132301)] [] [(0x46,5,6,false,[4,5])]
    (by decide +kernel) ⟨d501 lb,d492 lb,d502 lb,d492 lb,d503 lb,d504 lb,trivial⟩

private theorem d295 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a6a9a68785614132301 :=
  node lb full 0xbc3a6a9a68785614132301 0 [(0x3c,0,0x3cbc3a6a9a68785614132301),(0x4c,0xac9b8a796857,0x3c8cbc8a9a78465614132301)] [] [(0x34,4,25,false,[1]),(0x36,16,16,false,[]),(0x46,5,6,false,[4,5]),(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d500 lb,d459 lb,trivial⟩

private theorem d294 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b3a6a9a68785614132301 :=
  node lb full 0x3b3a6a9a68785614132301 0 [(0x4c,0xbcab9a89786756,0x3c3b7bab7989674514132301)] [] [(0x46,5,6,false,[4,5]),(0x4b,16,16,true,[11]),(0x6b,16,16,false,[]),(0x6c,5,6,false,[5,6]),(0xbc,16,25,true,[12])]
    (by decide +kernel) ⟨d400 lb,trivial⟩

private theorem d293 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab496968785614132301 :=
  node lb full 0x9bab496968785614132301 0 [(0x38,0,0x9bab49693868785614132301),(0x49,0x9a8a796857,0x6b4b8b8a9a78465614132301),(0x4c,0xbcab,0x9cbc4a496968785614132301),(0x9c,0,0x9c9bab496968785614132301)] [] []
    (by decide +kernel) ⟨d477 lb,d457 lb,d497 lb,d499 lb,trivial⟩

private theorem d292 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc4a496968785614132301 :=
  node lb full 0xbc4a496968785614132301 0 [(0x38,0,0xbc4a49693868785614132301),(0x39,0,0xbc4a39496968785614132301),(0x89,0x38271605,0xbc4a39496968785614132301),(0x9c,0,0x9cbc4a496968785614132301),(0xac,0,0xacbc4a496968785614132301)] [] []
    (by decide +kernel) ⟨d475 lb,d496 lb,d496 lb,d497 lb,d498 lb,trivial⟩

private theorem d291 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab4a496968785614132301 :=
  node lb full 0xab4a496968785614132301 0 [(0x38,0,0xab4a49693868785614132301),(0x39,0,0xab4a39496968785614132301),(0x89,0x38271605,0xab4a39496968785614132301),(0x9b,0x9a8a796857,0x6b4b8b8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d474 lb,d495 lb,d495 lb,d457 lb,trivial⟩

private theorem d290 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab39496968785614132301 :=
  node lb full 0xab39496968785614132301 0 [(0x38,0,0xab3949693868785614132301),(0x4b,0,0xab4a39496968785614132301),(0x4c,0xbcab,0xbc4a39496968785614132301),(0xbc,0xbcac9c8b7a69584736251403,0x6c7c9c9bab89474656341201)] [] [(0x34,16,16,false,[]),(0x3b,16,16,true,[11]),(0x3c,16,18,true,[12])]
    (by decide +kernel) ⟨d472 lb,d495 lb,d496 lb,d363 lb,trivial⟩

private theorem d289 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a39496968785614132301 :=
  node lb full 0x4a39496968785614132301 0 [(0x38,0,0x4a3949693868785614132301),(0xab,0,0xab4a39496968785614132301),(0xac,0xbc,0xab4a39496968785614132301),(0xbc,0,0xbc4a39496968785614132301)] [] [(0x3a,20,20,true,[10]),(0x3b,16,18,true,[11]),(0x3c,16,18,true,[12])]
    (by decide +kernel) ⟨d471 lb,d495 lb,d495 lb,d496 lb,trivial⟩

private theorem d288 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a4668785614132301 :=
  node lb full 0xacbc9a4668785614132301 0 [(0x38,0,0xacbc9a463868785614132301),(0x3c,0x8c7b6a59,0x4aacbc9a3868785614132301),(0x6c,0,0x6cacbc9a4668785614132301),(0x8c,0,0x8cacbc9a4668785614132301)] [] [(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d469 lb,d491 lb,d493 lb,d494 lb,trivial⟩

private theorem d287 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a3868785614132301 :=
  node lb full 0xacbc9a3868785614132301 0 [(0x3a,0,0x3aacbc9a3868785614132301),(0x3c,0,0x3cacbc9a3868785614132301),(0x46,0,0xacbc9a463868785614132301),(0x4a,0,0x4aacbc9a3868785614132301),(0x6a,0,0x6aacbc9a3868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[])]
    (by decide +kernel) ⟨d489 lb,d490 lb,d469 lb,d491 lb,d492 lb,trivial⟩

private theorem d286 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a9a3868785614132301 :=
  node lb full 0xbc6a9a3868785614132301 0 [(0x3c,0xac9b,0x6cbc3a9a3868785614132301),(0x4c,0xac9b8a796857,0x8cbc3a8a9a78465614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[]),(0x46,5,6,false,[4,5]),(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d487 lb,d443 lb,trivial⟩

private theorem d285 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a9a3868785614132301 :=
  node lb full 0xbc3a9a3868785614132301 0 [(0x34,0,0xbc343a9a3868785614132301),(0x36,0,0xbc363a9a3868785614132301),(0x3c,0,0xbc3b3a9a3868785614132301),(0x46,0,0xbc3a9a463868785614132301),(0x4c,0xac9b8a796857,0x3cbc3a8a9a78465614132301),(0x6c,0,0x6cbc3a9a3868785614132301),(0xac,0,0xacbc3a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d480 lb,d483 lb,d486 lb,d468 lb,d442 lb,d487 lb,d488 lb,trivial⟩

private theorem d284 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b3a9a3868785614132301 :=
  node lb full 0x3b3a9a3868785614132301 0 [(0x46,0,0x3b3a9a463868785614132301),(0x4b,0,0x4b3b3a9a3868785614132301),(0x4c,0xbcab9a89786756,0x3c3bab397989674514132301),(0x6b,0,0x6b3b3a9a3868785614132301),(0x6c,0xbcab9a,0x3c3bab693868785614132301),(0xbc,0,0xbc3b3a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d466 lb,d484 lb,d385 lb,d485 lb,d479 lb,d486 lb,trivial⟩

private theorem d283 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x363a9a3868785614132301 :=
  node lb full 0x363a9a3868785614132301 0 [(0x46,0,0x46363a9a3868785614132301),(0x4b,0xab9a89786756,0x373bab397989674514132301),(0x4c,0xbcab9a89786756,0x373bab397989674514132301),(0x6b,0,0x6b363a9a3868785614132301),(0x6c,0xbc,0x6b363a9a3868785614132301),(0xbc,0,0xbc363a9a3868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x3b,5,6,false,[3,5]),(0x3c,5,6,false,[3,5])]
    (by decide +kernel) ⟨d481 lb,d384 lb,d384 lb,d482 lb,d482 lb,d483 lb,trivial⟩

private theorem d282 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x343a9a3868785614132301 :=
  node lb full 0x343a9a3868785614132301 0 [(0x6b,0xab9a,0x343bab693868785614132301),(0x6c,0xbcab9a,0x343bab693868785614132301),(0xbc,0,0xbc343a9a3868785614132301)] [] [(0x36,9,10,false,[3,9]),(0x3b,9,10,false,[3,9]),(0x3c,9,10,false,[3,9])]
    (by decide +kernel) ⟨d478 lb,d478 lb,d480 lb,trivial⟩

private theorem d281 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab693868785614132301 :=
  node lb full 0x3bab693868785614132301 0 [(0x34,0,0x343bab693868785614132301),(0x39,0x49271605,0x343bab693868785614132301),(0x3c,0,0x3c3bab693868785614132301),(0x49,0,0x3bab49693868785614132301),(0x4c,0xbcab9a89786756,0x3cbc7a397989674514132301),(0x9c,0xbcab9a897867564a281706,0x3cbc7a397989674514132301)] [] []
    (by decide +kernel) ⟨d478 lb,d478 lb,d479 lb,d476 lb,d382 lb,d382 lb,trivial⟩

private theorem d280 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab49693868785614132301 :=
  node lb full 0xab49693868785614132301 0 [(0x39,0,0xab3949693868785614132301),(0x3b,0,0x3bab49693868785614132301),(0x3c,0xbcab9a,0xbc4a6a393868785614132301),(0x4b,0,0xab4a49693868785614132301),(0x4c,0xbcab,0xbc4a49693868785614132301),(0x9b,0,0x9bab49693868785614132301),(0xbc,0xbcac9c8b7a69584736251403,0x7c9c6b9bab89474656341201)] [] [(0x34,4,21,false,[1])]
    (by decide +kernel) ⟨d472 lb,d476 lb,d465 lb,d474 lb,d475 lb,d477 lb,d360 lb,trivial⟩

private theorem d279 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a49693868785614132301 :=
  node lb full 0x4a49693868785614132301 0 [(0x39,0,0x4a3949693868785614132301),(0x3a,0,0x3a4a49693868785614132301),(0x3b,0xab9a,0x4b4a6a393868785614132301),(0x3c,0xbcab9a,0x4b4a6a393868785614132301),(0xab,0,0xab4a49693868785614132301),(0xac,0xbc,0xab4a49693868785614132301),(0xbc,0,0xbc4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d471 lb,d473 lb,d463 lb,d463 lb,d474 lb,d474 lb,d475 lb,trivial⟩

private theorem d278 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3949693868785614132301 :=
  node lb full 0x3949693868785614132301 0 [(0x3a,0,0x3a3949693868785614132301),(0x3b,0xab,0x3a3949693868785614132301),(0x3c,0xbcab,0x3a3949693868785614132301),(0x4a,0,0x4a3949693868785614132301),(0x4b,0xab,0x4a3949693868785614132301),(0x4c,0xbcab,0x4a3949693868785614132301),(0xab,0,0xab3949693868785614132301),(0xac,0xbc,0xab3949693868785614132301),(0xbc,0xbcac,0xab3949693868785614132301)] [] [(0x34,4,21,false,[1])]
    (by decide +kernel) ⟨d470 lb,d470 lb,d470 lb,d471 lb,d471 lb,d471 lb,d472 lb,d472 lb,d472 lb,trivial⟩

private theorem d277 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a463868785614132301 :=
  node lb full 0xbc9a463868785614132301 0 [(0x3a,0,0xbc3a9a463868785614132301),(0x3c,0xac9b,0xbc3a9a463868785614132301),(0xac,0,0xacbc9a463868785614132301)] [] [(0x34,16,16,false,[]),(0x4a,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d468 lb,d468 lb,d469 lb,trivial⟩

private theorem d276 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a9a463868785614132301 :=
  node lb full 0x3a9a463868785614132301 0 [(0x3b,0,0x3b3a9a463868785614132301),(0x3c,0xbc,0x3b3a9a463868785614132301),(0x6a,0,0x6a3a9a463868785614132301),(0xbc,0,0xbc3a9a463868785614132301)] [] [(0x34,5,6,false,[3,5]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d466 lb,d466 lb,d467 lb,d468 lb,trivial⟩

private theorem d275 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6bab393868785614132301 :=
  node lb full 0x6bab393868785614132301 0 [(0x4c,0xbcab9a89786756,0x7cbc3a397989674514132301)] [] [(0x46,5,6,false,[4,5]),(0x49,16,16,true,[9]),(0x69,16,16,false,[]),(0x6c,5,6,false,[5,6]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d380 lb,trivial⟩

private theorem d274 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a393868785614132301 :=
  node lb full 0xbc6a393868785614132301 0 [(0x4a,0,0xbc4a6a393868785614132301),(0x4c,0xac9b8a796857,0x8c3b3a8a9a78465614132301),(0xac,0xac9b8a7968574c291807,0x8c3b3a8a9a78465614132301)] [] [(0x49,16,16,true,[9]),(0x9a,21,21,true,[10]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d465 lb,d436 lb,d436 lb,trivial⟩

private theorem d273 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a6a393868785614132301 :=
  node lb full 0x4a6a393868785614132301 0 [(0x4b,0,0x4b4a6a393868785614132301),(0x4c,0xbc,0x4b4a6a393868785614132301),(0x9a,0,0x9a4a6a393868785614132301),(0xbc,0,0xbc4a6a393868785614132301)] [] [(0x49,16,21,true,[9]),(0x9b,16,21,true,[11]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d463 lb,d463 lb,d464 lb,d465 lb,trivial⟩

private theorem d272 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab46393868785614132301 :=
  node lb full 0xab46393868785614132301 0 [(0x69,0,0xab6946393868785614132301),(0xbc,0xbcac9c8b7a69584736251403,0x796c6b9bab89474656341201)] [] [(0x49,16,16,false,[]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5]),(0x9b,16,21,true,[11]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d462 lb,d358 lb,trivial⟩

private theorem d271 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6946393868785614132301 :=
  node lb full 0x6946393868785614132301 0 [(0x6a,0,0x6a6946393868785614132301),(0x6b,0xab,0x6a6946393868785614132301),(0x6c,0xbcab,0x6a6946393868785614132301),(0xab,0,0xab6946393868785614132301),(0xac,0xbc,0xab6946393868785614132301),(0xbc,0xbcac,0xab6946393868785614132301)] [] [(0x46,16,16,false,[]),(0x4a,5,6,false,[4,5]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d461 lb,d461 lb,d461 lb,d462 lb,d462 lb,d462 lb,trivial⟩

private theorem d270 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc8a9a78465614132301 :=
  node lb full 0x8cbc8a9a78465614132301 0 [(0x3a,0,0x8cbc3a8a9a78465614132301),(0x3c,0,0x3c8cbc8a9a78465614132301),(0x6a,0,0x8cbc6a8a9a78465614132301),(0x6c,0,0x6c8cbc8a9a78465614132301)] [] [(0x48,7,8,false,[4,7])]
    (by decide +kernel) ⟨d443 lb,d459 lb,d455 lb,d460 lb,trivial⟩

private theorem d269 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b8b8a9a78465614132301 :=
  node lb full 0x6b8b8a9a78465614132301 0 [(0x3a,0,0x6b8b3a8a9a78465614132301),(0x46,0,0x6b4b8b8a9a78465614132301),(0x4c,0xbcab9a8978,0x6c9c9bab8947465614132301),(0x6c,0,0x6c6b8b8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d441 lb,d457 lb,d429 lb,d458 lb,trivial⟩

private theorem d268 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4b8b8a9a78465614132301 :=
  node lb full 0x4b8b8a9a78465614132301 0 [(0x3a,0,0x4b8b3a8a9a78465614132301),(0x3b,0,0x3b4b8b8a9a78465614132301),(0x6a,0,0x4b8b6a8a9a78465614132301),(0x6b,0,0x6b4b8b8a9a78465614132301)] [] [(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d440 lb,d456 lb,d453 lb,d457 lb,trivial⟩

private theorem d267 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a8a9a78465614132301 :=
  node lb full 0xbc6a8a9a78465614132301 0 [(0x48,0,0xbc6a488a9a78465614132301),(0x4c,0xac9b8a79,0x6cacbc9a4878465614132301),(0x6c,0,0x6cbc6a8a9a78465614132301),(0x8c,0,0x8cbc6a8a9a78465614132301)] [] [(0x46,23,23,false,[]),(0x68,20,20,false,[])]
    (by decide +kernel) ⟨d447 lb,d432 lb,d454 lb,d455 lb,trivial⟩

private theorem d266 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b6a8a9a78465614132301 :=
  node lb full 0x8b6a8a9a78465614132301 0 [(0x4b,0,0x4b8b6a8a9a78465614132301),(0x4c,0xbcab9a8978,0x9c6b9bab8947465614132301),(0x6c,0xbc,0x8c6b6a8a9a78465614132301),(0xbc,0xbcac8979695b4a39281706,0x3cacbc7a7989674514132301)] [] [(0x46,23,23,false,[]),(0x6b,23,23,true,[11])]
    (by decide +kernel) ⟨d453 lb,d426 lb,d452 lb,d398 lb,trivial⟩

private theorem d265 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b6a8a9a78465614132301 :=
  node lb full 0x6b6a8a9a78465614132301 0 [(0x3b,0,0x3b6b6a8a9a78465614132301),(0x48,0,0x6b6a488a9a78465614132301),(0x4c,0xbcab9a8978,0x6c6b9bab8947465614132301),(0x8c,0,0x8c6b6a8a9a78465614132301)] [] [(0x4b,21,21,true,[11]),(0x8b,20,20,false,[]),(0xbc,20,23,true,[12])]
    (by decide +kernel) ⟨d451 lb,d445 lb,d424 lb,d452 lb,trivial⟩

private theorem d264 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc488a9a78465614132301 :=
  node lb full 0xbc488a9a78465614132301 0 [(0x3a,0,0xbc483a8a9a78465614132301),(0x6a,0,0xbc6a488a9a78465614132301),(0x8c,0,0x8cbc488a9a78465614132301)] [] [(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d439 lb,d447 lb,d450 lb,trivial⟩

private theorem d263 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b488a9a78465614132301 :=
  node lb full 0x8b488a9a78465614132301 0 [(0x3a,0,0x8b483a8a9a78465614132301),(0x3b,0,0x3b8b488a9a78465614132301),(0x6a,0,0x8b6a488a9a78465614132301),(0x6b,0,0x6b8b488a9a78465614132301)] [] [(0x4c,5,6,false,[4,5]),(0xbc,20,21,true,[6,12])]
    (by decide +kernel) ⟨d438 lb,d448 lb,d446 lb,d449 lb,trivial⟩

private theorem d262 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a488a9a78465614132301 :=
  node lb full 0x6a488a9a78465614132301 0 [(0x68,0,0x686a488a9a78465614132301),(0x6b,0,0x6b6a488a9a78465614132301),(0x6c,0xbc,0x6b6a488a9a78465614132301),(0x8b,0,0x8b6a488a9a78465614132301),(0x8c,0xbc,0x8b6a488a9a78465614132301),(0xbc,0,0xbc6a488a9a78465614132301)] [] [(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d444 lb,d445 lb,d445 lb,d446 lb,d446 lb,d447 lb,trivial⟩

private theorem d261 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a8a9a78465614132301 :=
  node lb full 0xbc3a8a9a78465614132301 0 [(0x3c,0,0x3cbc3a8a9a78465614132301),(0x48,0,0xbc483a8a9a78465614132301),(0x4c,0xac9b8a79,0x3cacbc9a4878465614132301),(0x8c,0,0x8cbc3a8a9a78465614132301)] [] [(0x34,4,23,false,[1]),(0x38,16,16,false,[])]
    (by decide +kernel) ⟨d442 lb,d439 lb,d431 lb,d443 lb,trivial⟩

private theorem d260 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b3a8a9a78465614132301 :=
  node lb full 0x8b3a8a9a78465614132301 0 [(0x3c,0xbc,0x8c3b3a8a9a78465614132301),(0x4b,0,0x4b8b3a8a9a78465614132301),(0x4c,0xbcab9a8978,0x9c3b9bab8947465614132301),(0x6b,0,0x6b8b3a8a9a78465614132301),(0xbc,0xbcac9c8c7c6c5b4a281706,0xacbc7a397989674514132301)] [] [(0x34,4,23,false,[1]),(0x3b,16,11,false,[8])]
    (by decide +kernel) ⟨d436 lb,d440 lb,d423 lb,d441 lb,d383 lb,trivial⟩

private theorem d259 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x483a8a9a78465614132301 :=
  node lb full 0x483a8a9a78465614132301 0 [(0x38,0,0x38483a8a9a78465614132301),(0x3b,0,0x483b3a8a9a78465614132301),(0x3c,0xbc,0x483b3a8a9a78465614132301),(0x8b,0,0x8b483a8a9a78465614132301),(0x8c,0xbc,0x8b483a8a9a78465614132301),(0xbc,0,0xbc483a8a9a78465614132301)] [] [(0x34,16,16,false,[]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d437 lb,d434 lb,d434 lb,d438 lb,d438 lb,d439 lb,trivial⟩

private theorem d258 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b3a8a9a78465614132301 :=
  node lb full 0x3b3a8a9a78465614132301 0 [(0x48,0,0x483b3a8a9a78465614132301),(0x4c,0xbcab9a8978,0x3c3b9bab8947465614132301),(0x6b,0,0x6b3b3a8a9a78465614132301),(0x8c,0,0x8c3b3a8a9a78465614132301)] [] [(0x4b,16,23,true,[11]),(0x8b,16,16,false,[]),(0xbc,16,23,true,[12])]
    (by decide +kernel) ⟨d434 lb,d421 lb,d435 lb,d436 lb,trivial⟩

private theorem d257 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a4878465614132301 :=
  node lb full 0xacbc9a4878465614132301 0 [(0x3c,0,0x3cacbc9a4878465614132301),(0x6c,0,0x6cacbc9a4878465614132301),(0x8c,0,0x8cacbc9a4878465614132301)] [] [(0x4a,5,6,false,[4,5])]
    (by decide +kernel) ⟨d431 lb,d432 lb,d433 lb,trivial⟩

private theorem d256 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab8947465614132301 :=
  node lb full 0x9c9bab8947465614132301 0 [(0x3b,0,0x9c3b9bab8947465614132301),(0x6b,0,0x9c6b9bab8947465614132301),(0x6c,0,0x6c9c9bab8947465614132301),(0x7c,0,0x7c9c9bab8947465614132301)] [] []
    (by decide +kernel) ⟨d423 lb,d426 lb,d429 lb,d430 lb,trivial⟩

private theorem d255 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x799bab8947465614132301 :=
  node lb full 0x799bab8947465614132301 0 [(0x39,0,0x39799bab8947465614132301),(0x3b,0,0x793b9bab8947465614132301),(0x69,0,0x69799bab8947465614132301),(0x6b,0,0x796b9bab8947465614132301)] [] [(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d427 lb,d422 lb,d428 lb,d425 lb,trivial⟩

private theorem d254 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b9bab8947465614132301 :=
  node lb full 0x6b9bab8947465614132301 0 [(0x6c,0,0x6c6b9bab8947465614132301),(0x79,0,0x796b9bab8947465614132301),(0x7c,0xbcab9a89,0x6cacbc9a7847465614132301),(0x9c,0,0x9c6b9bab8947465614132301)] [] [(0x67,21,21,true,[7]),(0x69,20,20,false,[])]
    (by decide +kernel) ⟨d424 lb,d425 lb,d403 lb,d426 lb,trivial⟩

private theorem d253 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b9bab8947465614132301 :=
  node lb full 0x3b9bab8947465614132301 0 [(0x37,0,0x373b9bab8947465614132301),(0x3c,0,0x3c3b9bab8947465614132301),(0x79,0,0x793b9bab8947465614132301),(0x7c,0xbcab9a89,0x3cacbc9a7847465614132301),(0x9c,0,0x9c3b9bab8947465614132301)] [] [(0x39,16,16,false,[])]
    (by decide +kernel) ⟨d420 lb,d421 lb,d422 lb,d402 lb,d423 lb,trivial⟩

private theorem d252 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab798947465614132301 :=
  node lb full 0x7bab798947465614132301 0 [(0x39,0,0x7bab39798947465614132301),(0x3b,0,0x3b7bab798947465614132301),(0x69,0,0x7bab69798947465614132301),(0x6b,0,0x6b7bab798947465614132301)] [] [(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d411 lb,d418 lb,d414 lb,d419 lb,trivial⟩

private theorem d251 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7a798947465614132301 :=
  node lb full 0xbc7a798947465614132301 0 [(0x39,0,0xbc7a39798947465614132301),(0x69,0,0xbc7a69798947465614132301),(0xac,0,0xacbc7a798947465614132301)] [] []
    (by decide +kernel) ⟨d409 lb,d413 lb,d417 lb,trivial⟩

private theorem d250 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7a798947465614132301 :=
  node lb full 0xab7a798947465614132301 0 [(0x39,0,0xab7a39798947465614132301),(0x3b,0,0x3bab7a798947465614132301),(0x69,0,0xab7a69798947465614132301),(0x6b,0,0x6bab7a798947465614132301)] [] []
    (by decide +kernel) ⟨d408 lb,d415 lb,d412 lb,d416 lb,trivial⟩

private theorem d249 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab69798947465614132301 :=
  node lb full 0xab69798947465614132301 0 [(0x7b,0,0x7bab69798947465614132301),(0x7c,0xbcab,0xbc7a69798947465614132301),(0xbc,0xbcac9c8b7a69584736251403,0x9cacbc7a7989474656341201)] [] [(0x67,20,20,false,[]),(0x6b,21,21,true,[11]),(0x6c,20,21,true,[12])]
    (by decide +kernel) ⟨d414 lb,d413 lb,d356 lb,trivial⟩

private theorem d248 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7a69798947465614132301 :=
  node lb full 0x7a69798947465614132301 0 [(0xab,0,0xab7a69798947465614132301),(0xac,0xbc,0xab7a69798947465614132301),(0xbc,0,0xbc7a69798947465614132301)] [] [(0x6a,23,23,true,[10]),(0x6b,20,21,true,[11]),(0x6c,20,21,true,[12])]
    (by decide +kernel) ⟨d412 lb,d412 lb,d413 lb,trivial⟩

private theorem d247 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab39798947465614132301 :=
  node lb full 0xab39798947465614132301 0 [(0x3b,0,0x3bab39798947465614132301),(0x3c,0xbcab,0xbc3a39798947465614132301),(0x7b,0,0x7bab39798947465614132301),(0x7c,0xbcab,0xbc7a39798947465614132301),(0xbc,0xbcac9c8b7a69584736251403,0x6cacbc7a7989474656341201)] [] [(0x37,16,16,false,[])]
    (by decide +kernel) ⟨d410 lb,d407 lb,d411 lb,d409 lb,d355 lb,trivial⟩

private theorem d246 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7a39798947465614132301 :=
  node lb full 0x7a39798947465614132301 0 [(0x3b,0xab,0x7b3a39798947465614132301),(0x3c,0xbcab,0x7b3a39798947465614132301),(0xab,0,0xab7a39798947465614132301),(0xac,0xbc,0xab7a39798947465614132301),(0xbc,0,0xbc7a39798947465614132301)] [] [(0x3a,16,10,false,[7])]
    (by decide +kernel) ⟨d406 lb,d406 lb,d408 lb,d408 lb,d409 lb,trivial⟩

private theorem d245 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a39798947465614132301 :=
  node lb full 0x3a39798947465614132301 0 [(0x6a,0,0x6a3a39798947465614132301),(0x7b,0,0x7b3a39798947465614132301),(0x7c,0xbc,0x7b3a39798947465614132301),(0xbc,0,0xbc3a39798947465614132301)] [] [(0x7a,16,16,false,[]),(0xab,16,23,true,[11]),(0xac,16,23,true,[12])]
    (by decide +kernel) ⟨d405 lb,d406 lb,d406 lb,d407 lb,trivial⟩

private theorem d244 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a7847465614132301 :=
  node lb full 0xacbc9a7847465614132301 0 [(0x3c,0,0x3cacbc9a7847465614132301),(0x6c,0,0x6cacbc9a7847465614132301),(0x8c,0,0x8cacbc9a7847465614132301)] [] []
    (by decide +kernel) ⟨d402 lb,d403 lb,d404 lb,trivial⟩

private theorem d243 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5b7bab7989674514132301 :=
  node lb full 0x5b7bab7989674514132301 0 [(0x39,0,0x5b7bab397989674514132301),(0x5c,0,0x5c5b7bab7989674514132301)] [] [(0x57,20,20,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d387 lb,d401 lb,trivial⟩

private theorem d242 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3b7bab7989674514132301 :=
  node lb full 0x3b7bab7989674514132301 0 [(0x3c,0,0x3c3b7bab7989674514132301),(0x59,0,0x3b7bab597989674514132301)] [] [(0x37,16,16,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d400 lb,d396 lb,trivial⟩

private theorem d241 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7a7989674514132301 :=
  node lb full 0xacbc7a7989674514132301 0 [(0x39,0,0xacbc7a397989674514132301),(0x3c,0,0x3cacbc7a7989674514132301),(0x59,0,0xacbc7a597989674514132301),(0x5c,0,0x5cacbc7a7989674514132301)] [] []
    (by decide +kernel) ⟨d383 lb,d398 lb,d392 lb,d399 lb,trivial⟩

private theorem d240 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab7a7989674514132301 :=
  node lb full 0x5bab7a7989674514132301 0 [(0x39,0,0x5bab7a397989674514132301),(0x5c,0,0x5c5bab7a7989674514132301)] [] []
    (by decide +kernel) ⟨d381 lb,d397 lb,trivial⟩

private theorem d239 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab597989674514132301 :=
  node lb full 0x7bab597989674514132301 0 [(0x3b,0,0x3b7bab597989674514132301),(0x5c,0xbcab,0x7cbc5a597989674514132301)] [] [(0x57,20,20,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d396 lb,d389 lb,trivial⟩

private theorem d238 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5bab597989674514132301 :=
  node lb full 0x5bab597989674514132301 0 [(0x3b,0,0x3b5bab597989674514132301),(0x57,0,0x575bab597989674514132301),(0x5c,0,0x5c5bab597989674514132301),(0x7c,0xbcab,0x5cbc7a597989674514132301)] [] []
    (by decide +kernel) ⟨d393 lb,d394 lb,d395 lb,d391 lb,trivial⟩

private theorem d237 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7a597989674514132301 :=
  node lb full 0xbc7a597989674514132301 0 [(0x5c,0,0x5cbc7a597989674514132301),(0xac,0,0xacbc7a597989674514132301)] [] [(0x5a,20,10,false,[7])]
    (by decide +kernel) ⟨d391 lb,d392 lb,trivial⟩

private theorem d236 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7a597989674514132301 :=
  node lb full 0xab7a597989674514132301 0 [(0x3b,0,0x3bab7a597989674514132301),(0x5c,0xbcab,0xbc7b5a597989674514132301)] [] []
    (by decide +kernel) ⟨d390 lb,d388 lb,trivial⟩

private theorem d235 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc5a597989674514132301 :=
  node lb full 0xbc5a597989674514132301 0 [(0x7c,0,0x7cbc5a597989674514132301)] [] [(0x7a,20,20,false,[]),(0xac,20,22,true,[12])]
    (by decide +kernel) ⟨d389 lb,trivial⟩

private theorem d234 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7b5a597989674514132301 :=
  node lb full 0x7b5a597989674514132301 0 [(0xbc,0,0xbc7b5a597989674514132301)] [] [(0xab,22,22,true,[11]),(0xac,20,22,true,[12])]
    (by decide +kernel) ⟨d388 lb,trivial⟩

private theorem d233 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab397989674514132301 :=
  node lb full 0x7bab397989674514132301 0 [(0x3c,0xbcab,0x7cbc3a397989674514132301),(0x5b,0,0x5b7bab397989674514132301)] [] [(0x37,16,16,false,[]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d380 lb,d387 lb,trivial⟩

private theorem d232 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3bab397989674514132301 :=
  node lb full 0x3bab397989674514132301 0 [(0x37,0,0x373bab397989674514132301),(0x3c,0,0x3c3bab397989674514132301),(0x5b,0,0x5b3bab397989674514132301),(0x7c,0xbcab,0x3cbc7a397989674514132301)] [] []
    (by decide +kernel) ⟨d384 lb,d385 lb,d386 lb,d382 lb,trivial⟩

private theorem d231 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7a397989674514132301 :=
  node lb full 0xbc7a397989674514132301 0 [(0x3c,0,0x3cbc7a397989674514132301),(0xac,0,0xacbc7a397989674514132301)] [] [(0x3a,16,10,false,[7])]
    (by decide +kernel) ⟨d382 lb,d383 lb,trivial⟩

private theorem d230 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7a397989674514132301 :=
  node lb full 0xab7a397989674514132301 0 [(0x3c,0xbcab,0xbc7b3a397989674514132301),(0x5b,0,0x5bab7a397989674514132301)] [] []
    (by decide +kernel) ⟨d379 lb,d381 lb,trivial⟩

private theorem d229 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc3a397989674514132301 :=
  node lb full 0xbc3a397989674514132301 0 [(0x7c,0,0x7cbc3a397989674514132301)] [] [(0x7a,16,16,false,[]),(0xac,16,22,true,[12])]
    (by decide +kernel) ⟨d380 lb,trivial⟩

private theorem d228 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7b3a397989674514132301 :=
  node lb full 0x7b3a397989674514132301 0 [(0xbc,0,0xbc7b3a397989674514132301)] [] [(0xab,22,22,true,[11]),(0xac,16,22,true,[12])]
    (by decide +kernel) ⟨d379 lb,trivial⟩

private theorem d227 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cbc6a8a9a784656341201 :=
  node lb full 0x6cbc6a8a9a784656341201 0 [(0x2c,0,0x2c6cbc6a8a9a784656341201),(0x46,0,0x466cbc6a8a9a784656341201),(0x48,0,0x6cbc6a488a9a784656341201),(0x68,0x68594837,0x466cbc6a8a9a784656341201)] [] []
    (by decide +kernel) ⟨d377 lb,d378 lb,d370 lb,d378 lb,trivial⟩

private theorem d226 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2b6b6a8a9a784656341201 :=
  node lb full 0x2b6b6a8a9a784656341201 0 [(0x24,0,0x242b6b6a8a9a784656341201),(0x28,0x594837,0x242b6b6a8a9a784656341201),(0x2c,0,0x2c2b6b6a8a9a784656341201),(0x48,0,0x2b6b6a488a9a784656341201),(0x4c,0xbcab9a8978,0x2c6c6b9bab89474656341201),(0x8c,0xbcab9a89785a4938,0x2c6c6b9bab89474656341201)] [] []
    (by decide +kernel) ⟨d375 lb,d375 lb,d376 lb,d367 lb,d357 lb,d357 lb,trivial⟩

private theorem d225 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cbc488a9a784656341201 :=
  node lb full 0x8cbc488a9a784656341201 0 [(0x2c,0,0x2c8cbc488a9a784656341201),(0x6a,0,0x8cbc6a488a9a784656341201),(0x6c,0,0x6c8cbc488a9a784656341201),(0xac,0x6a5937,0x6c8cbc488a9a784656341201)] [] [(0x48,27,27,true,[12])]
    (by decide +kernel) ⟨d373 lb,d371 lb,d374 lb,d374 lb,trivial⟩

private theorem d224 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2b8b488a9a784656341201 :=
  node lb full 0x2b8b488a9a784656341201 0 [(0x2c,0,0x2c2b8b488a9a784656341201),(0x6a,0,0x2b8b6a488a9a784656341201)] [] [(0x24,16,16,false,[]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d372 lb,d369 lb,trivial⟩

private theorem d223 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a488a9a784656341201 :=
  node lb full 0xbc6a488a9a784656341201 0 [(0x68,0,0xbc686a488a9a784656341201),(0x6c,0,0x6cbc6a488a9a784656341201),(0x8c,0,0x8cbc6a488a9a784656341201)] [] [(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d366 lb,d370 lb,d371 lb,trivial⟩

private theorem d222 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b6a488a9a784656341201 :=
  node lb full 0x8b6a488a9a784656341201 0 [(0x2b,0,0x2b8b6a488a9a784656341201),(0x6c,0xbc,0x8c6b6a488a9a784656341201)] [] [(0x4c,3,4,false,[3,4]),(0x6b,19,21,true,[11]),(0xbc,19,21,true,[12])]
    (by decide +kernel) ⟨d369 lb,d368 lb,trivial⟩

private theorem d221 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b6a488a9a784656341201 :=
  node lb full 0x6b6a488a9a784656341201 0 [(0x2b,0,0x2b6b6a488a9a784656341201),(0x8c,0,0x8c6b6a488a9a784656341201)] [] [(0x4c,3,4,false,[3,4]),(0x8b,19,23,true,[11]),(0xbc,19,23,true,[12])]
    (by decide +kernel) ⟨d367 lb,d368 lb,trivial⟩

private theorem d220 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x686a488a9a784656341201 :=
  node lb full 0x686a488a9a784656341201 0 [(0x28,0,0x28686a488a9a784656341201),(0x6b,0,0x6b686a488a9a784656341201),(0x6c,0xbc,0x6b686a488a9a784656341201),(0xbc,0,0xbc686a488a9a784656341201)] [] [(0x4b,3,4,false,[3,4]),(0x4c,3,4,false,[3,4]),(0x8b,19,21,true,[11]),(0x8c,19,21,true,[12])]
    (by decide +kernel) ⟨d364 lb,d365 lb,d365 lb,d366 lb,trivial⟩

private theorem d219 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a48784656341201 :=
  node lb full 0x8cacbc9a48784656341201 0 [] [] [(0x48,25,25,false,[]),(0x4a,3,4,false,[3,4]),(0x8a,23,23,false,[])]
    (by decide +kernel) trivial

private theorem d218 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc9a48784656341201 :=
  node lb full 0x6cacbc9a48784656341201 0 [] [] [(0x46,25,25,false,[]),(0x4a,3,4,false,[3,4]),(0x6a,19,19,false,[])]
    (by decide +kernel) trivial

private theorem d217 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7c9c9bab89474656341201 :=
  node lb full 0x7c9c9bab89474656341201 0 [(0x2c,0,0x2c7c9c9bab89474656341201),(0x6b,0,0x7c9c6b9bab89474656341201),(0x6c,0,0x6c7c9c9bab89474656341201),(0xbc,0x6b5a4938,0x6c7c9c9bab89474656341201)] [] []
    (by decide +kernel) ⟨d362 lb,d360 lb,d363 lb,d363 lb,trivial⟩

private theorem d216 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x29799bab89474656341201 :=
  node lb full 0x29799bab89474656341201 0 [(0x2c,0,0x2c29799bab89474656341201),(0x6b,0,0x29796b9bab89474656341201)] [] [(0x27,16,16,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d361 lb,d359 lb,trivial⟩

private theorem d215 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c6b9bab89474656341201 :=
  node lb full 0x9c6b9bab89474656341201 0 [(0x7c,0,0x7c9c6b9bab89474656341201)] [] [(0x67,7,24,false,[4]),(0x6c,19,12,false,[9])]
    (by decide +kernel) ⟨d360 lb,trivial⟩

private theorem d214 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x796b9bab89474656341201 :=
  node lb full 0x796b9bab89474656341201 0 [(0x29,0,0x29796b9bab89474656341201),(0x6c,0,0x796c6b9bab89474656341201)] [] [(0x67,19,19,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d359 lb,d358 lb,trivial⟩

private theorem d213 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6c6b9bab89474656341201 :=
  node lb full 0x6c6b9bab89474656341201 0 [(0x2c,0,0x2c6c6b9bab89474656341201),(0x79,0,0x796c6b9bab89474656341201)] [] [(0x7c,19,19,true,[12]),(0x9c,19,19,false,[])]
    (by decide +kernel) ⟨d357 lb,d358 lb,trivial⟩

private theorem d212 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7a7989474656341201 :=
  node lb full 0xacbc7a7989474656341201 0 [(0x29,0,0xacbc7a297989474656341201),(0x2c,0,0x2cacbc7a7989474656341201),(0x6c,0,0x6cacbc7a7989474656341201),(0x9c,0,0x9cacbc7a7989474656341201)] [] []
    (by decide +kernel) ⟨d350 lb,d354 lb,d355 lb,d356 lb,trivial⟩

private theorem d211 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab297989474656341201 :=
  node lb full 0x7bab297989474656341201 0 [(0x2c,0xbcab,0x7cbc2a297989474656341201)] [] [(0x27,16,16,false,[]),(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d348 lb,trivial⟩

private theorem d210 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2bab297989474656341201 :=
  node lb full 0x2bab297989474656341201 0 [(0x27,0,0x272bab297989474656341201),(0x2c,0,0x2c2bab297989474656341201),(0x6b,0,0x6b2bab297989474656341201),(0x7c,0xbcab,0x2cbc7a297989474656341201)] [] []
    (by decide +kernel) ⟨d351 lb,d352 lb,d353 lb,d349 lb,trivial⟩

private theorem d209 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7a297989474656341201 :=
  node lb full 0xbc7a297989474656341201 0 [(0x2c,0,0x2cbc7a297989474656341201),(0xac,0,0xacbc7a297989474656341201)] [] [(0x2a,16,10,false,[7])]
    (by decide +kernel) ⟨d349 lb,d350 lb,trivial⟩

private theorem d208 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7a297989474656341201 :=
  node lb full 0xab7a297989474656341201 0 [(0x2c,0xbcab,0xbc7b2a297989474656341201)] [] []
    (by decide +kernel) ⟨d347 lb,trivial⟩

private theorem d207 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc2a297989474656341201 :=
  node lb full 0xbc2a297989474656341201 0 [(0x6a,0,0xbc6a2a297989474656341201),(0x7c,0,0x7cbc2a297989474656341201)] [] [(0x7a,16,16,false,[]),(0xac,16,16,true,[12])]
    (by decide +kernel) ⟨d346 lb,d348 lb,trivial⟩

private theorem d206 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7b2a297989474656341201 :=
  node lb full 0x7b2a297989474656341201 0 [(0x6a,0,0x7b6a2a297989474656341201),(0xbc,0,0xbc7b2a297989474656341201)] [] [(0xab,24,24,true,[11]),(0xac,16,23,true,[12])]
    (by decide +kernel) ⟨d345 lb,d347 lb,trivial⟩

private theorem d205 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a2a297989474656341201 :=
  node lb full 0x6a2a297989474656341201 0 [(0x6b,0,0x6b6a2a297989474656341201),(0x6c,0xbc,0x6b6a2a297989474656341201),(0x7b,0,0x7b6a2a297989474656341201),(0x7c,0xbc,0x7b6a2a297989474656341201),(0xbc,0,0xbc6a2a297989474656341201)] [] [(0x67,16,7,false,[4])]
    (by decide +kernel) ⟨d344 lb,d344 lb,d345 lb,d345 lb,d346 lb,trivial⟩

private theorem d204 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8cacbc9a78474656341201 :=
  node lb full 0x8cacbc9a78474656341201 0 [] [] [(0x8a,23,23,false,[])]
    (by decide +kernel) trivial

private theorem d203 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6cacbc9a78474656341201 :=
  node lb full 0x6cacbc9a78474656341201 0 [] [] [(0x6a,19,19,false,[])]
    (by decide +kernel) trivial

private theorem d202 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2cacbc7a79896745341201 :=
  node lb full 0x2cacbc7a79896745341201 0 [] [] [(0x2a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d201 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab8937576745132301 :=
  node lb full 0x9bab8937576745132301 0 [(0x15,0,0x9bab893715576745132301),(0x19,0x7b6a5948,0x3b9bab8915576745132301),(0x1c,0xbcab9a8978675645,0xacbc9a3868785614132301),(0x39,0,0x399bab8937576745132301),(0x3b,0,0x3b9bab8937576745132301),(0x3c,0xbcab9a89,0xacbc9a3837576745132301),(0x59,0x7b6a59482a1908,0x3b9bab8915576745132301),(0x5c,0xbcab9a8978675645271605,0xacbc9a3868785614132301),(0x9c,0xbcac9b8a7c6b5a4938271605,0x8cacbc9a68785614132301)] [] [(0x13,20,20,false,[]),(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d324 lb,d331 lb,d287 lb,d342 lb,d343 lb,d334 lb,d331 lb,d287 lb,d297 lb,trivial⟩

private theorem d200 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab398937576745132301 :=
  node lb full 0xab398937576745132301 0 [(0x13,0,0xab13398937576745132301),(0x15,0,0xab39893715576745132301),(0x1b,0x9b8a79685746,0x3bab397989671545132301),(0x1c,0xbcab9a8978675645,0xbc3a9a3868785614132301),(0x35,0x35261504,0xab13398937576745132301),(0x3b,0,0xab3a398937576745132301),(0x3c,0xbcab,0xbc3a398937576745132301),(0x5b,0x9b8a79685746281706,0x3bab397989671545132301),(0x5c,0xbcab9a8978675645271605,0xbc3a9a3868785614132301),(0x9b,0,0x9bab398937576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x6cbc6a8a9a784656341201)] [] []
    (by decide +kernel) ⟨d337 lb,d319 lb,d299 lb,d285 lb,d337 lb,d339 lb,d340 lb,d299 lb,d285 lb,d341 lb,d227 lb,trivial⟩

private theorem d199 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a398937576745132301 :=
  node lb full 0x3a398937576745132301 0 [(0x15,0,0x3a39893715576745132301),(0x1a,0,0x1a3a398937576745132301),(0x1b,0xab9a8978675645,0x3b3a9a3868785614132301),(0x1c,0xbcab9a8978675645,0x3b3a9a3868785614132301),(0x5a,0x261504,0x1a3a398937576745132301),(0x5b,0xab9a8978675645271605,0x3b3a9a3868785614132301),(0x5c,0xbcab9a8978675645271605,0x3b3a9a3868785614132301),(0xab,0,0xab3a398937576745132301),(0xac,0xbc,0xab3a398937576745132301),(0xbc,0,0xbc3a398937576745132301)] [] []
    (by decide +kernel) ⟨d317 lb,d338 lb,d284 lb,d284 lb,d338 lb,d284 lb,d284 lb,d339 lb,d339 lb,d340 lb,trivial⟩

private theorem d198 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x13398937576745132301 :=
  node lb full 0x13398937576745132301 0 [(0x35,0,0x3513398937576745132301),(0x3a,0,0x3a13398937576745132301),(0x3b,0xab,0x3a13398937576745132301),(0x3c,0xbcab,0x3a13398937576745132301),(0x5a,0x9a897867564536271305,0x363a9a3868785614132301),(0x5b,0xab9a897867564536271305,0x363a9a3868785614132301),(0x5c,0xbcab9a897867564536271305,0x363a9a3868785614132301),(0xab,0,0xab13398937576745132301),(0xac,0xbc,0xab13398937576745132301),(0xbc,0xbcac,0xab13398937576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d335 lb,d336 lb,d336 lb,d336 lb,d283 lb,d283 lb,d283 lb,d337 lb,d337 lb,d337 lb,trivial⟩

private theorem d197 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a3837576745132301 :=
  node lb full 0xbc9a3837576745132301 0 [(0x15,0,0xbc9a383715576745132301),(0x1a,0x9a8a79685746,0xbc3a397989671545132301),(0x1c,0xbcac9b8a79685746,0xbc3a397989671545132301),(0x5a,0x9a8a79685746281706,0xbc3a397989671545132301),(0x5c,0xbcac9b8a79685746281706,0xbc3a397989671545132301),(0xac,0,0xacbc9a3837576745132301)] [] [(0x18,20,20,false,[]),(0x58,16,16,false,[]),(0x8a,16,20,true,[10]),(0x8c,16,20,true,[12])]
    (by decide +kernel) ⟨d313 lb,d298 lb,d298 lb,d298 lb,d298 lb,d334 lb,trivial⟩

private theorem d196 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab8915576745132301 :=
  node lb full 0x9bab8915576745132301 0 [(0x37,0,0x9bab893715576745132301),(0x3b,0,0x3b9bab8915576745132301),(0x59,0,0x599bab8915576745132301),(0x5b,0,0x5b9bab8915576745132301),(0x5c,0xbcab9a89,0xacbc9a5815576745132301),(0x7b,0x372604,0x3b9bab8915576745132301),(0x9c,0xbcac9b8a7c6b5a4938271605,0x6aacbc9a68785614132301)] [] [(0x19,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d324 lb,d331 lb,d332 lb,d333 lb,d325 lb,d331 lb,d296 lb,trivial⟩

private theorem d195 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab598915576745132301 :=
  node lb full 0xab598915576745132301 0 [(0x37,0,0xab59893715576745132301),(0x39,0,0xab39598915576745132301),(0x5b,0,0xab5a598915576745132301),(0x5c,0xbcab,0xbc5a598915576745132301),(0x79,0x372604,0xab39598915576745132301),(0x9b,0,0x9bab598915576745132301),(0xbc,0xbcac9c8b7a69584736251403,0x8cbc488a9a784656341201)] [] [(0x15,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d323 lb,d327 lb,d328 lb,d329 lb,d327 lb,d330 lb,d225 lb,trivial⟩

private theorem d194 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a598915576745132301 :=
  node lb full 0x5a598915576745132301 0 [(0x37,0,0x5a59893715576745132301),(0x39,0,0x5a39598915576745132301),(0x79,0x372604,0x5a39598915576745132301),(0xab,0,0xab5a598915576745132301),(0xac,0xbc,0xab5a598915576745132301),(0xbc,0,0xbc5a598915576745132301)] [] [(0x1a,24,24,true,[9]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d322 lb,d326 lb,d326 lb,d328 lb,d328 lb,d329 lb,trivial⟩

private theorem d193 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39598915576745132301 :=
  node lb full 0x39598915576745132301 0 [(0x37,0,0x3959893715576745132301),(0x5a,0,0x5a39598915576745132301),(0x5b,0xab,0x5a39598915576745132301),(0x5c,0xbcab,0x5a39598915576745132301),(0xab,0,0xab39598915576745132301),(0xac,0xbc,0xab39598915576745132301),(0xbc,0xbcac,0xab39598915576745132301)] [] [(0x15,24,24,false,[]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x35,16,16,false,[]),(0x3a,16,18,true,[10]),(0x3b,16,18,true,[11]),(0x3c,16,18,true,[12])]
    (by decide +kernel) ⟨d321 lb,d326 lb,d326 lb,d326 lb,d327 lb,d327 lb,d327 lb,trivial⟩

private theorem d192 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a5815576745132301 :=
  node lb full 0xbc9a5815576745132301 0 [(0x37,0,0xbc9a583715576745132301),(0xac,0,0xacbc9a5815576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x8a,16,18,true,[3,10]),(0x8c,16,18,true,[3,12])]
    (by decide +kernel) ⟨d315 lb,d325 lb,trivial⟩

private theorem d191 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab893715576745132301 :=
  node lb full 0xab893715576745132301 0 [(0x35,0,0xab89353715576745132301),(0x39,0,0xab39893715576745132301),(0x3b,0x9b8a,0xab39893715576745132301),(0x3c,0xbcab9a89,0xbc9a383715576745132301),(0x59,0,0xab59893715576745132301),(0x5b,0x9b8a,0xab59893715576745132301),(0x5c,0xbcab9a89,0xbc9a583715576745132301),(0x9b,0,0x9bab893715576745132301),(0x9c,0xbcab9a897a69584736251403,0xbc6a488a9a784656341201),(0xbc,0xbcac9c8b7a69584736251403,0xbc6a488a9a784656341201)] [] [(0x19,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d309 lb,d319 lb,d319 lb,d313 lb,d323 lb,d323 lb,d315 lb,d324 lb,d223 lb,d223 lb,trivial⟩

private theorem d190 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x59893715576745132301 :=
  node lb full 0x59893715576745132301 0 [(0x35,0,0x3559893715576745132301),(0x39,0,0x3959893715576745132301),(0x3a,0x9a89,0x5a9a383715576745132301),(0x3b,0xab9a89,0x5a9a383715576745132301),(0x3c,0xbcab9a89,0x5a9a383715576745132301),(0x5a,0,0x5a59893715576745132301),(0x5b,0xab,0x5a59893715576745132301),(0x5c,0xbcab,0x5a59893715576745132301),(0xab,0,0xab59893715576745132301),(0xac,0xbc,0xab59893715576745132301),(0xbc,0xbcac,0xab59893715576745132301)] [] [(0x15,24,24,true,[9]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d320 lb,d321 lb,d312 lb,d312 lb,d312 lb,d322 lb,d322 lb,d322 lb,d323 lb,d323 lb,d323 lb,trivial⟩

private theorem d189 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39893715576745132301 :=
  node lb full 0x39893715576745132301 0 [(0x35,0,0x3539893715576745132301),(0x3a,0,0x3a39893715576745132301),(0x3b,0xab,0x3a39893715576745132301),(0x3c,0xbcab,0x3a39893715576745132301),(0x59,0,0x5939893715576745132301),(0x5a,0x9a89,0x3a9a583715576745132301),(0x5b,0xab9a89,0x3a9a583715576745132301),(0x5c,0xbcab9a89,0x3a9a583715576745132301),(0xab,0,0xab39893715576745132301),(0xac,0xbc,0xab39893715576745132301),(0xbc,0xbcac,0xab39893715576745132301)] [] [(0x13,24,24,true,[9]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d316 lb,d317 lb,d317 lb,d317 lb,d318 lb,d314 lb,d314 lb,d314 lb,d319 lb,d319 lb,d319 lb,trivial⟩

private theorem d188 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a583715576745132301 :=
  node lb full 0x9a583715576745132301 0 [(0x3a,0,0x3a9a583715576745132301),(0x3b,0xab9a89,0xab59383715576745132301),(0x3c,0xbcab9a89,0xab59383715576745132301),(0xab,0x8b7a69584736251403,0x8b6a488a9a784656341201),(0xac,0xbc8b7a69584736251403,0x8b6a488a9a784656341201),(0xbc,0,0xbc9a583715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x38,16,18,true,[8]),(0x8a,16,18,true,[10]),(0x8b,16,18,true,[11]),(0x8c,16,18,true,[12])]
    (by decide +kernel) ⟨d314 lb,d311 lb,d311 lb,d222 lb,d222 lb,d315 lb,trivial⟩

private theorem d187 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a383715576745132301 :=
  node lb full 0x9a383715576745132301 0 [(0x5a,0,0x5a9a383715576745132301),(0x5b,0xab9a,0xab59383715576745132301),(0x5c,0xbcab9a,0xab59383715576745132301),(0xab,0x8b7a69584736251403,0x6b6a488a9a784656341201),(0xac,0xbc8b7a69584736251403,0x6b6a488a9a784656341201),(0xbc,0,0xbc9a383715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x58,16,20,true,[8]),(0x8a,16,20,true,[10]),(0x8b,16,20,true,[11]),(0x8c,16,20,true,[12])]
    (by decide +kernel) ⟨d312 lb,d311 lb,d311 lb,d221 lb,d221 lb,d313 lb,trivial⟩

private theorem d186 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x59383715576745132301 :=
  node lb full 0x59383715576745132301 0 [(0x89,0,0x8959383715576745132301),(0xab,0,0xab59383715576745132301),(0xac,0xbc,0xab59383715576745132301),(0xbc,0xbcac,0xab59383715576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x8a,16,20,true,[10]),(0x8b,16,20,true,[11]),(0x8c,16,20,true,[12]),(0x9a,16,18,true,[10]),(0x9b,16,18,true,[11]),(0x9c,16,18,true,[12])]
    (by decide +kernel) ⟨d310 lb,d311 lb,d311 lb,d311 lb,trivial⟩

private theorem d185 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x89353715576745132301 :=
  node lb full 0x89353715576745132301 0 [(0x39,0,0x3989353715576745132301),(0x3a,0x9a89,0x9a38353715576745132301),(0x3b,0xab9a89,0x9a38353715576745132301),(0x3c,0xbcab9a89,0x9a38353715576745132301),(0x59,0,0x5989353715576745132301),(0x9a,0x9a897a69584736251403,0x686a488a9a784656341201),(0x9b,0xab9a897a69584736251403,0x686a488a9a784656341201),(0x9c,0xbcab9a897a69584736251403,0x686a488a9a784656341201),(0xab,0,0xab89353715576745132301),(0xac,0xbc,0xab89353715576745132301),(0xbc,0xbcac,0xab89353715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x5a,16,18,true,[10]),(0x5b,16,18,true,[11]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d307 lb,d306 lb,d306 lb,d306 lb,d308 lb,d220 lb,d220 lb,d220 lb,d309 lb,d309 lb,d309 lb,trivial⟩

private theorem d184 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x38353715576745132301 :=
  node lb full 0x38353715576745132301 0 [(0x89,0,0x8938353715576745132301),(0x8a,0x9a,0x8938353715576745132301),(0x8b,0xab9a,0x8938353715576745132301),(0x8c,0xbcab9a,0x8938353715576745132301),(0x9a,0,0x9a38353715576745132301),(0x9b,0xab,0x9a38353715576745132301),(0x9c,0xbcab,0x9a38353715576745132301),(0xab,0xab9b,0x9a38353715576745132301),(0xac,0xbcab9b,0x9a38353715576745132301),(0xbc,0xac9b,0x9a38353715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x58,8,8,false,[3]),(0x59,16,18,true,[9]),(0x5a,16,18,true,[10]),(0x5b,16,18,true,[11]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d305 lb,d305 lb,d305 lb,d305 lb,d306 lb,d306 lb,d306 lb,d306 lb,d306 lb,d306 lb,trivial⟩

private theorem d183 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab7989671545132301 :=
  node lb full 0x7bab7989671545132301 0 [(0x39,0,0x7bab397989671545132301),(0x3b,0x9b5b4a35281706,0x7bab597989671545132301),(0x59,0,0x7bab597989671545132301),(0x5b,0,0x5b7bab7989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d300 lb,d303 lb,d303 lb,d304 lb,trivial⟩

private theorem d182 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab597989671545132301 :=
  node lb full 0xab597989671545132301 0 [(0x5b,0,0x5bab597989671545132301),(0x5c,0xbcab,0xbc5a597989671545132301),(0x7b,0,0x7bab597989671545132301),(0x7c,0xbcab9a7868584938271605,0xbc3a6a9a68785614132301),(0xbc,0xbcac9c8b7a69584736251403,0x8cacbc9a48784656341201)] [] [(0x15,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x57,20,20,false,[])]
    (by decide +kernel) ⟨d302 lb,d301 lb,d303 lb,d295 lb,d219 lb,trivial⟩

private theorem d181 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a597989671545132301 :=
  node lb full 0x5a597989671545132301 0 [(0x7b,0xab9a7868584938271605,0x3b3a6a9a68785614132301),(0x7c,0xbcab9a7868584938271605,0x3b3a6a9a68785614132301),(0xbc,0,0xbc5a597989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1a,22,22,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x7a,20,20,false,[]),(0xab,20,22,true,[11]),(0xac,20,22,true,[12])]
    (by decide +kernel) ⟨d294 lb,d294 lb,d301 lb,trivial⟩

private theorem d180 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab397989671545132301 :=
  node lb full 0xab397989671545132301 0 [(0x3b,0,0x3bab397989671545132301),(0x3c,0xbcab,0xbc3a397989671545132301),(0x7b,0,0x7bab397989671545132301),(0x7c,0xbcab9a8a7a6a5a49271605,0xbc6a9a3868785614132301),(0xbc,0xbcac9c8b7a69584736251403,0x6cacbc9a48784656341201)] [] [(0x13,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x37,16,16,false,[])]
    (by decide +kernel) ⟨d299 lb,d298 lb,d300 lb,d286 lb,d218 lb,trivial⟩

private theorem d179 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a397989671545132301 :=
  node lb full 0x3a397989671545132301 0 [(0x7b,0xab9b8b7b6b5b4a271605,0x6bab393868785614132301),(0x7c,0xbcab9b8b7b6b5b4a271605,0x6bab393868785614132301),(0xbc,0,0xbc3a397989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1a,22,22,false,[]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x7a,16,16,false,[]),(0xab,16,22,true,[11]),(0xac,16,22,true,[12])]
    (by decide +kernel) ⟨d275 lb,d275 lb,d298 lb,trivial⟩

private theorem d178 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a68785614132301 :=
  node lb full 0xacbc9a68785614132301 0 [(0x38,0,0xacbc9a3868785614132301),(0x3c,0x8c7b6a59,0xacbc9a3868785614132301),(0x46,0,0xacbc9a4668785614132301),(0x4a,0x8c7b6a59,0xacbc9a4668785614132301),(0x6a,0,0x6aacbc9a68785614132301),(0x8c,0,0x8cacbc9a68785614132301)] [] []
    (by decide +kernel) ⟨d287 lb,d287 lb,d288 lb,d288 lb,d296 lb,d297 lb,trivial⟩

private theorem d177 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a9a68785614132301 :=
  node lb full 0xbc6a9a68785614132301 0 [(0x38,0,0xbc6a9a3868785614132301),(0x3a,0,0xbc3a6a9a68785614132301),(0x4c,0xac9b8a796857,0x8cbc8a9a78465614132301)] [] [(0x46,5,6,false,[4,5]),(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d286 lb,d295 lb,d270 lb,trivial⟩

private theorem d176 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a6a9a68785614132301 :=
  node lb full 0x3a6a9a68785614132301 0 [(0x3b,0,0x3b3a6a9a68785614132301),(0x3c,0xbc,0x3b3a6a9a68785614132301),(0x4b,0xab9a89786756,0x3b7bab7989674514132301),(0x4c,0xbcab9a89786756,0x3b7bab7989674514132301),(0xbc,0,0xbc3a6a9a68785614132301)] [] [(0x34,4,25,false,[1]),(0x36,16,16,false,[]),(0x46,5,6,false,[4,5]),(0x6b,5,6,false,[5,6]),(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d294 lb,d294 lb,d242 lb,d242 lb,d295 lb,trivial⟩

private theorem d175 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab496968785614132301 :=
  node lb full 0xab496968785614132301 0 [(0x38,0,0xab49693868785614132301),(0x39,0,0xab39496968785614132301),(0x4b,0,0xab4a496968785614132301),(0x4c,0xbcab,0xbc4a496968785614132301),(0x89,0x38271605,0xab39496968785614132301),(0x9b,0,0x9bab496968785614132301),(0xbc,0xbcac9c8b7a69584736251403,0x7c9c9bab89474656341201)] [] []
    (by decide +kernel) ⟨d280 lb,d290 lb,d291 lb,d292 lb,d290 lb,d293 lb,d217 lb,trivial⟩

private theorem d174 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4a496968785614132301 :=
  node lb full 0x4a496968785614132301 0 [(0x38,0,0x4a49693868785614132301),(0x39,0,0x4a39496968785614132301),(0x89,0x38271605,0x4a39496968785614132301),(0xab,0,0xab4a496968785614132301),(0xac,0xbc,0xab4a496968785614132301),(0xbc,0,0xbc4a496968785614132301)] [] []
    (by decide +kernel) ⟨d279 lb,d289 lb,d289 lb,d291 lb,d291 lb,d292 lb,trivial⟩

private theorem d173 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39496968785614132301 :=
  node lb full 0x39496968785614132301 0 [(0x38,0,0x3949693868785614132301),(0x4a,0,0x4a39496968785614132301),(0x4b,0xab,0x4a39496968785614132301),(0x4c,0xbcab,0x4a39496968785614132301),(0xab,0,0xab39496968785614132301),(0xac,0xbc,0xab39496968785614132301),(0xbc,0xbcac,0xab39496968785614132301)] [] [(0x34,16,16,false,[]),(0x3a,16,18,true,[10]),(0x3b,16,18,true,[11]),(0x3c,16,18,true,[12])]
    (by decide +kernel) ⟨d278 lb,d289 lb,d289 lb,d289 lb,d290 lb,d290 lb,d290 lb,trivial⟩

private theorem d172 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a4668785614132301 :=
  node lb full 0xbc9a4668785614132301 0 [(0x38,0,0xbc9a463868785614132301),(0xac,0,0xacbc9a4668785614132301)] [] [(0x4a,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d277 lb,d288 lb,trivial⟩

private theorem d171 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a3868785614132301 :=
  node lb full 0xbc9a3868785614132301 0 [(0x3a,0,0xbc3a9a3868785614132301),(0x3c,0xac9b,0xbc3a9a3868785614132301),(0x46,0,0xbc9a463868785614132301),(0x4a,0x8a796857,0xbc3a8a9a78465614132301),(0x4c,0xac9b8a796857,0xbc3a8a9a78465614132301),(0x6a,0,0xbc6a9a3868785614132301),(0x6c,0xac9b,0xbc6a9a3868785614132301),(0xac,0,0xacbc9a3868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[])]
    (by decide +kernel) ⟨d285 lb,d285 lb,d277 lb,d261 lb,d261 lb,d286 lb,d286 lb,d287 lb,trivial⟩

private theorem d170 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a9a3868785614132301 :=
  node lb full 0x6a9a3868785614132301 0 [(0x3b,0xab9a,0x6bab393868785614132301),(0x3c,0xbcab9a,0x6bab393868785614132301),(0x4b,0xab9a89786756,0x7bab397989674514132301),(0x4c,0xbcab9a89786756,0x7bab397989674514132301),(0xbc,0,0xbc6a9a3868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[]),(0x46,5,6,false,[4,5]),(0x6b,5,6,false,[5,6]),(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d275 lb,d275 lb,d233 lb,d233 lb,d286 lb,trivial⟩

private theorem d169 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a9a3868785614132301 :=
  node lb full 0x3a9a3868785614132301 0 [(0x34,0,0x343a9a3868785614132301),(0x36,0,0x363a9a3868785614132301),(0x3b,0,0x3b3a9a3868785614132301),(0x3c,0xbc,0x3b3a9a3868785614132301),(0x46,0,0x3a9a463868785614132301),(0x4b,0xab9a89786756,0x3bab397989674514132301),(0x4c,0xbcab9a89786756,0x3bab397989674514132301),(0x6b,0xab9a,0x3bab693868785614132301),(0x6c,0xbcab9a,0x3bab693868785614132301),(0xbc,0,0xbc3a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d282 lb,d283 lb,d284 lb,d284 lb,d276 lb,d232 lb,d232 lb,d281 lb,d281 lb,d285 lb,trivial⟩

private theorem d168 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab693868785614132301 :=
  node lb full 0xab693868785614132301 0 [(0x3b,0,0x3bab693868785614132301),(0x3c,0xbcab9a,0xbc6a393868785614132301),(0x49,0,0xab49693868785614132301),(0x4b,0xab9b8a796857,0x8b3a8a9a78465614132301),(0x4c,0xbcab9a89786756,0xbc7a397989674514132301),(0x9b,0xab9b8a7968574b291807,0x8b3a8a9a78465614132301),(0x9c,0xbcab9a897867564a281706,0xbc7a397989674514132301),(0xbc,0xbcac9c8b7a69584736251403,0x9c6b9bab89474656341201)] [] [(0x34,4,21,false,[1]),(0x39,16,9,false,[6])]
    (by decide +kernel) ⟨d281 lb,d274 lb,d280 lb,d260 lb,d231 lb,d260 lb,d231 lb,d215 lb,trivial⟩

private theorem d167 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x49693868785614132301 :=
  node lb full 0x49693868785614132301 0 [(0x39,0,0x3949693868785614132301),(0x3a,0x9a,0x4a6a393868785614132301),(0x3b,0xab9a,0x4a6a393868785614132301),(0x3c,0xbcab9a,0x4a6a393868785614132301),(0x4a,0,0x4a49693868785614132301),(0x4b,0xab,0x4a49693868785614132301),(0x4c,0xbcab,0x4a49693868785614132301),(0xab,0,0xab49693868785614132301),(0xac,0xbc,0xab49693868785614132301),(0xbc,0xbcac,0xab49693868785614132301)] [] [(0x34,4,21,false,[1])]
    (by decide +kernel) ⟨d278 lb,d273 lb,d273 lb,d273 lb,d279 lb,d279 lb,d279 lb,d280 lb,d280 lb,d280 lb,trivial⟩

private theorem d166 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a463868785614132301 :=
  node lb full 0x9a463868785614132301 0 [(0x3a,0,0x3a9a463868785614132301),(0x3b,0xab9a,0xab46393868785614132301),(0x3c,0xbcab9a,0xab46393868785614132301),(0xab,0x8b7a69584736251403,0x796b9bab89474656341201),(0xac,0xbc8b7a69584736251403,0x796b9bab89474656341201),(0xbc,0,0xbc9a463868785614132301)] [] [(0x34,16,16,false,[]),(0x4a,5,6,false,[4,5]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d276 lb,d272 lb,d272 lb,d214 lb,d214 lb,d277 lb,trivial⟩

private theorem d165 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab393868785614132301 :=
  node lb full 0xab393868785614132301 0 [(0x46,0,0xab46393868785614132301),(0x4b,0xab9b8a796857,0x3b3a8a9a78465614132301),(0x4c,0xbcab9a89786756,0xbc3a397989674514132301),(0x6b,0,0x6bab393868785614132301),(0x6c,0xbcab,0xbc6a393868785614132301),(0xbc,0xbcac9c8b7a69584736251403,0x6c6b9bab89474656341201)] [] [(0x49,16,16,true,[9]),(0x69,16,16,false,[]),(0x9b,16,21,true,[11]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d272 lb,d258 lb,d229 lb,d275 lb,d274 lb,d213 lb,trivial⟩

private theorem d164 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a393868785614132301 :=
  node lb full 0x6a393868785614132301 0 [(0x4a,0,0x4a6a393868785614132301),(0x4b,0xab9a89786756,0x7b3a397989674514132301),(0x4c,0xbcab9a89786756,0x7b3a397989674514132301),(0xab,0xab9a897867564b281706,0x7b3a397989674514132301),(0xac,0xbcab9a897867564b281706,0x7b3a397989674514132301),(0xbc,0,0xbc6a393868785614132301)] [] [(0x49,16,16,true,[9]),(0x9a,21,21,true,[10]),(0x9b,16,21,true,[11]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d273 lb,d228 lb,d228 lb,d228 lb,d228 lb,d274 lb,trivial⟩

private theorem d163 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x46393868785614132301 :=
  node lb full 0x46393868785614132301 0 [(0x69,0,0x6946393868785614132301),(0xab,0,0xab46393868785614132301),(0xac,0xbc,0xab46393868785614132301),(0xbc,0xbcac,0xab46393868785614132301)] [] [(0x49,16,16,false,[]),(0x4a,5,6,false,[4,5]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5]),(0x9a,16,21,true,[10]),(0x9b,16,21,true,[11]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d271 lb,d272 lb,d272 lb,d272 lb,trivial⟩

private theorem d162 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8a9a78465614132301 :=
  node lb full 0xbc8a9a78465614132301 0 [(0x3a,0,0xbc3a8a9a78465614132301),(0x48,0,0xbc488a9a78465614132301),(0x4c,0xac9b8a79,0xacbc9a4878465614132301),(0x6a,0,0xbc6a8a9a78465614132301),(0x8c,0,0x8cbc8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d261 lb,d264 lb,d257 lb,d267 lb,d270 lb,trivial⟩

private theorem d161 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b8a9a78465614132301 :=
  node lb full 0x8b8a9a78465614132301 0 [(0x3a,0,0x8b3a8a9a78465614132301),(0x4b,0,0x4b8b8a9a78465614132301),(0x4c,0xbcab9a8978,0x9c9bab8947465614132301),(0x6a,0,0x8b6a8a9a78465614132301),(0x6b,0,0x6b8b8a9a78465614132301),(0xbc,0xbcac9c8c7c6c5b4a39281706,0xacbc7a7989674514132301)] [] []
    (by decide +kernel) ⟨d260 lb,d268 lb,d256 lb,d266 lb,d269 lb,d241 lb,trivial⟩

private theorem d160 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a8a9a78465614132301 :=
  node lb full 0x6a8a9a78465614132301 0 [(0x48,0,0x6a488a9a78465614132301),(0x4b,0xab9a8978,0x6b9bab8947465614132301),(0x4c,0xbcab9a8978,0x6b9bab8947465614132301),(0x6b,0,0x6b6a8a9a78465614132301),(0x6c,0xbc,0x6b6a8a9a78465614132301),(0x8b,0,0x8b6a8a9a78465614132301),(0x8c,0xbc,0x8b6a8a9a78465614132301),(0xbc,0,0xbc6a8a9a78465614132301)] [] [(0x46,23,23,false,[]),(0x68,20,20,false,[])]
    (by decide +kernel) ⟨d262 lb,d254 lb,d254 lb,d265 lb,d265 lb,d266 lb,d266 lb,d267 lb,trivial⟩

private theorem d159 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488a9a78465614132301 :=
  node lb full 0x488a9a78465614132301 0 [(0x3a,0,0x483a8a9a78465614132301),(0x6a,0,0x6a488a9a78465614132301),(0x8b,0,0x8b488a9a78465614132301),(0x8c,0xbc,0x8b488a9a78465614132301),(0xbc,0,0xbc488a9a78465614132301)] [] [(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d259 lb,d262 lb,d263 lb,d263 lb,d264 lb,trivial⟩

private theorem d158 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a8a9a78465614132301 :=
  node lb full 0x3a8a9a78465614132301 0 [(0x3b,0,0x3b3a8a9a78465614132301),(0x3c,0xbc,0x3b3a8a9a78465614132301),(0x48,0,0x483a8a9a78465614132301),(0x4b,0xab9a8978,0x3b9bab8947465614132301),(0x4c,0xbcab9a8978,0x3b9bab8947465614132301),(0x8b,0,0x8b3a8a9a78465614132301),(0x8c,0xbc,0x8b3a8a9a78465614132301),(0xbc,0,0xbc3a8a9a78465614132301)] [] [(0x34,4,23,false,[1]),(0x38,16,16,false,[])]
    (by decide +kernel) ⟨d258 lb,d258 lb,d259 lb,d253 lb,d253 lb,d260 lb,d260 lb,d261 lb,trivial⟩

private theorem d157 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a4878465614132301 :=
  node lb full 0xbc9a4878465614132301 0 [(0xac,0,0xacbc9a4878465614132301)] [] [(0x4a,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d257 lb,trivial⟩

private theorem d156 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab8947465614132301 :=
  node lb full 0x9bab8947465614132301 0 [(0x3b,0,0x3b9bab8947465614132301),(0x6b,0,0x6b9bab8947465614132301),(0x79,0,0x799bab8947465614132301),(0x7c,0xbcab9a89,0xacbc9a7847465614132301),(0x9c,0,0x9c9bab8947465614132301)] [] []
    (by decide +kernel) ⟨d253 lb,d254 lb,d255 lb,d244 lb,d256 lb,trivial⟩

private theorem d155 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab798947465614132301 :=
  node lb full 0xab798947465614132301 0 [(0x39,0,0xab39798947465614132301),(0x69,0,0xab69798947465614132301),(0x7b,0,0x7bab798947465614132301),(0x7c,0xbcab,0xbc7a798947465614132301),(0xbc,0xbcac9c8b7a69584736251403,0xacbc7a7989474656341201)] [] []
    (by decide +kernel) ⟨d247 lb,d249 lb,d252 lb,d251 lb,d212 lb,trivial⟩

private theorem d154 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7a798947465614132301 :=
  node lb full 0x7a798947465614132301 0 [(0x39,0,0x7a39798947465614132301),(0x69,0,0x7a69798947465614132301),(0xab,0,0xab7a798947465614132301),(0xac,0xbc,0xab7a798947465614132301),(0xbc,0,0xbc7a798947465614132301)] [] []
    (by decide +kernel) ⟨d246 lb,d248 lb,d250 lb,d250 lb,d251 lb,trivial⟩

private theorem d153 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x69798947465614132301 :=
  node lb full 0x69798947465614132301 0 [(0x7a,0,0x7a69798947465614132301),(0x7b,0xab,0x7a69798947465614132301),(0x7c,0xbcab,0x7a69798947465614132301),(0xab,0,0xab69798947465614132301),(0xac,0xbc,0xab69798947465614132301),(0xbc,0xbcac,0xab69798947465614132301)] [] [(0x67,20,20,false,[]),(0x6a,20,21,true,[10]),(0x6b,20,21,true,[11]),(0x6c,20,21,true,[12])]
    (by decide +kernel) ⟨d248 lb,d248 lb,d248 lb,d249 lb,d249 lb,d249 lb,trivial⟩

private theorem d152 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x39798947465614132301 :=
  node lb full 0x39798947465614132301 0 [(0x3a,0,0x3a39798947465614132301),(0x3b,0xab,0x3a39798947465614132301),(0x3c,0xbcab,0x3a39798947465614132301),(0x7a,0,0x7a39798947465614132301),(0x7b,0xab,0x7a39798947465614132301),(0x7c,0xbcab,0x7a39798947465614132301),(0xab,0,0xab39798947465614132301),(0xac,0xbc,0xab39798947465614132301),(0xbc,0xbcac,0xab39798947465614132301)] [] [(0x37,16,16,false,[])]
    (by decide +kernel) ⟨d245 lb,d245 lb,d245 lb,d246 lb,d246 lb,d246 lb,d247 lb,d247 lb,d247 lb,trivial⟩

private theorem d151 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a7847465614132301 :=
  node lb full 0xbc9a7847465614132301 0 [(0xac,0,0xacbc9a7847465614132301)] [] []
    (by decide +kernel) ⟨d244 lb,trivial⟩

private theorem d150 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab7989674514132301 :=
  node lb full 0x7bab7989674514132301 0 [(0x39,0,0x7bab397989674514132301),(0x3b,0,0x3b7bab7989674514132301),(0x59,0,0x7bab597989674514132301),(0x5b,0,0x5b7bab7989674514132301)] [] [(0x7c,6,7,false,[6,7])]
    (by decide +kernel) ⟨d233 lb,d242 lb,d239 lb,d243 lb,trivial⟩

private theorem d149 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7a7989674514132301 :=
  node lb full 0xbc7a7989674514132301 0 [(0x39,0,0xbc7a397989674514132301),(0x59,0,0xbc7a597989674514132301),(0xac,0,0xacbc7a7989674514132301)] [] []
    (by decide +kernel) ⟨d231 lb,d237 lb,d241 lb,trivial⟩

private theorem d148 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7a7989674514132301 :=
  node lb full 0xab7a7989674514132301 0 [(0x39,0,0xab7a397989674514132301),(0x3b,0x9b5b4a35281706,0xab7a597989674514132301),(0x59,0,0xab7a597989674514132301),(0x5b,0,0x5bab7a7989674514132301)] [] []
    (by decide +kernel) ⟨d230 lb,d236 lb,d236 lb,d240 lb,trivial⟩

private theorem d147 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab597989674514132301 :=
  node lb full 0xab597989674514132301 0 [(0x5b,0,0x5bab597989674514132301),(0x5c,0xbcab,0xbc5a597989674514132301),(0x7b,0,0x7bab597989674514132301),(0x7c,0xbcab,0xbc7a597989674514132301),(0xbc,0xbcac9c8b7a69584736251403,0x8cacbc9a78474656341201)] [] [(0x57,20,20,false,[])]
    (by decide +kernel) ⟨d238 lb,d235 lb,d239 lb,d237 lb,d204 lb,trivial⟩

private theorem d146 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7a597989674514132301 :=
  node lb full 0x7a597989674514132301 0 [(0x5b,0xab,0x7b5a597989674514132301),(0x5c,0xbcab,0x7b5a597989674514132301),(0xab,0,0xab7a597989674514132301),(0xac,0xbc,0xab7a597989674514132301),(0xbc,0,0xbc7a597989674514132301)] [] [(0x5a,20,10,false,[7])]
    (by decide +kernel) ⟨d234 lb,d234 lb,d236 lb,d236 lb,d237 lb,trivial⟩

private theorem d145 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5a597989674514132301 :=
  node lb full 0x5a597989674514132301 0 [(0x7b,0,0x7b5a597989674514132301),(0x7c,0xbc,0x7b5a597989674514132301),(0xbc,0,0xbc5a597989674514132301)] [] [(0x7a,20,20,false,[]),(0xab,20,22,true,[11]),(0xac,20,22,true,[12])]
    (by decide +kernel) ⟨d234 lb,d234 lb,d235 lb,trivial⟩

private theorem d144 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab397989674514132301 :=
  node lb full 0xab397989674514132301 0 [(0x3b,0,0x3bab397989674514132301),(0x3c,0xbcab,0xbc3a397989674514132301),(0x7b,0,0x7bab397989674514132301),(0x7c,0xbcab,0xbc7a397989674514132301),(0xbc,0xbcac9c8b7a69584736251403,0x6cacbc9a78474656341201)] [] [(0x37,16,16,false,[])]
    (by decide +kernel) ⟨d232 lb,d229 lb,d233 lb,d231 lb,d203 lb,trivial⟩

private theorem d143 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7a397989674514132301 :=
  node lb full 0x7a397989674514132301 0 [(0x3b,0xab,0x7b3a397989674514132301),(0x3c,0xbcab,0x7b3a397989674514132301),(0xab,0,0xab7a397989674514132301),(0xac,0xbc,0xab7a397989674514132301),(0xbc,0,0xbc7a397989674514132301)] [] [(0x3a,16,10,false,[7])]
    (by decide +kernel) ⟨d228 lb,d228 lb,d230 lb,d230 lb,d231 lb,trivial⟩

private theorem d142 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3a397989674514132301 :=
  node lb full 0x3a397989674514132301 0 [(0x7b,0,0x7b3a397989674514132301),(0x7c,0xbc,0x7b3a397989674514132301),(0xbc,0,0xbc3a397989674514132301)] [] [(0x7a,16,16,false,[]),(0xab,16,22,true,[11]),(0xac,16,22,true,[12])]
    (by decide +kernel) ⟨d228 lb,d228 lb,d229 lb,trivial⟩

private theorem d141 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc6a8a9a784656341201 :=
  node lb full 0xbc6a8a9a784656341201 0 [(0x48,0,0xbc6a488a9a784656341201),(0x4c,0xac9b8a79,0x6cacbc9a48784656341201),(0x6c,0,0x6cbc6a8a9a784656341201),(0x8c,0xac9b8a795b4a39,0x6cacbc9a48784656341201)] [] [(0x46,23,23,false,[]),(0x68,19,19,false,[])]
    (by decide +kernel) ⟨d223 lb,d218 lb,d227 lb,d218 lb,trivial⟩

private theorem d140 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b6a8a9a784656341201 :=
  node lb full 0x6b6a8a9a784656341201 0 [(0x2b,0,0x2b6b6a8a9a784656341201),(0x48,0,0x6b6a488a9a784656341201),(0x4c,0xbcab9a8978,0x6c6b9bab89474656341201),(0x8c,0xbcab9a89785a4938,0x6c6b9bab89474656341201)] [] [(0x4b,23,23,false,[]),(0x8b,19,19,false,[]),(0xbc,19,23,true,[12])]
    (by decide +kernel) ⟨d226 lb,d221 lb,d213 lb,d213 lb,trivial⟩

private theorem d139 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc488a9a784656341201 :=
  node lb full 0xbc488a9a784656341201 0 [(0x6a,0,0xbc6a488a9a784656341201),(0x8c,0,0x8cbc488a9a784656341201)] [] [(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d223 lb,d225 lb,trivial⟩

private theorem d138 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8b488a9a784656341201 :=
  node lb full 0x8b488a9a784656341201 0 [(0x2b,0,0x2b8b488a9a784656341201),(0x6a,0,0x8b6a488a9a784656341201)] [] [(0x4c,3,4,false,[3,4]),(0xbc,19,21,true,[6,12])]
    (by decide +kernel) ⟨d224 lb,d222 lb,trivial⟩

private theorem d137 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a488a9a784656341201 :=
  node lb full 0x6a488a9a784656341201 0 [(0x68,0,0x686a488a9a784656341201),(0x6b,0,0x6b6a488a9a784656341201),(0x6c,0xbc,0x6b6a488a9a784656341201),(0x8b,0,0x8b6a488a9a784656341201),(0x8c,0xbc,0x8b6a488a9a784656341201),(0xbc,0,0xbc6a488a9a784656341201)] [] [(0x4b,3,4,false,[3,4]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d220 lb,d221 lb,d221 lb,d222 lb,d222 lb,d223 lb,trivial⟩

private theorem d136 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a48784656341201 :=
  node lb full 0xacbc9a48784656341201 0 [(0x6c,0,0x6cacbc9a48784656341201),(0x8c,0,0x8cacbc9a48784656341201)] [] [(0x4a,3,4,false,[3,4])]
    (by decide +kernel) ⟨d218 lb,d219 lb,trivial⟩

private theorem d135 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9c9bab89474656341201 :=
  node lb full 0x9c9bab89474656341201 0 [(0x6b,0,0x9c6b9bab89474656341201),(0x7c,0,0x7c9c9bab89474656341201)] [] []
    (by decide +kernel) ⟨d215 lb,d217 lb,trivial⟩

private theorem d134 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x799bab89474656341201 :=
  node lb full 0x799bab89474656341201 0 [(0x29,0,0x29799bab89474656341201),(0x6b,0,0x796b9bab89474656341201)] [] [(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d216 lb,d214 lb,trivial⟩

private theorem d133 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6b9bab89474656341201 :=
  node lb full 0x6b9bab89474656341201 0 [(0x6c,0,0x6c6b9bab89474656341201),(0x79,0,0x796b9bab89474656341201),(0x7c,0xbcab9a89,0x6cacbc9a78474656341201),(0x9c,0,0x9c6b9bab89474656341201)] [] [(0x67,7,24,false,[4]),(0x69,19,19,false,[])]
    (by decide +kernel) ⟨d213 lb,d214 lb,d203 lb,d215 lb,trivial⟩

private theorem d132 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab7989474656341201 :=
  node lb full 0x7bab7989474656341201 0 [(0x29,0,0x7bab297989474656341201)] [] [(0x7c,8,9,false,[7,8])]
    (by decide +kernel) ⟨d211 lb,trivial⟩

private theorem d131 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7a7989474656341201 :=
  node lb full 0xbc7a7989474656341201 0 [(0x29,0,0xbc7a297989474656341201),(0xac,0,0xacbc7a7989474656341201)] [] []
    (by decide +kernel) ⟨d209 lb,d212 lb,trivial⟩

private theorem d130 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7a7989474656341201 :=
  node lb full 0xab7a7989474656341201 0 [(0x29,0,0xab7a297989474656341201)] [] []
    (by decide +kernel) ⟨d208 lb,trivial⟩

private theorem d129 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab297989474656341201 :=
  node lb full 0xab297989474656341201 0 [(0x2b,0,0x2bab297989474656341201),(0x2c,0xbcab,0xbc2a297989474656341201),(0x7b,0,0x7bab297989474656341201),(0x7c,0xbcab,0xbc7a297989474656341201),(0xbc,0xbcac9c8b7a69584736,0x2cacbc7a79896745341201)] [] [(0x27,16,16,false,[])]
    (by decide +kernel) ⟨d210 lb,d207 lb,d211 lb,d209 lb,d202 lb,trivial⟩

private theorem d128 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7a297989474656341201 :=
  node lb full 0x7a297989474656341201 0 [(0x2b,0xab,0x7b2a297989474656341201),(0x2c,0xbcab,0x7b2a297989474656341201),(0xab,0,0xab7a297989474656341201),(0xac,0xbc,0xab7a297989474656341201),(0xbc,0,0xbc7a297989474656341201)] [] [(0x2a,16,10,false,[7])]
    (by decide +kernel) ⟨d206 lb,d206 lb,d208 lb,d208 lb,d209 lb,trivial⟩

private theorem d127 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2a297989474656341201 :=
  node lb full 0x2a297989474656341201 0 [(0x6a,0,0x6a2a297989474656341201),(0x7b,0,0x7b2a297989474656341201),(0x7c,0xbc,0x7b2a297989474656341201),(0xbc,0,0xbc2a297989474656341201)] [] [(0x7a,16,16,false,[]),(0xab,16,23,true,[11]),(0xac,16,23,true,[12])]
    (by decide +kernel) ⟨d205 lb,d206 lb,d206 lb,d207 lb,trivial⟩

private theorem d126 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a78474656341201 :=
  node lb full 0xacbc9a78474656341201 0 [(0x6c,0,0x6cacbc9a78474656341201),(0x8c,0,0x8cacbc9a78474656341201)] [] []
    (by decide +kernel) ⟨d203 lb,d204 lb,trivial⟩

private theorem d125 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc7a79896745341201 :=
  node lb full 0xacbc7a79896745341201 0 [(0x2c,0,0x2cacbc7a79896745341201),(0x5c,0x251403,0x2cacbc7a79896745341201)] [] []
    (by decide +kernel) ⟨d202 lb,d202 lb,trivial⟩

private theorem d124 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab89576745132301 :=
  node lb full 0x9bab89576745132301 0 [(0x15,0,0x9bab8915576745132301),(0x19,0x7b6a5948,0x9bab8915576745132301),(0x1c,0xbcab9a8978675645,0xacbc9a68785614132301),(0x37,0,0x9bab8937576745132301),(0x3b,0x7b6a5948,0x9bab8937576745132301),(0x59,0x7b6a59483b2a1908,0x9bab8915576745132301),(0x5c,0xbcab9a897867564538271605,0xacbc9a68785614132301),(0x7b,0x7b6a59483b2a1908,0x9bab8937576745132301),(0x9c,0xbcac9b8a7c6b5a4938271605,0xacbc9a68785614132301)] [] []
    (by decide +kernel) ⟨d196 lb,d196 lb,d178 lb,d201 lb,d201 lb,d196 lb,d178 lb,d201 lb,d178 lb,trivial⟩

private theorem d123 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab8937576745132301 :=
  node lb full 0xab8937576745132301 0 [(0x15,0,0xab893715576745132301),(0x19,0x79685746,0xab397989671545132301),(0x1b,0x9b8a79685746,0xab397989671545132301),(0x1c,0xbcab9a8978675645,0xbc9a3868785614132301),(0x39,0,0xab398937576745132301),(0x3b,0x9b8a,0xab398937576745132301),(0x3c,0xbcab9a89,0xbc9a3837576745132301),(0x59,0x79685746281706,0xab397989671545132301),(0x5b,0x9b8a79685746281706,0xab397989671545132301),(0x5c,0xbcab9a8978675645271605,0xbc9a3868785614132301),(0x9b,0,0x9bab8937576745132301),(0x9c,0xbcab9a897a69584736251403,0xbc6a8a9a784656341201),(0xbc,0xbcac9c8b7a69584736251403,0xbc6a8a9a784656341201)] [] [(0x13,20,20,false,[]),(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d191 lb,d180 lb,d180 lb,d171 lb,d200 lb,d200 lb,d197 lb,d180 lb,d180 lb,d171 lb,d201 lb,d141 lb,d141 lb,trivial⟩

private theorem d122 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x398937576745132301 :=
  node lb full 0x398937576745132301 0 [(0x13,0,0x13398937576745132301),(0x15,0,0x39893715576745132301),(0x1a,0x9a8978675645,0x3a9a3868785614132301),(0x1b,0xab9a8978675645,0x3a9a3868785614132301),(0x1c,0xbcab9a8978675645,0x3a9a3868785614132301),(0x35,0x35261504,0x13398937576745132301),(0x3a,0,0x3a398937576745132301),(0x3b,0xab,0x3a398937576745132301),(0x3c,0xbcab,0x3a398937576745132301),(0x5a,0x9a8978675645271605,0x3a9a3868785614132301),(0x5b,0xab9a8978675645271605,0x3a9a3868785614132301),(0x5c,0xbcab9a8978675645271605,0x3a9a3868785614132301),(0xab,0,0xab398937576745132301),(0xac,0xbc,0xab398937576745132301),(0xbc,0xbcac,0xab398937576745132301)] [] []
    (by decide +kernel) ⟨d198 lb,d189 lb,d169 lb,d169 lb,d169 lb,d198 lb,d199 lb,d199 lb,d199 lb,d169 lb,d169 lb,d169 lb,d200 lb,d200 lb,d200 lb,trivial⟩

private theorem d121 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a3837576745132301 :=
  node lb full 0x9a3837576745132301 0 [(0x15,0,0x9a383715576745132301),(0x1a,0x9a8a79685746,0x3a397989671545132301),(0x1b,0xab9a8978675645,0xab393868785614132301),(0x1c,0xbcab9a8978675645,0xab393868785614132301),(0x5a,0x9a8a79685746281706,0x3a397989671545132301),(0x5b,0xab9a8978675645271605,0xab393868785614132301),(0x5c,0xbcab9a8978675645271605,0xab393868785614132301),(0xab,0x8b7a69584736251403,0x6b6a8a9a784656341201),(0xac,0xbc8b7a69584736251403,0x6b6a8a9a784656341201),(0xbc,0,0xbc9a3837576745132301)] [] [(0x18,20,20,false,[]),(0x58,16,16,false,[]),(0x8a,16,20,true,[10]),(0x8b,16,20,true,[11]),(0x8c,16,20,true,[12])]
    (by decide +kernel) ⟨d187 lb,d179 lb,d165 lb,d165 lb,d179 lb,d165 lb,d165 lb,d140 lb,d140 lb,d197 lb,trivial⟩

private theorem d120 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab8915576745132301 :=
  node lb full 0xab8915576745132301 0 [(0x37,0,0xab893715576745132301),(0x59,0,0xab598915576745132301),(0x5b,0x9b8a,0xab598915576745132301),(0x5c,0xbcab9a89,0xbc9a5815576745132301),(0x9b,0,0x9bab8915576745132301),(0x9c,0xbcab9a897a69584736251403,0xbc488a9a784656341201),(0xbc,0xbcac9c8b7a69584736251403,0xbc488a9a784656341201)] [] [(0x19,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d191 lb,d195 lb,d195 lb,d192 lb,d196 lb,d139 lb,d139 lb,trivial⟩

private theorem d119 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x598915576745132301 :=
  node lb full 0x598915576745132301 0 [(0x37,0,0x59893715576745132301),(0x39,0,0x39598915576745132301),(0x5a,0,0x5a598915576745132301),(0x5b,0xab,0x5a598915576745132301),(0x5c,0xbcab,0x5a598915576745132301),(0x79,0x372604,0x39598915576745132301),(0xab,0,0xab598915576745132301),(0xac,0xbc,0xab598915576745132301),(0xbc,0xbcac,0xab598915576745132301)] [] [(0x15,24,24,true,[9]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d190 lb,d193 lb,d194 lb,d194 lb,d194 lb,d193 lb,d195 lb,d195 lb,d195 lb,trivial⟩

private theorem d118 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a5815576745132301 :=
  node lb full 0x9a5815576745132301 0 [(0x37,0,0x9a583715576745132301),(0xab,0x8b7a69584736251403,0x8b488a9a784656341201),(0xac,0xbc8b7a69584736251403,0x8b488a9a784656341201),(0xbc,0,0xbc9a5815576745132301)] [] [(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x8a,16,18,true,[3,10]),(0x8b,16,18,true,[3,11]),(0x8c,16,18,true,[3,12])]
    (by decide +kernel) ⟨d188 lb,d138 lb,d138 lb,d192 lb,trivial⟩

private theorem d117 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x893715576745132301 :=
  node lb full 0x893715576745132301 0 [(0x35,0,0x89353715576745132301),(0x39,0,0x39893715576745132301),(0x3a,0x9a89,0x9a383715576745132301),(0x3b,0xab9a89,0x9a383715576745132301),(0x3c,0xbcab9a89,0x9a383715576745132301),(0x59,0,0x59893715576745132301),(0x5a,0x9a89,0x9a583715576745132301),(0x5b,0xab9a89,0x9a583715576745132301),(0x5c,0xbcab9a89,0x9a583715576745132301),(0x9a,0x9a897a69584736251403,0x6a488a9a784656341201),(0x9b,0xab9a897a69584736251403,0x6a488a9a784656341201),(0x9c,0xbcab9a897a69584736251403,0x6a488a9a784656341201),(0xab,0,0xab893715576745132301),(0xac,0xbc,0xab893715576745132301),(0xbc,0xbcac,0xab893715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d185 lb,d189 lb,d187 lb,d187 lb,d187 lb,d190 lb,d188 lb,d188 lb,d188 lb,d137 lb,d137 lb,d137 lb,d191 lb,d191 lb,d191 lb,trivial⟩

private theorem d116 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x583715576745132301 :=
  node lb full 0x583715576745132301 0 [(0x39,0x89,0x59383715576745132301),(0x3a,0x9a89,0x59383715576745132301),(0x3b,0xab9a89,0x59383715576745132301),(0x3c,0xbcab9a89,0x59383715576745132301),(0x9a,0,0x9a583715576745132301),(0x9b,0xab,0x9a583715576745132301),(0x9c,0xbcab,0x9a583715576745132301),(0xab,0xab9b,0x9a583715576745132301),(0xac,0xbcab9b,0x9a583715576745132301),(0xbc,0xac9b,0x9a583715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x38,16,18,true,[8]),(0x89,16,18,true,[9]),(0x8a,16,18,true,[10]),(0x8b,16,18,true,[11]),(0x8c,16,18,true,[12])]
    (by decide +kernel) ⟨d186 lb,d186 lb,d186 lb,d186 lb,d188 lb,d188 lb,d188 lb,d188 lb,d188 lb,d188 lb,trivial⟩

private theorem d115 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x383715576745132301 :=
  node lb full 0x383715576745132301 0 [(0x59,0,0x59383715576745132301),(0x5a,0x9a,0x59383715576745132301),(0x5b,0xab9a,0x59383715576745132301),(0x5c,0xbcab9a,0x59383715576745132301),(0x9a,0,0x9a383715576745132301),(0x9b,0xab,0x9a383715576745132301),(0x9c,0xbcab,0x9a383715576745132301),(0xab,0xab9b,0x9a383715576745132301),(0xac,0xbcab9b,0x9a383715576745132301),(0xbc,0xac9b,0x9a383715576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x58,16,20,true,[8]),(0x89,16,20,true,[9]),(0x8a,16,20,true,[10]),(0x8b,16,20,true,[11]),(0x8c,16,20,true,[12])]
    (by decide +kernel) ⟨d186 lb,d186 lb,d186 lb,d186 lb,d187 lb,d187 lb,d187 lb,d187 lb,d187 lb,d187 lb,trivial⟩

private theorem d114 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x353715576745132301 :=
  node lb full 0x353715576745132301 0 [(0x38,0,0x38353715576745132301),(0x39,0x89,0x38353715576745132301),(0x3a,0x9a89,0x38353715576745132301),(0x3b,0xab9a89,0x38353715576745132301),(0x3c,0xbcab9a89,0x38353715576745132301),(0x89,0,0x89353715576745132301),(0x8a,0x9a,0x89353715576745132301),(0x8b,0xab9a,0x89353715576745132301),(0x8c,0xbcab9a,0x89353715576745132301),(0x9a,0x9a8a,0x89353715576745132301),(0x9b,0xab9a8a,0x89353715576745132301),(0x9c,0xbcab9a8a,0x89353715576745132301),(0xab,0x9b8a,0x89353715576745132301),(0xac,0xbc9b8a,0x89353715576745132301),(0xbc,0xbcac9b8a,0x89353715576745132301)] [] [(0x18,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x58,16,18,true,[8]),(0x59,16,18,true,[9]),(0x5a,16,18,true,[10]),(0x5b,16,18,true,[11]),(0x5c,16,18,true,[12])]
    (by decide +kernel) ⟨d184 lb,d184 lb,d184 lb,d184 lb,d184 lb,d185 lb,d185 lb,d185 lb,d185 lb,d185 lb,d185 lb,d185 lb,d185 lb,d185 lb,d185 lb,trivial⟩

private theorem d113 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7989671545132301 :=
  node lb full 0xab7989671545132301 0 [(0x39,0,0xab397989671545132301),(0x59,0,0xab597989671545132301),(0x7b,0,0x7bab7989671545132301),(0x7c,0xbcab9a8a7a6a5a4938271605,0xbc6a9a68785614132301),(0xbc,0xbcac9c8b7a69584736251403,0xacbc9a48784656341201)] [] [(0x17,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d180 lb,d182 lb,d183 lb,d177 lb,d136 lb,trivial⟩

private theorem d112 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x597989671545132301 :=
  node lb full 0x597989671545132301 0 [(0x5a,0,0x5a597989671545132301),(0x5b,0xab,0x5a597989671545132301),(0x5c,0xbcab,0x5a597989671545132301),(0x7a,0x9a7868584938271605,0x3a6a9a68785614132301),(0x7b,0xab9a7868584938271605,0x3a6a9a68785614132301),(0x7c,0xbcab9a7868584938271605,0x3a6a9a68785614132301),(0xab,0,0xab597989671545132301),(0xac,0xbc,0xab597989671545132301),(0xbc,0xbcac,0xab597989671545132301)] [] [(0x15,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x57,20,20,false,[])]
    (by decide +kernel) ⟨d181 lb,d181 lb,d181 lb,d176 lb,d176 lb,d176 lb,d182 lb,d182 lb,d182 lb,trivial⟩

private theorem d111 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x397989671545132301 :=
  node lb full 0x397989671545132301 0 [(0x3a,0,0x3a397989671545132301),(0x3b,0xab,0x3a397989671545132301),(0x3c,0xbcab,0x3a397989671545132301),(0x7a,0x9a8a7a6a5a49271605,0x6a9a3868785614132301),(0x7b,0xab9a8a7a6a5a49271605,0x6a9a3868785614132301),(0x7c,0xbcab9a8a7a6a5a49271605,0x6a9a3868785614132301),(0xab,0,0xab397989671545132301),(0xac,0xbc,0xab397989671545132301),(0xbc,0xbcac,0xab397989671545132301)] [] [(0x13,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x37,16,16,false,[])]
    (by decide +kernel) ⟨d179 lb,d179 lb,d179 lb,d170 lb,d170 lb,d170 lb,d180 lb,d180 lb,d180 lb,trivial⟩

private theorem d110 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a68785614132301 :=
  node lb full 0xbc9a68785614132301 0 [(0x38,0,0xbc9a3868785614132301),(0x46,0,0xbc9a4668785614132301),(0x4a,0x8a796857,0xbc8a9a78465614132301),(0x4c,0xac9b8a796857,0xbc8a9a78465614132301),(0x6a,0,0xbc6a9a68785614132301),(0x6c,0xac9b,0xbc6a9a68785614132301),(0xac,0,0xacbc9a68785614132301)] [] []
    (by decide +kernel) ⟨d171 lb,d172 lb,d162 lb,d162 lb,d177 lb,d177 lb,d178 lb,trivial⟩

private theorem d109 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a9a68785614132301 :=
  node lb full 0x6a9a68785614132301 0 [(0x38,0,0x6a9a3868785614132301),(0x3a,0,0x3a6a9a68785614132301),(0x4b,0xab9a89786756,0x7bab7989674514132301),(0x4c,0xbcab9a89786756,0x7bab7989674514132301),(0xbc,0,0xbc6a9a68785614132301)] [] [(0x46,5,6,false,[4,5]),(0x6b,5,6,false,[5,6]),(0x6c,5,6,false,[5,6])]
    (by decide +kernel) ⟨d170 lb,d176 lb,d150 lb,d150 lb,d177 lb,trivial⟩

private theorem d108 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab6968785614132301 :=
  node lb full 0xab6968785614132301 0 [(0x38,0,0xab693868785614132301),(0x49,0,0xab496968785614132301),(0x4b,0xab9b8a796857,0x8b8a9a78465614132301),(0x4c,0xbcab9a89786756,0xbc7a7989674514132301),(0x9b,0xab9b8a7968574b3a291807,0x8b8a9a78465614132301),(0x9c,0xbcab9a897867564a39281706,0xbc7a7989674514132301),(0xbc,0xbcac9c8b7a69584736251403,0x9c9bab89474656341201)] [] []
    (by decide +kernel) ⟨d168 lb,d175 lb,d161 lb,d149 lb,d161 lb,d149 lb,d135 lb,trivial⟩

private theorem d107 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x496968785614132301 :=
  node lb full 0x496968785614132301 0 [(0x38,0,0x49693868785614132301),(0x39,0,0x39496968785614132301),(0x4a,0,0x4a496968785614132301),(0x4b,0xab,0x4a496968785614132301),(0x4c,0xbcab,0x4a496968785614132301),(0x89,0x38271605,0x39496968785614132301),(0xab,0,0xab496968785614132301),(0xac,0xbc,0xab496968785614132301),(0xbc,0xbcac,0xab496968785614132301)] [] []
    (by decide +kernel) ⟨d167 lb,d173 lb,d174 lb,d174 lb,d174 lb,d173 lb,d175 lb,d175 lb,d175 lb,trivial⟩

private theorem d106 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a4668785614132301 :=
  node lb full 0x9a4668785614132301 0 [(0x38,0,0x9a463868785614132301),(0xab,0x8b7a69584736251403,0x799bab89474656341201),(0xac,0xbc8b7a69584736251403,0x799bab89474656341201),(0xbc,0,0xbc9a4668785614132301)] [] [(0x4a,5,6,false,[4,5]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d166 lb,d134 lb,d134 lb,d172 lb,trivial⟩

private theorem d105 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a3868785614132301 :=
  node lb full 0x9a3868785614132301 0 [(0x3a,0,0x3a9a3868785614132301),(0x3b,0xab9a,0xab393868785614132301),(0x3c,0xbcab9a,0xab393868785614132301),(0x46,0,0x9a463868785614132301),(0x4a,0x8a796857,0x3a8a9a78465614132301),(0x4b,0xab9a89786756,0xab397989674514132301),(0x4c,0xbcab9a89786756,0xab397989674514132301),(0x6a,0,0x6a9a3868785614132301),(0x6b,0xab9a,0xab693868785614132301),(0x6c,0xbcab9a,0xab693868785614132301),(0xab,0x8b7a69584736251403,0x6b9bab89474656341201),(0xac,0xbc8b7a69584736251403,0x6b9bab89474656341201),(0xbc,0,0xbc9a3868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[])]
    (by decide +kernel) ⟨d169 lb,d165 lb,d165 lb,d166 lb,d158 lb,d144 lb,d144 lb,d170 lb,d168 lb,d168 lb,d133 lb,d133 lb,d171 lb,trivial⟩

private theorem d104 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x693868785614132301 :=
  node lb full 0x693868785614132301 0 [(0x3a,0x9a,0x6a393868785614132301),(0x3b,0xab9a,0x6a393868785614132301),(0x3c,0xbcab9a,0x6a393868785614132301),(0x49,0,0x49693868785614132301),(0x4a,0x9a89786756,0x7a397989674514132301),(0x4b,0xab9a89786756,0x7a397989674514132301),(0x4c,0xbcab9a89786756,0x7a397989674514132301),(0x9a,0x9a897867564a281706,0x7a397989674514132301),(0x9b,0xab9a897867564a281706,0x7a397989674514132301),(0x9c,0xbcab9a897867564a281706,0x7a397989674514132301),(0xab,0,0xab693868785614132301),(0xac,0xbc,0xab693868785614132301),(0xbc,0xbcac,0xab693868785614132301)] [] [(0x34,4,21,false,[1]),(0x39,16,9,false,[6])]
    (by decide +kernel) ⟨d164 lb,d164 lb,d164 lb,d167 lb,d143 lb,d143 lb,d143 lb,d143 lb,d143 lb,d143 lb,d168 lb,d168 lb,d168 lb,trivial⟩

private theorem d103 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x463868785614132301 :=
  node lb full 0x463868785614132301 0 [(0x39,0,0x46393868785614132301),(0x3a,0x9a,0x46393868785614132301),(0x3b,0xab9a,0x46393868785614132301),(0x3c,0xbcab9a,0x46393868785614132301),(0x9a,0,0x9a463868785614132301),(0x9b,0xab,0x9a463868785614132301),(0x9c,0xbcab,0x9a463868785614132301),(0xab,0xab9b,0x9a463868785614132301),(0xac,0xbcab9b,0x9a463868785614132301),(0xbc,0xac9b,0x9a463868785614132301)] [] [(0x34,16,16,false,[]),(0x49,5,6,false,[4,5]),(0x4a,5,6,false,[4,5]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d163 lb,d163 lb,d163 lb,d163 lb,d166 lb,d166 lb,d166 lb,d166 lb,d166 lb,d166 lb,trivial⟩

private theorem d102 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x393868785614132301 :=
  node lb full 0x393868785614132301 0 [(0x46,0,0x46393868785614132301),(0x4a,0x9a89786756,0x3a397989674514132301),(0x4b,0xab9a89786756,0x3a397989674514132301),(0x4c,0xbcab9a89786756,0x3a397989674514132301),(0x6a,0,0x6a393868785614132301),(0x6b,0xab,0x6a393868785614132301),(0x6c,0xbcab,0x6a393868785614132301),(0xab,0,0xab393868785614132301),(0xac,0xbc,0xab393868785614132301),(0xbc,0xbcac,0xab393868785614132301)] [] [(0x49,16,16,true,[9]),(0x69,16,16,false,[]),(0x9a,16,21,true,[10]),(0x9b,16,21,true,[11]),(0x9c,16,21,true,[12])]
    (by decide +kernel) ⟨d163 lb,d142 lb,d142 lb,d142 lb,d164 lb,d164 lb,d164 lb,d165 lb,d165 lb,d165 lb,trivial⟩

private theorem d101 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a78465614132301 :=
  node lb full 0xbc9a78465614132301 0 [(0x48,0,0xbc9a4878465614132301),(0x4a,0x8a79,0xbc9a4878465614132301),(0x4c,0xac9b8a79,0xbc9a4878465614132301),(0x8a,0,0xbc8a9a78465614132301),(0x8c,0xac9b,0xbc8a9a78465614132301),(0xac,0xac9b8c7b,0xbc8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d157 lb,d157 lb,d157 lb,d162 lb,d162 lb,d162 lb,trivial⟩

private theorem d100 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a9a78465614132301 :=
  node lb full 0x8a9a78465614132301 0 [(0x3a,0,0x3a8a9a78465614132301),(0x48,0,0x488a9a78465614132301),(0x4b,0xab9a8978,0x9bab8947465614132301),(0x4c,0xbcab9a8978,0x9bab8947465614132301),(0x6a,0,0x6a8a9a78465614132301),(0x8b,0,0x8b8a9a78465614132301),(0x8c,0xbc,0x8b8a9a78465614132301),(0xbc,0,0xbc8a9a78465614132301)] [] []
    (by decide +kernel) ⟨d158 lb,d159 lb,d156 lb,d156 lb,d160 lb,d161 lb,d161 lb,d162 lb,trivial⟩

private theorem d99 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a4878465614132301 :=
  node lb full 0x9a4878465614132301 0 [(0xab,0x8b7a69584736251403,0x7bab7989474656341201),(0xac,0xbc8b7a69584736251403,0x7bab7989474656341201),(0xbc,0,0xbc9a4878465614132301)] [] [(0x4a,5,6,false,[4,5]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d132 lb,d132 lb,d157 lb,trivial⟩

private theorem d98 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab8947465614132301 :=
  node lb full 0xab8947465614132301 0 [(0x79,0,0xab798947465614132301),(0x7b,0x9b8a,0xab798947465614132301),(0x7c,0xbcab9a89,0xbc9a7847465614132301),(0x9b,0,0x9bab8947465614132301),(0x9c,0xbcab9a897a69584736251403,0xbc7a7989474656341201),(0xbc,0xbcac9c8b7a69584736251403,0xbc7a7989474656341201)] [] []
    (by decide +kernel) ⟨d155 lb,d155 lb,d151 lb,d156 lb,d131 lb,d131 lb,trivial⟩

private theorem d97 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x798947465614132301 :=
  node lb full 0x798947465614132301 0 [(0x39,0,0x39798947465614132301),(0x69,0,0x69798947465614132301),(0x7a,0,0x7a798947465614132301),(0x7b,0xab,0x7a798947465614132301),(0x7c,0xbcab,0x7a798947465614132301),(0xab,0,0xab798947465614132301),(0xac,0xbc,0xab798947465614132301),(0xbc,0xbcac,0xab798947465614132301)] [] []
    (by decide +kernel) ⟨d152 lb,d153 lb,d154 lb,d154 lb,d154 lb,d155 lb,d155 lb,d155 lb,trivial⟩

private theorem d96 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a7847465614132301 :=
  node lb full 0x9a7847465614132301 0 [(0xab,0x8b7a69584736251403,0xab7a7989474656341201),(0xac,0xbc8b7a69584736251403,0xab7a7989474656341201),(0xbc,0,0xbc9a7847465614132301)] [] []
    (by decide +kernel) ⟨d130 lb,d130 lb,d151 lb,trivial⟩

private theorem d95 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7989674514132301 :=
  node lb full 0xab7989674514132301 0 [(0x39,0,0xab397989674514132301),(0x59,0,0xab597989674514132301),(0x7b,0,0x7bab7989674514132301),(0x7c,0xbcab,0xbc7a7989674514132301),(0xbc,0xbcac9c8b7a69584736251403,0xacbc9a78474656341201)] [] []
    (by decide +kernel) ⟨d144 lb,d147 lb,d150 lb,d149 lb,d126 lb,trivial⟩

private theorem d94 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7a7989674514132301 :=
  node lb full 0x7a7989674514132301 0 [(0x39,0,0x7a397989674514132301),(0x59,0,0x7a597989674514132301),(0xab,0,0xab7a7989674514132301),(0xac,0xbc,0xab7a7989674514132301),(0xbc,0,0xbc7a7989674514132301)] [] []
    (by decide +kernel) ⟨d143 lb,d146 lb,d148 lb,d148 lb,d149 lb,trivial⟩

private theorem d93 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x597989674514132301 :=
  node lb full 0x597989674514132301 0 [(0x5a,0,0x5a597989674514132301),(0x5b,0xab,0x5a597989674514132301),(0x5c,0xbcab,0x5a597989674514132301),(0x7a,0,0x7a597989674514132301),(0x7b,0xab,0x7a597989674514132301),(0x7c,0xbcab,0x7a597989674514132301),(0xab,0,0xab597989674514132301),(0xac,0xbc,0xab597989674514132301),(0xbc,0xbcac,0xab597989674514132301)] [] [(0x57,20,20,false,[])]
    (by decide +kernel) ⟨d145 lb,d145 lb,d145 lb,d146 lb,d146 lb,d146 lb,d147 lb,d147 lb,d147 lb,trivial⟩

private theorem d92 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x397989674514132301 :=
  node lb full 0x397989674514132301 0 [(0x3a,0,0x3a397989674514132301),(0x3b,0xab,0x3a397989674514132301),(0x3c,0xbcab,0x3a397989674514132301),(0x7a,0,0x7a397989674514132301),(0x7b,0xab,0x7a397989674514132301),(0x7c,0xbcab,0x7a397989674514132301),(0xab,0,0xab397989674514132301),(0xac,0xbc,0xab397989674514132301),(0xbc,0xbcac,0xab397989674514132301)] [] [(0x37,16,16,false,[])]
    (by decide +kernel) ⟨d142 lb,d142 lb,d142 lb,d143 lb,d143 lb,d143 lb,d144 lb,d144 lb,d144 lb,trivial⟩

private theorem d91 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc8a9a784656341201 :=
  node lb full 0xbc8a9a784656341201 0 [(0x48,0,0xbc488a9a784656341201),(0x4c,0xac9b8a79,0xacbc9a48784656341201),(0x6a,0,0xbc6a8a9a784656341201),(0x8c,0xac9b8a796c5b4a39,0xacbc9a48784656341201)] [] []
    (by decide +kernel) ⟨d139 lb,d136 lb,d141 lb,d136 lb,trivial⟩

private theorem d90 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6a8a9a784656341201 :=
  node lb full 0x6a8a9a784656341201 0 [(0x48,0,0x6a488a9a784656341201),(0x4b,0xab9a8978,0x6b9bab89474656341201),(0x4c,0xbcab9a8978,0x6b9bab89474656341201),(0x6b,0,0x6b6a8a9a784656341201),(0x6c,0xbc,0x6b6a8a9a784656341201),(0x8b,0xab9a89785a4938,0x6b9bab89474656341201),(0x8c,0xbcab9a89785a4938,0x6b9bab89474656341201),(0xbc,0,0xbc6a8a9a784656341201)] [] [(0x46,23,23,false,[]),(0x68,19,19,false,[])]
    (by decide +kernel) ⟨d137 lb,d133 lb,d133 lb,d140 lb,d140 lb,d133 lb,d133 lb,d141 lb,trivial⟩

private theorem d89 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x488a9a784656341201 :=
  node lb full 0x488a9a784656341201 0 [(0x6a,0,0x6a488a9a784656341201),(0x8b,0,0x8b488a9a784656341201),(0x8c,0xbc,0x8b488a9a784656341201),(0xbc,0,0xbc488a9a784656341201)] [] [(0x4b,3,4,false,[3,4]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d137 lb,d138 lb,d138 lb,d139 lb,trivial⟩

private theorem d88 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a48784656341201 :=
  node lb full 0xbc9a48784656341201 0 [(0xac,0,0xacbc9a48784656341201)] [] [(0x4a,3,4,false,[3,4]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d136 lb,trivial⟩

private theorem d87 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9bab89474656341201 :=
  node lb full 0x9bab89474656341201 0 [(0x6b,0,0x6b9bab89474656341201),(0x79,0,0x799bab89474656341201),(0x7c,0xbcab9a89,0xacbc9a78474656341201),(0x9c,0,0x9c9bab89474656341201)] [] []
    (by decide +kernel) ⟨d133 lb,d134 lb,d126 lb,d135 lb,trivial⟩

private theorem d86 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7989474656341201 :=
  node lb full 0xab7989474656341201 0 [(0x29,0,0xab297989474656341201),(0x7b,0,0x7bab7989474656341201),(0x7c,0xbcab,0xbc7a7989474656341201),(0xbc,0xbcac9c8b7a69584736,0xacbc7a79896745341201)] [] []
    (by decide +kernel) ⟨d129 lb,d132 lb,d131 lb,d125 lb,trivial⟩

private theorem d85 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7a7989474656341201 :=
  node lb full 0x7a7989474656341201 0 [(0x29,0,0x7a297989474656341201),(0xab,0,0xab7a7989474656341201),(0xac,0xbc,0xab7a7989474656341201),(0xbc,0,0xbc7a7989474656341201)] [] []
    (by decide +kernel) ⟨d128 lb,d130 lb,d130 lb,d131 lb,trivial⟩

private theorem d84 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x297989474656341201 :=
  node lb full 0x297989474656341201 0 [(0x2a,0,0x2a297989474656341201),(0x2b,0xab,0x2a297989474656341201),(0x2c,0xbcab,0x2a297989474656341201),(0x7a,0,0x7a297989474656341201),(0x7b,0xab,0x7a297989474656341201),(0x7c,0xbcab,0x7a297989474656341201),(0xab,0,0xab297989474656341201),(0xac,0xbc,0xab297989474656341201),(0xbc,0xbcac,0xab297989474656341201)] [] [(0x27,16,16,false,[])]
    (by decide +kernel) ⟨d127 lb,d127 lb,d127 lb,d128 lb,d128 lb,d128 lb,d129 lb,d129 lb,d129 lb,trivial⟩

private theorem d83 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a78474656341201 :=
  node lb full 0xbc9a78474656341201 0 [(0xac,0,0xacbc9a78474656341201)] [] []
    (by decide +kernel) ⟨d126 lb,trivial⟩

private theorem d82 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7bab79896745341201 :=
  node lb full 0x7bab79896745341201 0 [] [] [(0x7c,6,7,false,[6,7])]
    (by decide +kernel) trivial

private theorem d81 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc7a79896745341201 :=
  node lb full 0xbc7a79896745341201 0 [(0xac,0,0xacbc7a79896745341201)] [] []
    (by decide +kernel) ⟨d125 lb,trivial⟩

private theorem d80 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab7a79896745341201 :=
  node lb full 0xab7a79896745341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d79 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xacbc9a786745341201 :=
  node lb full 0xacbc9a786745341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d78 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab89576745132301 :=
  node lb full 0xab89576745132301 0 [(0x15,0,0xab8915576745132301),(0x19,0x79685746,0xab7989671545132301),(0x1b,0x9b8a79685746,0xab7989671545132301),(0x1c,0xbcab9a8978675645,0xbc9a68785614132301),(0x37,0,0xab8937576745132301),(0x59,0x7968574639281706,0xab7989671545132301),(0x5b,0x9b8a7968574639281706,0xab7989671545132301),(0x5c,0xbcab9a897867564538271605,0xbc9a68785614132301),(0x9b,0,0x9bab89576745132301),(0x9c,0xbcab9a897a69584736251403,0xbc8a9a784656341201),(0xbc,0xbcac9c8b7a69584736251403,0xbc8a9a784656341201)] [] []
    (by decide +kernel) ⟨d120 lb,d113 lb,d113 lb,d110 lb,d123 lb,d113 lb,d113 lb,d110 lb,d124 lb,d91 lb,d91 lb,trivial⟩

private theorem d77 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8937576745132301 :=
  node lb full 0x8937576745132301 0 [(0x15,0,0x893715576745132301),(0x19,0x79685746,0x397989671545132301),(0x1a,0x9a8978675645,0x9a3868785614132301),(0x1b,0xab9a8978675645,0x9a3868785614132301),(0x1c,0xbcab9a8978675645,0x9a3868785614132301),(0x39,0,0x398937576745132301),(0x3a,0x9a89,0x9a3837576745132301),(0x3b,0xab9a89,0x9a3837576745132301),(0x3c,0xbcab9a89,0x9a3837576745132301),(0x59,0x79685746281706,0x397989671545132301),(0x5a,0x9a8978675645271605,0x9a3868785614132301),(0x5b,0xab9a8978675645271605,0x9a3868785614132301),(0x5c,0xbcab9a8978675645271605,0x9a3868785614132301),(0x9a,0x9a897a69584736251403,0x6a8a9a784656341201),(0x9b,0xab9a897a69584736251403,0x6a8a9a784656341201),(0x9c,0xbcab9a897a69584736251403,0x6a8a9a784656341201),(0xab,0,0xab8937576745132301),(0xac,0xbc,0xab8937576745132301),(0xbc,0xbcac,0xab8937576745132301)] [] [(0x13,20,20,false,[]),(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d117 lb,d111 lb,d105 lb,d105 lb,d105 lb,d122 lb,d121 lb,d121 lb,d121 lb,d111 lb,d105 lb,d105 lb,d105 lb,d90 lb,d90 lb,d90 lb,d123 lb,d123 lb,d123 lb,trivial⟩

private theorem d76 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3837576745132301 :=
  node lb full 0x3837576745132301 0 [(0x15,0,0x383715576745132301),(0x19,0x8978675645,0x393868785614132301),(0x1a,0x9a8978675645,0x393868785614132301),(0x1b,0xab9a8978675645,0x393868785614132301),(0x1c,0xbcab9a8978675645,0x393868785614132301),(0x59,0x8978675645271605,0x393868785614132301),(0x5a,0x9a8978675645271605,0x393868785614132301),(0x5b,0xab9a8978675645271605,0x393868785614132301),(0x5c,0xbcab9a8978675645271605,0x393868785614132301),(0x9a,0,0x9a3837576745132301),(0x9b,0xab,0x9a3837576745132301),(0x9c,0xbcab,0x9a3837576745132301),(0xab,0xab9b,0x9a3837576745132301),(0xac,0xbcab9b,0x9a3837576745132301),(0xbc,0xac9b,0x9a3837576745132301)] [] [(0x18,20,20,false,[]),(0x58,16,16,false,[]),(0x89,16,20,true,[9]),(0x8a,16,20,true,[10]),(0x8b,16,20,true,[11]),(0x8c,16,20,true,[12])]
    (by decide +kernel) ⟨d115 lb,d102 lb,d102 lb,d102 lb,d102 lb,d102 lb,d102 lb,d102 lb,d102 lb,d121 lb,d121 lb,d121 lb,d121 lb,d121 lb,d121 lb,trivial⟩

private theorem d75 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8915576745132301 :=
  node lb full 0x8915576745132301 0 [(0x37,0,0x893715576745132301),(0x59,0,0x598915576745132301),(0x5a,0x9a89,0x9a5815576745132301),(0x5b,0xab9a89,0x9a5815576745132301),(0x5c,0xbcab9a89,0x9a5815576745132301),(0x9a,0x9a897a69584736251403,0x488a9a784656341201),(0x9b,0xab9a897a69584736251403,0x488a9a784656341201),(0x9c,0xbcab9a897a69584736251403,0x488a9a784656341201),(0xab,0,0xab8915576745132301),(0xac,0xbc,0xab8915576745132301),(0xbc,0xbcac,0xab8915576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d117 lb,d119 lb,d118 lb,d118 lb,d118 lb,d89 lb,d89 lb,d89 lb,d120 lb,d120 lb,d120 lb,trivial⟩

private theorem d74 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5815576745132301 :=
  node lb full 0x5815576745132301 0 [(0x37,0,0x583715576745132301),(0x9a,0,0x9a5815576745132301),(0x9b,0xab,0x9a5815576745132301),(0x9c,0xbcab,0x9a5815576745132301),(0xab,0xab9b,0x9a5815576745132301),(0xac,0xbcab9b,0x9a5815576745132301),(0xbc,0xac9b,0x9a5815576745132301)] [] [(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1]),(0x89,16,18,true,[3,9]),(0x8a,16,18,true,[3,10]),(0x8b,16,18,true,[3,11]),(0x8c,16,18,true,[3,12])]
    (by decide +kernel) ⟨d116 lb,d118 lb,d118 lb,d118 lb,d118 lb,d118 lb,d118 lb,trivial⟩

private theorem d73 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3715576745132301 :=
  node lb full 0x3715576745132301 0 [(0x35,0,0x353715576745132301),(0x38,0,0x383715576745132301),(0x39,0x89,0x383715576745132301),(0x3a,0x9a89,0x383715576745132301),(0x3b,0xab9a89,0x383715576745132301),(0x3c,0xbcab9a89,0x383715576745132301),(0x58,0,0x583715576745132301),(0x59,0x89,0x583715576745132301),(0x5a,0x9a89,0x583715576745132301),(0x5b,0xab9a89,0x583715576745132301),(0x5c,0xbcab9a89,0x583715576745132301),(0x89,0,0x893715576745132301),(0x8a,0x9a,0x893715576745132301),(0x8b,0xab9a,0x893715576745132301),(0x8c,0xbcab9a,0x893715576745132301),(0x9a,0x9a8a,0x893715576745132301),(0x9b,0xab9a8a,0x893715576745132301),(0x9c,0xbcab9a8a,0x893715576745132301),(0xab,0x9b8a,0x893715576745132301),(0xac,0xbc9b8a,0x893715576745132301),(0xbc,0xbcac9b8a,0x893715576745132301)] [] [(0x18,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d114 lb,d115 lb,d115 lb,d115 lb,d115 lb,d115 lb,d116 lb,d116 lb,d116 lb,d116 lb,d116 lb,d117 lb,d117 lb,d117 lb,d117 lb,d117 lb,d117 lb,d117 lb,d117 lb,d117 lb,d117 lb,trivial⟩

private theorem d72 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab89671545132301 :=
  node lb full 0xab89671545132301 0 [(0x79,0,0xab7989671545132301),(0x7b,0x9b8a,0xab7989671545132301),(0x7c,0xbcab9a89584736251403,0xbc9a48784656341201),(0x9b,0x9b8a7b6a,0xab7989671545132301),(0x9c,0xbcab9a897a69584736251403,0xbc9a48784656341201),(0xbc,0xbcac9c8b7a69584736251403,0xbc9a48784656341201)] [] [(0x17,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d113 lb,d113 lb,d88 lb,d113 lb,d88 lb,d88 lb,trivial⟩

private theorem d71 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7989671545132301 :=
  node lb full 0x7989671545132301 0 [(0x39,0,0x397989671545132301),(0x59,0,0x597989671545132301),(0x7a,0x9a8a7a6a5a4938271605,0x6a9a68785614132301),(0x7b,0xab9a8a7a6a5a4938271605,0x6a9a68785614132301),(0x7c,0xbcab9a8a7a6a5a4938271605,0x6a9a68785614132301),(0xab,0,0xab7989671545132301),(0xac,0xbc,0xab7989671545132301),(0xbc,0xbcac,0xab7989671545132301)] [] [(0x17,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d111 lb,d112 lb,d109 lb,d109 lb,d109 lb,d113 lb,d113 lb,d113 lb,trivial⟩

private theorem d70 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a785614132301 :=
  node lb full 0xbc9a785614132301 0 [(0x46,0,0xbc9a78465614132301),(0x48,0x6857,0xbc9a78465614132301),(0x4a,0x8a796857,0xbc9a78465614132301),(0x4c,0xac9b8a796857,0xbc9a78465614132301),(0x68,0,0xbc9a68785614132301),(0x6a,0x8a79,0xbc9a68785614132301),(0x6c,0xac9b8a79,0xbc9a68785614132301),(0x8a,0x8a796a59,0xbc9a68785614132301),(0x8c,0xac9b8a796a59,0xbc9a68785614132301),(0xac,0x8c7b6a59,0xbc9a68785614132301)] [] []
    (by decide +kernel) ⟨d101 lb,d101 lb,d101 lb,d101 lb,d110 lb,d110 lb,d110 lb,d110 lb,d110 lb,d110 lb,trivial⟩

private theorem d69 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a68785614132301 :=
  node lb full 0x9a68785614132301 0 [(0x38,0,0x9a3868785614132301),(0x46,0,0x9a4668785614132301),(0x4a,0x8a796857,0x8a9a78465614132301),(0x4b,0xab9a89786756,0xab7989674514132301),(0x4c,0xbcab9a89786756,0xab7989674514132301),(0x6a,0,0x6a9a68785614132301),(0x6b,0xab9a,0xab6968785614132301),(0x6c,0xbcab9a,0xab6968785614132301),(0xab,0x8b7a69584736251403,0x9bab89474656341201),(0xac,0xbc8b7a69584736251403,0x9bab89474656341201),(0xbc,0,0xbc9a68785614132301)] [] []
    (by decide +kernel) ⟨d105 lb,d106 lb,d100 lb,d95 lb,d95 lb,d109 lb,d108 lb,d108 lb,d87 lb,d87 lb,d110 lb,trivial⟩

private theorem d68 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6968785614132301 :=
  node lb full 0x6968785614132301 0 [(0x38,0,0x693868785614132301),(0x49,0,0x496968785614132301),(0x4a,0x9a89786756,0x7a7989674514132301),(0x4b,0xab9a89786756,0x7a7989674514132301),(0x4c,0xbcab9a89786756,0x7a7989674514132301),(0x9a,0x9a897867564a39281706,0x7a7989674514132301),(0x9b,0xab9a897867564a39281706,0x7a7989674514132301),(0x9c,0xbcab9a897867564a39281706,0x7a7989674514132301),(0xab,0,0xab6968785614132301),(0xac,0xbc,0xab6968785614132301),(0xbc,0xbcac,0xab6968785614132301)] [] []
    (by decide +kernel) ⟨d104 lb,d107 lb,d94 lb,d94 lb,d94 lb,d94 lb,d94 lb,d94 lb,d108 lb,d108 lb,d108 lb,trivial⟩

private theorem d67 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4668785614132301 :=
  node lb full 0x4668785614132301 0 [(0x38,0,0x463868785614132301),(0x9a,0,0x9a4668785614132301),(0x9b,0xab,0x9a4668785614132301),(0x9c,0xbcab,0x9a4668785614132301),(0xab,0xab9b,0x9a4668785614132301),(0xac,0xbcab9b,0x9a4668785614132301),(0xbc,0xac9b,0x9a4668785614132301)] [] [(0x49,5,6,false,[4,5]),(0x4a,5,6,false,[4,5]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d103 lb,d106 lb,d106 lb,d106 lb,d106 lb,d106 lb,d106 lb,trivial⟩

private theorem d66 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x3868785614132301 :=
  node lb full 0x3868785614132301 0 [(0x39,0,0x393868785614132301),(0x3a,0x9a,0x393868785614132301),(0x3b,0xab9a,0x393868785614132301),(0x3c,0xbcab9a,0x393868785614132301),(0x46,0,0x463868785614132301),(0x49,0x89786756,0x397989674514132301),(0x4a,0x9a89786756,0x397989674514132301),(0x4b,0xab9a89786756,0x397989674514132301),(0x4c,0xbcab9a89786756,0x397989674514132301),(0x69,0,0x693868785614132301),(0x6a,0x9a,0x693868785614132301),(0x6b,0xab9a,0x693868785614132301),(0x6c,0xbcab9a,0x693868785614132301),(0x9a,0,0x9a3868785614132301),(0x9b,0xab,0x9a3868785614132301),(0x9c,0xbcab,0x9a3868785614132301),(0xab,0xab9b,0x9a3868785614132301),(0xac,0xbcab9b,0x9a3868785614132301),(0xbc,0xac9b,0x9a3868785614132301)] [] [(0x34,4,21,false,[1]),(0x36,16,16,false,[])]
    (by decide +kernel) ⟨d102 lb,d102 lb,d102 lb,d102 lb,d103 lb,d92 lb,d92 lb,d92 lb,d92 lb,d104 lb,d104 lb,d104 lb,d104 lb,d105 lb,d105 lb,d105 lb,d105 lb,d105 lb,d105 lb,trivial⟩

private theorem d65 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a78465614132301 :=
  node lb full 0x9a78465614132301 0 [(0x48,0,0x9a4878465614132301),(0x4a,0x8a79,0x9a4878465614132301),(0x4b,0xab9a8978,0xab8947465614132301),(0x4c,0xbcab9a8978,0xab8947465614132301),(0x8a,0,0x8a9a78465614132301),(0x8b,0xab9a897969584736251403,0xab7989474656341201),(0x8c,0xbcab9a897969584736251403,0xab7989474656341201),(0xab,0x8b7a69584736251403,0xab7989474656341201),(0xac,0xbc8b7a69584736251403,0xab7989474656341201),(0xbc,0,0xbc9a78465614132301)] [] []
    (by decide +kernel) ⟨d99 lb,d99 lb,d98 lb,d98 lb,d100 lb,d86 lb,d86 lb,d86 lb,d86 lb,d101 lb,trivial⟩

private theorem d64 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4878465614132301 :=
  node lb full 0x4878465614132301 0 [(0x9a,0,0x9a4878465614132301),(0x9b,0xab,0x9a4878465614132301),(0x9c,0xbcab,0x9a4878465614132301),(0xab,0xab9b,0x9a4878465614132301),(0xac,0xbcab9b,0x9a4878465614132301),(0xbc,0xac9b,0x9a4878465614132301)] [] [(0x49,5,6,false,[4,5]),(0x4a,5,6,false,[4,5]),(0x4b,5,6,false,[4,5]),(0x4c,5,6,false,[4,5])]
    (by decide +kernel) ⟨d99 lb,d99 lb,d99 lb,d99 lb,d99 lb,d99 lb,trivial⟩

private theorem d63 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8947465614132301 :=
  node lb full 0x8947465614132301 0 [(0x79,0,0x798947465614132301),(0x7a,0x9a89,0x9a7847465614132301),(0x7b,0xab9a89,0x9a7847465614132301),(0x7c,0xbcab9a89,0x9a7847465614132301),(0x9a,0x9a897a69584736251403,0x7a7989474656341201),(0x9b,0xab9a897a69584736251403,0x7a7989474656341201),(0x9c,0xbcab9a897a69584736251403,0x7a7989474656341201),(0xab,0,0xab8947465614132301),(0xac,0xbc,0xab8947465614132301),(0xbc,0xbcac,0xab8947465614132301)] [] []
    (by decide +kernel) ⟨d97 lb,d96 lb,d96 lb,d96 lb,d85 lb,d85 lb,d85 lb,d98 lb,d98 lb,d98 lb,trivial⟩

private theorem d62 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7847465614132301 :=
  node lb full 0x7847465614132301 0 [(0x9a,0,0x9a7847465614132301),(0x9b,0xab,0x9a7847465614132301),(0x9c,0xbcab,0x9a7847465614132301),(0xab,0xab9b,0x9a7847465614132301),(0xac,0xbcab9b,0x9a7847465614132301),(0xbc,0xac9b,0x9a7847465614132301)] [] []
    (by decide +kernel) ⟨d96 lb,d96 lb,d96 lb,d96 lb,d96 lb,d96 lb,trivial⟩

private theorem d61 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab89674514132301 :=
  node lb full 0xab89674514132301 0 [(0x79,0,0xab7989674514132301),(0x7b,0x9b8a,0xab7989674514132301),(0x7c,0xbcab9a89584736251403,0xbc9a78474656341201),(0x9b,0x9b8a7b6a,0xab7989674514132301),(0x9c,0xbcab9a897a69584736251403,0xbc9a78474656341201),(0xbc,0xbcac9c8b7a69584736251403,0xbc9a78474656341201)] [] []
    (by decide +kernel) ⟨d95 lb,d95 lb,d83 lb,d95 lb,d83 lb,d83 lb,trivial⟩

private theorem d60 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7989674514132301 :=
  node lb full 0x7989674514132301 0 [(0x39,0,0x397989674514132301),(0x59,0,0x597989674514132301),(0x7a,0,0x7a7989674514132301),(0x7b,0xab,0x7a7989674514132301),(0x7c,0xbcab,0x7a7989674514132301),(0xab,0,0xab7989674514132301),(0xac,0xbc,0xab7989674514132301),(0xbc,0xbcac,0xab7989674514132301)] [] []
    (by decide +kernel) ⟨d92 lb,d93 lb,d94 lb,d94 lb,d94 lb,d95 lb,d95 lb,d95 lb,trivial⟩

private theorem d59 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a784656341201 :=
  node lb full 0xbc9a784656341201 0 [(0x48,0,0xbc9a48784656341201),(0x4a,0x8a79,0xbc9a48784656341201),(0x4c,0xac9b8a79,0xbc9a48784656341201),(0x8a,0,0xbc8a9a784656341201),(0x8c,0xac9b,0xbc8a9a784656341201),(0xac,0xac9b8c7b,0xbc8a9a784656341201)] [] []
    (by decide +kernel) ⟨d88 lb,d88 lb,d88 lb,d91 lb,d91 lb,d91 lb,trivial⟩

private theorem d58 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8a9a784656341201 :=
  node lb full 0x8a9a784656341201 0 [(0x48,0,0x488a9a784656341201),(0x4b,0xab9a8978,0x9bab89474656341201),(0x4c,0xbcab9a8978,0x9bab89474656341201),(0x6a,0,0x6a8a9a784656341201),(0x8b,0xab9a89786b5a4938,0x9bab89474656341201),(0x8c,0xbcab9a89786b5a4938,0x9bab89474656341201),(0xbc,0,0xbc8a9a784656341201)] [] []
    (by decide +kernel) ⟨d89 lb,d87 lb,d87 lb,d90 lb,d87 lb,d87 lb,d91 lb,trivial⟩

private theorem d57 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a48784656341201 :=
  node lb full 0x9a48784656341201 0 [(0xab,0x8b7a69584736,0x7bab79896745341201),(0xac,0xbc8b7a69584736,0x7bab79896745341201),(0xbc,0,0xbc9a48784656341201)] [] [(0x4a,3,4,false,[3,4]),(0x4b,3,4,false,[3,4]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d82 lb,d82 lb,d88 lb,trivial⟩

private theorem d56 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab89474656341201 :=
  node lb full 0xab89474656341201 0 [(0x79,0,0xab7989474656341201),(0x7b,0x9b8a,0xab7989474656341201),(0x7c,0xbcab9a89,0xbc9a78474656341201),(0x9b,0,0x9bab89474656341201),(0x9c,0xbcab9a897a69584736,0xbc7a79896745341201),(0xbc,0xbcac9c8b7a69584736,0xbc7a79896745341201)] [] []
    (by decide +kernel) ⟨d86 lb,d86 lb,d83 lb,d87 lb,d81 lb,d81 lb,trivial⟩

private theorem d55 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7989474656341201 :=
  node lb full 0x7989474656341201 0 [(0x29,0,0x297989474656341201),(0x7a,0,0x7a7989474656341201),(0x7b,0xab,0x7a7989474656341201),(0x7c,0xbcab,0x7a7989474656341201),(0xab,0,0xab7989474656341201),(0xac,0xbc,0xab7989474656341201),(0xbc,0xbcac,0xab7989474656341201)] [] []
    (by decide +kernel) ⟨d84 lb,d85 lb,d85 lb,d85 lb,d86 lb,d86 lb,d86 lb,trivial⟩

private theorem d54 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a78474656341201 :=
  node lb full 0x9a78474656341201 0 [(0xab,0x8b7a69584736,0xab7a79896745341201),(0xac,0xbc8b7a69584736,0xab7a79896745341201),(0xbc,0,0xbc9a78474656341201)] [] []
    (by decide +kernel) ⟨d80 lb,d80 lb,d83 lb,trivial⟩

private theorem d53 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab79896745341201 :=
  node lb full 0xab79896745341201 0 [(0x7b,0,0x7bab79896745341201),(0x7c,0xbcab,0xbc7a79896745341201),(0xbc,0xbcac9c8b7a69,0xacbc9a786745341201)] [] []
    (by decide +kernel) ⟨d82 lb,d81 lb,d79 lb,trivial⟩

private theorem d52 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7a79896745341201 :=
  node lb full 0x7a79896745341201 0 [(0xab,0,0xab7a79896745341201),(0xac,0xbc,0xab7a79896745341201),(0xbc,0,0xbc7a79896745341201)] [] []
    (by decide +kernel) ⟨d80 lb,d80 lb,d81 lb,trivial⟩

private theorem d51 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a786745341201 :=
  node lb full 0xbc9a786745341201 0 [(0xac,0,0xacbc9a786745341201)] [] []
    (by decide +kernel) ⟨d79 lb,trivial⟩

private theorem d50 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab9a786745341201 :=
  node lb full 0xab9a786745341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d49 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab896745132301 :=
  node lb full 0xab896745132301 0 [(0x15,0,0xab89671545132301),(0x17,0x5746,0xab89671545132301),(0x19,0x79685746,0xab89671545132301),(0x1b,0x9b8a79685746,0xab89671545132301),(0x1c,0xbcab9a8978675645,0xbc9a785614132301),(0x57,0,0xab89576745132301),(0x59,0x7968,0xab89576745132301),(0x5b,0x9b8a7968,0xab89576745132301),(0x5c,0xbcab9a897867564636251403,0xbc9a784656341201),(0x79,0x79685948,0xab89576745132301),(0x7b,0x9b8a79685948,0xab89576745132301),(0x7c,0xbcab9a89584736251403,0xbc9a784656341201),(0x9b,0x7b6a5948,0xab89576745132301),(0x9c,0xbcab9a897a69584736251403,0xbc9a784656341201),(0xbc,0xbcac9c8b7a69584736251403,0xbc9a784656341201)] [] []
    (by decide +kernel) ⟨d72 lb,d72 lb,d72 lb,d72 lb,d70 lb,d78 lb,d78 lb,d78 lb,d59 lb,d78 lb,d78 lb,d59 lb,d78 lb,d59 lb,d59 lb,trivial⟩

private theorem d48 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x89576745132301 :=
  node lb full 0x89576745132301 0 [(0x15,0,0x8915576745132301),(0x19,0x79685746,0x7989671545132301),(0x1a,0x9a8978675645,0x9a68785614132301),(0x1b,0xab9a8978675645,0x9a68785614132301),(0x1c,0xbcab9a8978675645,0x9a68785614132301),(0x37,0,0x8937576745132301),(0x59,0x7968574639281706,0x7989671545132301),(0x5a,0x9a897867564538271605,0x9a68785614132301),(0x5b,0xab9a897867564538271605,0x9a68785614132301),(0x5c,0xbcab9a897867564538271605,0x9a68785614132301),(0x9a,0x9a897a69584736251403,0x8a9a784656341201),(0x9b,0xab9a897a69584736251403,0x8a9a784656341201),(0x9c,0xbcab9a897a69584736251403,0x8a9a784656341201),(0xab,0,0xab89576745132301),(0xac,0xbc,0xab89576745132301),(0xbc,0xbcac,0xab89576745132301)] [] []
    (by decide +kernel) ⟨d75 lb,d71 lb,d69 lb,d69 lb,d69 lb,d77 lb,d71 lb,d69 lb,d69 lb,d69 lb,d58 lb,d58 lb,d58 lb,d78 lb,d78 lb,d78 lb,trivial⟩

private theorem d47 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x37576745132301 :=
  node lb full 0x37576745132301 0 [(0x15,0,0x3715576745132301),(0x18,0x78675645,0x3868785614132301),(0x19,0x8978675645,0x3868785614132301),(0x1a,0x9a8978675645,0x3868785614132301),(0x1b,0xab9a8978675645,0x3868785614132301),(0x1c,0xbcab9a8978675645,0x3868785614132301),(0x38,0,0x3837576745132301),(0x39,0x89,0x3837576745132301),(0x3a,0x9a89,0x3837576745132301),(0x3b,0xab9a89,0x3837576745132301),(0x3c,0xbcab9a89,0x3837576745132301),(0x58,0x78675645271605,0x3868785614132301),(0x59,0x8978675645271605,0x3868785614132301),(0x5a,0x9a8978675645271605,0x3868785614132301),(0x5b,0xab9a8978675645271605,0x3868785614132301),(0x5c,0xbcab9a8978675645271605,0x3868785614132301),(0x89,0,0x8937576745132301),(0x8a,0x9a,0x8937576745132301),(0x8b,0xab9a,0x8937576745132301),(0x8c,0xbcab9a,0x8937576745132301),(0x9a,0x9a8a,0x8937576745132301),(0x9b,0xab9a8a,0x8937576745132301),(0x9c,0xbcab9a8a,0x8937576745132301),(0xab,0x9b8a,0x8937576745132301),(0xac,0xbc9b8a,0x8937576745132301),(0xbc,0xbcac9b8a,0x8937576745132301)] [] [(0x13,20,20,false,[]),(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d73 lb,d66 lb,d66 lb,d66 lb,d66 lb,d66 lb,d76 lb,d76 lb,d76 lb,d76 lb,d76 lb,d66 lb,d66 lb,d66 lb,d66 lb,d66 lb,d77 lb,d77 lb,d77 lb,d77 lb,d77 lb,d77 lb,d77 lb,d77 lb,d77 lb,d77 lb,trivial⟩

private theorem d46 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x15576745132301 :=
  node lb full 0x15576745132301 0 [(0x37,0,0x3715576745132301),(0x58,0,0x5815576745132301),(0x59,0x89,0x5815576745132301),(0x5a,0x9a89,0x5815576745132301),(0x5b,0xab9a89,0x5815576745132301),(0x5c,0xbcab9a89,0x5815576745132301),(0x89,0,0x8915576745132301),(0x8a,0x9a,0x8915576745132301),(0x8b,0xab9a,0x8915576745132301),(0x8c,0xbcab9a,0x8915576745132301),(0x9a,0x9a8a,0x8915576745132301),(0x9b,0xab9a8a,0x8915576745132301),(0x9c,0xbcab9a8a,0x8915576745132301),(0xab,0x9b8a,0x8915576745132301),(0xac,0xbc9b8a,0x8915576745132301),(0xbc,0xbcac9b8a,0x8915576745132301)] [] [(0x18,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d73 lb,d74 lb,d74 lb,d74 lb,d74 lb,d74 lb,d75 lb,d75 lb,d75 lb,d75 lb,d75 lb,d75 lb,d75 lb,d75 lb,d75 lb,d75 lb,trivial⟩

private theorem d45 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x89671545132301 :=
  node lb full 0x89671545132301 0 [(0x79,0,0x7989671545132301),(0x7a,0x9a89584736251403,0x9a48784656341201),(0x7b,0xab9a89584736251403,0x9a48784656341201),(0x7c,0xbcab9a89584736251403,0x9a48784656341201),(0x9a,0x9a897a69584736251403,0x9a48784656341201),(0x9b,0xab9a897a69584736251403,0x9a48784656341201),(0x9c,0xbcab9a897a69584736251403,0x9a48784656341201),(0xab,0,0xab89671545132301),(0xac,0xbc,0xab89671545132301),(0xbc,0xbcac,0xab89671545132301)] [] [(0x17,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d71 lb,d57 lb,d57 lb,d57 lb,d57 lb,d57 lb,d57 lb,d72 lb,d72 lb,d72 lb,trivial⟩

private theorem d44 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a785614132301 :=
  node lb full 0x9a785614132301 0 [(0x46,0,0x9a78465614132301),(0x48,0x6857,0x9a78465614132301),(0x4a,0x8a796857,0x9a78465614132301),(0x4b,0xab9a89786756,0xab89674514132301),(0x4c,0xbcab9a89786756,0xab89674514132301),(0x68,0,0x9a68785614132301),(0x6a,0x8a79,0x9a68785614132301),(0x6b,0xab9a897867564736251403,0xab89474656341201),(0x6c,0xbcab9a897867564736251403,0xab89474656341201),(0x8a,0x8a796a59,0x9a68785614132301),(0x8b,0xab9a897969584736251403,0xab89474656341201),(0x8c,0xbcab9a897969584736251403,0xab89474656341201),(0xab,0x8b7a69584736251403,0xab89474656341201),(0xac,0xbc8b7a69584736251403,0xab89474656341201),(0xbc,0,0xbc9a785614132301)] [] []
    (by decide +kernel) ⟨d65 lb,d65 lb,d65 lb,d61 lb,d61 lb,d69 lb,d69 lb,d56 lb,d56 lb,d69 lb,d56 lb,d56 lb,d56 lb,d56 lb,d70 lb,trivial⟩

private theorem d43 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x68785614132301 :=
  node lb full 0x68785614132301 0 [(0x38,0,0x3868785614132301),(0x46,0,0x4668785614132301),(0x49,0x89786756,0x7989674514132301),(0x4a,0x9a89786756,0x7989674514132301),(0x4b,0xab9a89786756,0x7989674514132301),(0x4c,0xbcab9a89786756,0x7989674514132301),(0x69,0,0x6968785614132301),(0x6a,0x9a,0x6968785614132301),(0x6b,0xab9a,0x6968785614132301),(0x6c,0xbcab9a,0x6968785614132301),(0x9a,0,0x9a68785614132301),(0x9b,0xab,0x9a68785614132301),(0x9c,0xbcab,0x9a68785614132301),(0xab,0xab9b,0x9a68785614132301),(0xac,0xbcab9b,0x9a68785614132301),(0xbc,0xac9b,0x9a68785614132301)] [] []
    (by decide +kernel) ⟨d66 lb,d67 lb,d60 lb,d60 lb,d60 lb,d60 lb,d68 lb,d68 lb,d68 lb,d68 lb,d69 lb,d69 lb,d69 lb,d69 lb,d69 lb,d69 lb,trivial⟩

private theorem d42 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x78465614132301 :=
  node lb full 0x78465614132301 0 [(0x48,0,0x4878465614132301),(0x49,0x8978,0x8947465614132301),(0x4a,0x9a8978,0x8947465614132301),(0x4b,0xab9a8978,0x8947465614132301),(0x4c,0xbcab9a8978,0x8947465614132301),(0x89,0x897969584736251403,0x7989474656341201),(0x8a,0x9a897969584736251403,0x7989474656341201),(0x8b,0xab9a897969584736251403,0x7989474656341201),(0x8c,0xbcab9a897969584736251403,0x7989474656341201),(0x9a,0,0x9a78465614132301),(0x9b,0xab,0x9a78465614132301),(0x9c,0xbcab,0x9a78465614132301),(0xab,0xab9b,0x9a78465614132301),(0xac,0xbcab9b,0x9a78465614132301),(0xbc,0xac9b,0x9a78465614132301)] [] []
    (by decide +kernel) ⟨d64 lb,d63 lb,d63 lb,d63 lb,d63 lb,d55 lb,d55 lb,d55 lb,d55 lb,d65 lb,d65 lb,d65 lb,d65 lb,d65 lb,d65 lb,trivial⟩

private theorem d41 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x47465614132301 :=
  node lb full 0x47465614132301 0 [(0x78,0,0x7847465614132301),(0x79,0x89,0x7847465614132301),(0x7a,0x9a89,0x7847465614132301),(0x7b,0xab9a89,0x7847465614132301),(0x7c,0xbcab9a89,0x7847465614132301),(0x89,0,0x8947465614132301),(0x8a,0x9a,0x8947465614132301),(0x8b,0xab9a,0x8947465614132301),(0x8c,0xbcab9a,0x8947465614132301),(0x9a,0x9a8a,0x8947465614132301),(0x9b,0xab9a8a,0x8947465614132301),(0x9c,0xbcab9a8a,0x8947465614132301),(0xab,0x9b8a,0x8947465614132301),(0xac,0xbc9b8a,0x8947465614132301),(0xbc,0xbcac9b8a,0x8947465614132301)] [] []
    (by decide +kernel) ⟨d62 lb,d62 lb,d62 lb,d62 lb,d62 lb,d63 lb,d63 lb,d63 lb,d63 lb,d63 lb,d63 lb,d63 lb,d63 lb,d63 lb,d63 lb,trivial⟩

private theorem d40 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x89674514132301 :=
  node lb full 0x89674514132301 0 [(0x79,0,0x7989674514132301),(0x7a,0x9a89584736251403,0x9a78474656341201),(0x7b,0xab9a89584736251403,0x9a78474656341201),(0x7c,0xbcab9a89584736251403,0x9a78474656341201),(0x9a,0x9a897a69584736251403,0x9a78474656341201),(0x9b,0xab9a897a69584736251403,0x9a78474656341201),(0x9c,0xbcab9a897a69584736251403,0x9a78474656341201),(0xab,0,0xab89674514132301),(0xac,0xbc,0xab89674514132301),(0xbc,0xbcac,0xab89674514132301)] [] []
    (by decide +kernel) ⟨d60 lb,d54 lb,d54 lb,d54 lb,d54 lb,d54 lb,d54 lb,d61 lb,d61 lb,d61 lb,trivial⟩

private theorem d39 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xbc9a7856341201 :=
  node lb full 0xbc9a7856341201 0 [(0x46,0,0xbc9a784656341201),(0x48,0x6857,0xbc9a784656341201),(0x4a,0x8a796857,0xbc9a784656341201),(0x4c,0xac9b8a796857,0xbc9a784656341201),(0x68,0x68574837,0xbc9a784656341201),(0x6a,0x8a7968574837,0xbc9a784656341201),(0x6c,0xac9b8a7968574837,0xbc9a784656341201),(0x8a,0x6a594837,0xbc9a784656341201),(0x8c,0xac9b6a594837,0xbc9a784656341201),(0xac,0xac9b8c7b6a594837,0xbc9a784656341201)] [] []
    (by decide +kernel) ⟨d59 lb,d59 lb,d59 lb,d59 lb,d59 lb,d59 lb,d59 lb,d59 lb,d59 lb,d59 lb,trivial⟩

private theorem d38 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a784656341201 :=
  node lb full 0x9a784656341201 0 [(0x48,0,0x9a48784656341201),(0x4a,0x8a79,0x9a48784656341201),(0x4b,0xab9a8978,0xab89474656341201),(0x4c,0xbcab9a8978,0xab89474656341201),(0x8a,0,0x8a9a784656341201),(0x8b,0xab9a897969584736,0xab79896745341201),(0x8c,0xbcab9a897969584736,0xab79896745341201),(0xab,0x8b7a69584736,0xab79896745341201),(0xac,0xbc8b7a69584736,0xab79896745341201),(0xbc,0,0xbc9a784656341201)] [] []
    (by decide +kernel) ⟨d57 lb,d57 lb,d56 lb,d56 lb,d58 lb,d53 lb,d53 lb,d53 lb,d53 lb,d59 lb,trivial⟩

private theorem d37 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x48784656341201 :=
  node lb full 0x48784656341201 0 [(0x9a,0,0x9a48784656341201),(0x9b,0xab,0x9a48784656341201),(0x9c,0xbcab,0x9a48784656341201),(0xab,0xab9b,0x9a48784656341201),(0xac,0xbcab9b,0x9a48784656341201),(0xbc,0xac9b,0x9a48784656341201)] [] [(0x49,3,4,false,[3,4]),(0x4a,3,4,false,[3,4]),(0x4b,3,4,false,[3,4]),(0x4c,3,4,false,[3,4])]
    (by decide +kernel) ⟨d57 lb,d57 lb,d57 lb,d57 lb,d57 lb,d57 lb,trivial⟩

private theorem d36 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x89474656341201 :=
  node lb full 0x89474656341201 0 [(0x79,0,0x7989474656341201),(0x7a,0x9a89,0x9a78474656341201),(0x7b,0xab9a89,0x9a78474656341201),(0x7c,0xbcab9a89,0x9a78474656341201),(0x9a,0x9a897a69584736,0x7a79896745341201),(0x9b,0xab9a897a69584736,0x7a79896745341201),(0x9c,0xbcab9a897a69584736,0x7a79896745341201),(0xab,0,0xab89474656341201),(0xac,0xbc,0xab89474656341201),(0xbc,0xbcac,0xab89474656341201)] [] []
    (by decide +kernel) ⟨d55 lb,d54 lb,d54 lb,d54 lb,d52 lb,d52 lb,d52 lb,d56 lb,d56 lb,d56 lb,trivial⟩

private theorem d35 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x78474656341201 :=
  node lb full 0x78474656341201 0 [(0x9a,0,0x9a78474656341201),(0x9b,0xab,0x9a78474656341201),(0x9c,0xbcab,0x9a78474656341201),(0xab,0xab9b,0x9a78474656341201),(0xac,0xbcab9b,0x9a78474656341201),(0xbc,0xac9b,0x9a78474656341201)] [] []
    (by decide +kernel) ⟨d54 lb,d54 lb,d54 lb,d54 lb,d54 lb,d54 lb,trivial⟩

private theorem d34 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab896745341201 :=
  node lb full 0xab896745341201 0 [(0x79,0,0xab79896745341201),(0x7b,0x9b8a,0xab79896745341201),(0x7c,0xbcab9a89,0xbc9a786745341201),(0x9b,0x9b8a7b6a,0xab79896745341201),(0x9c,0xbcab9a897a69,0xbc9a786745341201),(0xbc,0xbcac9c8b7a69,0xbc9a786745341201)] [] []
    (by decide +kernel) ⟨d53 lb,d53 lb,d51 lb,d53 lb,d51 lb,d51 lb,trivial⟩

private theorem d33 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x79896745341201 :=
  node lb full 0x79896745341201 0 [(0x7a,0,0x7a79896745341201),(0x7b,0xab,0x7a79896745341201),(0x7c,0xbcab,0x7a79896745341201),(0xab,0,0xab79896745341201),(0xac,0xbc,0xab79896745341201),(0xbc,0xbcac,0xab79896745341201)] [] []
    (by decide +kernel) ⟨d52 lb,d52 lb,d52 lb,d53 lb,d53 lb,d53 lb,trivial⟩

private theorem d32 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a786745341201 :=
  node lb full 0x9a786745341201 0 [(0xab,0,0xab9a786745341201),(0xac,0xbc,0xab9a786745341201),(0xbc,0,0xbc9a786745341201)] [] []
    (by decide +kernel) ⟨d50 lb,d50 lb,d51 lb,trivial⟩

private theorem d31 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0xab8967452301 :=
  node lb full 0xab8967452301 0 [(0x13,0,0xab896745132301),(0x15,0x3524,0xab896745132301),(0x17,0x57463524,0xab896745132301),(0x19,0x796857463524,0xab896745132301),(0x1b,0x9b8a796857463524,0xab896745132301),(0x1c,0xbcab9a89786756453423,0xbc9a7856341201),(0x35,0x35241504,0xab896745132301),(0x37,0x574635241504,0xab896745132301),(0x39,0x7968574635241504,0xab896745132301),(0x3b,0x9b8a7968574635241504,0xab896745132301),(0x3c,0xbcab9a897867564534231403,0xbc9a7856341201),(0x57,0x37261504,0xab896745132301),(0x59,0x796837261504,0xab896745132301),(0x5b,0x9b8a796837261504,0xab896745132301),(0x5c,0xbcab9a897867564636251403,0xbc9a7856341201),(0x79,0x7968594837261504,0xab896745132301),(0x7b,0x9b8a7968594837261504,0xab896745132301),(0x7c,0xbcab9a89584736251403,0xbc9a7856341201),(0x9b,0x7b6a594837261504,0xab896745132301),(0x9c,0xbcab9a897a69584736251403,0xbc9a7856341201),(0xbc,0xbcac9c8b7a69584736251403,0xbc9a7856341201)] [] []
    (by decide +kernel) ⟨d49 lb,d49 lb,d49 lb,d49 lb,d49 lb,d39 lb,d49 lb,d49 lb,d49 lb,d49 lb,d39 lb,d49 lb,d49 lb,d49 lb,d39 lb,d49 lb,d49 lb,d39 lb,d49 lb,d39 lb,d39 lb,trivial⟩

private theorem d30 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x896745132301 :=
  node lb full 0x896745132301 0 [(0x15,0,0x89671545132301),(0x17,0x5746,0x89671545132301),(0x19,0x79685746,0x89671545132301),(0x1a,0x9a8978675645,0x9a785614132301),(0x1b,0xab9a8978675645,0x9a785614132301),(0x1c,0xbcab9a8978675645,0x9a785614132301),(0x57,0,0x89576745132301),(0x59,0x7968,0x89576745132301),(0x5a,0x9a897867564636251403,0x9a784656341201),(0x5b,0xab9a897867564636251403,0x9a784656341201),(0x5c,0xbcab9a897867564636251403,0x9a784656341201),(0x79,0x79685948,0x89576745132301),(0x7a,0x9a89584736251403,0x9a784656341201),(0x7b,0xab9a89584736251403,0x9a784656341201),(0x7c,0xbcab9a89584736251403,0x9a784656341201),(0x9a,0x9a897a69584736251403,0x9a784656341201),(0x9b,0xab9a897a69584736251403,0x9a784656341201),(0x9c,0xbcab9a897a69584736251403,0x9a784656341201),(0xab,0,0xab896745132301),(0xac,0xbc,0xab896745132301),(0xbc,0xbcac,0xab896745132301)] [] []
    (by decide +kernel) ⟨d45 lb,d45 lb,d45 lb,d44 lb,d44 lb,d44 lb,d48 lb,d48 lb,d38 lb,d38 lb,d38 lb,d48 lb,d38 lb,d38 lb,d38 lb,d38 lb,d38 lb,d38 lb,d49 lb,d49 lb,d49 lb,trivial⟩

private theorem d29 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x576745132301 :=
  node lb full 0x576745132301 0 [(0x15,0,0x15576745132301),(0x18,0x78675645,0x68785614132301),(0x19,0x8978675645,0x68785614132301),(0x1a,0x9a8978675645,0x68785614132301),(0x1b,0xab9a8978675645,0x68785614132301),(0x1c,0xbcab9a8978675645,0x68785614132301),(0x37,0,0x37576745132301),(0x58,0x7867564538271605,0x68785614132301),(0x59,0x897867564538271605,0x68785614132301),(0x5a,0x9a897867564538271605,0x68785614132301),(0x5b,0xab9a897867564538271605,0x68785614132301),(0x5c,0xbcab9a897867564538271605,0x68785614132301),(0x89,0,0x89576745132301),(0x8a,0x9a,0x89576745132301),(0x8b,0xab9a,0x89576745132301),(0x8c,0xbcab9a,0x89576745132301),(0x9a,0x9a8a,0x89576745132301),(0x9b,0xab9a8a,0x89576745132301),(0x9c,0xbcab9a8a,0x89576745132301),(0xab,0x9b8a,0x89576745132301),(0xac,0xbc9b8a,0x89576745132301),(0xbc,0xbcac9b8a,0x89576745132301)] [] []
    (by decide +kernel) ⟨d46 lb,d43 lb,d43 lb,d43 lb,d43 lb,d43 lb,d47 lb,d43 lb,d43 lb,d43 lb,d43 lb,d43 lb,d48 lb,d48 lb,d48 lb,d48 lb,d48 lb,d48 lb,d48 lb,d48 lb,d48 lb,d48 lb,trivial⟩

private theorem d28 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x671545132301 :=
  node lb full 0x671545132301 0 [(0x78,0x584736251403,0x48784656341201),(0x79,0x89584736251403,0x48784656341201),(0x7a,0x9a89584736251403,0x48784656341201),(0x7b,0xab9a89584736251403,0x48784656341201),(0x7c,0xbcab9a89584736251403,0x48784656341201),(0x89,0,0x89671545132301),(0x8a,0x9a,0x89671545132301),(0x8b,0xab9a,0x89671545132301),(0x8c,0xbcab9a,0x89671545132301),(0x9a,0x9a8a,0x89671545132301),(0x9b,0xab9a8a,0x89671545132301),(0x9c,0xbcab9a8a,0x89671545132301),(0xab,0x9b8a,0x89671545132301),(0xac,0xbc9b8a,0x89671545132301),(0xbc,0xbcac9b8a,0x89671545132301)] [] [(0x17,0,1,false,[0,1]),(0x18,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d37 lb,d37 lb,d37 lb,d37 lb,d37 lb,d45 lb,d45 lb,d45 lb,d45 lb,d45 lb,d45 lb,d45 lb,d45 lb,d45 lb,d45 lb,trivial⟩

private theorem d27 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x785614132301 :=
  node lb full 0x785614132301 0 [(0x46,0,0x78465614132301),(0x48,0x6857,0x78465614132301),(0x49,0x89786756,0x89674514132301),(0x4a,0x9a89786756,0x89674514132301),(0x4b,0xab9a89786756,0x89674514132301),(0x4c,0xbcab9a89786756,0x89674514132301),(0x68,0,0x68785614132301),(0x69,0x897867564736251403,0x89474656341201),(0x6a,0x9a897867564736251403,0x89474656341201),(0x6b,0xab9a897867564736251403,0x89474656341201),(0x6c,0xbcab9a897867564736251403,0x89474656341201),(0x89,0x897969584736251403,0x89474656341201),(0x8a,0x9a897969584736251403,0x89474656341201),(0x8b,0xab9a897969584736251403,0x89474656341201),(0x8c,0xbcab9a897969584736251403,0x89474656341201),(0x9a,0,0x9a785614132301),(0x9b,0xab,0x9a785614132301),(0x9c,0xbcab,0x9a785614132301),(0xab,0xab9b,0x9a785614132301),(0xac,0xbcab9b,0x9a785614132301),(0xbc,0xac9b,0x9a785614132301)] [] []
    (by decide +kernel) ⟨d42 lb,d42 lb,d40 lb,d40 lb,d40 lb,d40 lb,d43 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,d44 lb,d44 lb,d44 lb,d44 lb,d44 lb,d44 lb,trivial⟩

private theorem d26 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x465614132301 :=
  node lb full 0x465614132301 0 [(0x47,0,0x47465614132301),(0x48,0x78,0x47465614132301),(0x49,0x8978,0x47465614132301),(0x4a,0x9a8978,0x47465614132301),(0x4b,0xab9a8978,0x47465614132301),(0x4c,0xbcab9a8978,0x47465614132301),(0x78,0,0x78465614132301),(0x79,0x89,0x78465614132301),(0x7a,0x9a89,0x78465614132301),(0x7b,0xab9a89,0x78465614132301),(0x7c,0xbcab9a89,0x78465614132301),(0x89,0x8979,0x78465614132301),(0x8a,0x9a8979,0x78465614132301),(0x8b,0xab9a8979,0x78465614132301),(0x8c,0xbcab9a8979,0x78465614132301),(0x9a,0x8a79,0x78465614132301),(0x9b,0xab8a79,0x78465614132301),(0x9c,0xbcab8a79,0x78465614132301),(0xab,0xab9b8a79,0x78465614132301),(0xac,0xbcab9b8a79,0x78465614132301),(0xbc,0xac9b8a79,0x78465614132301)] [] []
    (by decide +kernel) ⟨d41 lb,d41 lb,d41 lb,d41 lb,d41 lb,d41 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,d42 lb,trivial⟩

private theorem d25 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x674514132301 :=
  node lb full 0x674514132301 0 [(0x78,0x584736251403,0x78474656341201),(0x79,0x89584736251403,0x78474656341201),(0x7a,0x9a89584736251403,0x78474656341201),(0x7b,0xab9a89584736251403,0x78474656341201),(0x7c,0xbcab9a89584736251403,0x78474656341201),(0x89,0,0x89674514132301),(0x8a,0x9a,0x89674514132301),(0x8b,0xab9a,0x89674514132301),(0x8c,0xbcab9a,0x89674514132301),(0x9a,0x9a8a,0x89674514132301),(0x9b,0xab9a8a,0x89674514132301),(0x9c,0xbcab9a8a,0x89674514132301),(0xab,0x9b8a,0x89674514132301),(0xac,0xbc9b8a,0x89674514132301),(0xbc,0xbcac9b8a,0x89674514132301)] [] []
    (by decide +kernel) ⟨d35 lb,d35 lb,d35 lb,d35 lb,d35 lb,d40 lb,d40 lb,d40 lb,d40 lb,d40 lb,d40 lb,d40 lb,d40 lb,d40 lb,d40 lb,trivial⟩

private theorem d24 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x9a7856341201 :=
  node lb full 0x9a7856341201 0 [(0x46,0,0x9a784656341201),(0x48,0x6857,0x9a784656341201),(0x4a,0x8a796857,0x9a784656341201),(0x4b,0xab9a89786756,0xab896745341201),(0x4c,0xbcab9a89786756,0xab896745341201),(0x68,0x68574837,0x9a784656341201),(0x6a,0x8a7968574837,0x9a784656341201),(0x6b,0xab9a897867564736,0xab896745341201),(0x6c,0xbcab9a897867564736,0xab896745341201),(0x8a,0x6a594837,0x9a784656341201),(0x8b,0xab9a897969584736,0xab896745341201),(0x8c,0xbcab9a897969584736,0xab896745341201),(0xab,0x8b7a69584736,0xab896745341201),(0xac,0xbc8b7a69584736,0xab896745341201),(0xbc,0,0xbc9a7856341201)] [] []
    (by decide +kernel) ⟨d38 lb,d38 lb,d38 lb,d34 lb,d34 lb,d38 lb,d38 lb,d34 lb,d34 lb,d38 lb,d34 lb,d34 lb,d34 lb,d34 lb,d39 lb,trivial⟩

private theorem d23 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x784656341201 :=
  node lb full 0x784656341201 0 [(0x48,0,0x48784656341201),(0x49,0x8978,0x89474656341201),(0x4a,0x9a8978,0x89474656341201),(0x4b,0xab9a8978,0x89474656341201),(0x4c,0xbcab9a8978,0x89474656341201),(0x89,0x897969584736,0x79896745341201),(0x8a,0x9a897969584736,0x79896745341201),(0x8b,0xab9a897969584736,0x79896745341201),(0x8c,0xbcab9a897969584736,0x79896745341201),(0x9a,0,0x9a784656341201),(0x9b,0xab,0x9a784656341201),(0x9c,0xbcab,0x9a784656341201),(0xab,0xab9b,0x9a784656341201),(0xac,0xbcab9b,0x9a784656341201),(0xbc,0xac9b,0x9a784656341201)] [] []
    (by decide +kernel) ⟨d37 lb,d36 lb,d36 lb,d36 lb,d36 lb,d33 lb,d33 lb,d33 lb,d33 lb,d38 lb,d38 lb,d38 lb,d38 lb,d38 lb,d38 lb,trivial⟩

private theorem d22 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x474656341201 :=
  node lb full 0x474656341201 0 [(0x78,0,0x78474656341201),(0x79,0x89,0x78474656341201),(0x7a,0x9a89,0x78474656341201),(0x7b,0xab9a89,0x78474656341201),(0x7c,0xbcab9a89,0x78474656341201),(0x89,0,0x89474656341201),(0x8a,0x9a,0x89474656341201),(0x8b,0xab9a,0x89474656341201),(0x8c,0xbcab9a,0x89474656341201),(0x9a,0x9a8a,0x89474656341201),(0x9b,0xab9a8a,0x89474656341201),(0x9c,0xbcab9a8a,0x89474656341201),(0xab,0x9b8a,0x89474656341201),(0xac,0xbc9b8a,0x89474656341201),(0xbc,0xbcac9b8a,0x89474656341201)] [] []
    (by decide +kernel) ⟨d35 lb,d35 lb,d35 lb,d35 lb,d35 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,d36 lb,trivial⟩

private theorem d21 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x896745341201 :=
  node lb full 0x896745341201 0 [(0x79,0,0x79896745341201),(0x7a,0x9a89,0x9a786745341201),(0x7b,0xab9a89,0x9a786745341201),(0x7c,0xbcab9a89,0x9a786745341201),(0x9a,0x9a897a69,0x9a786745341201),(0x9b,0xab9a897a69,0x9a786745341201),(0x9c,0xbcab9a897a69,0x9a786745341201),(0xab,0,0xab896745341201),(0xac,0xbc,0xab896745341201),(0xbc,0xbcac,0xab896745341201)] [] []
    (by decide +kernel) ⟨d33 lb,d32 lb,d32 lb,d32 lb,d32 lb,d32 lb,d32 lb,d34 lb,d34 lb,d34 lb,trivial⟩

private theorem d20 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x786745341201 :=
  node lb full 0x786745341201 0 [(0x9a,0,0x9a786745341201),(0x9b,0xab,0x9a786745341201),(0x9c,0xbcab,0x9a786745341201),(0xab,0xab9b,0x9a786745341201),(0xac,0xbcab9b,0x9a786745341201),(0xbc,0xac9b,0x9a786745341201)] [] []
    (by decide +kernel) ⟨d32 lb,d32 lb,d32 lb,d32 lb,d32 lb,d32 lb,trivial⟩

private theorem d19 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x8967452301 :=
  node lb full 0x8967452301 0 [(0x13,0,0x896745132301),(0x15,0x3524,0x896745132301),(0x17,0x57463524,0x896745132301),(0x19,0x796857463524,0x896745132301),(0x1a,0x9a89786756453423,0x9a7856341201),(0x1b,0xab9a89786756453423,0x9a7856341201),(0x1c,0xbcab9a89786756453423,0x9a7856341201),(0x35,0x35241504,0x896745132301),(0x37,0x574635241504,0x896745132301),(0x39,0x7968574635241504,0x896745132301),(0x3a,0x9a897867564534231403,0x9a7856341201),(0x3b,0xab9a897867564534231403,0x9a7856341201),(0x3c,0xbcab9a897867564534231403,0x9a7856341201),(0x57,0x37261504,0x896745132301),(0x59,0x796837261504,0x896745132301),(0x5a,0x9a897867564636251403,0x9a7856341201),(0x5b,0xab9a897867564636251403,0x9a7856341201),(0x5c,0xbcab9a897867564636251403,0x9a7856341201),(0x79,0x7968594837261504,0x896745132301),(0x7a,0x9a89584736251403,0x9a7856341201),(0x7b,0xab9a89584736251403,0x9a7856341201),(0x7c,0xbcab9a89584736251403,0x9a7856341201),(0x9a,0x9a897a69584736251403,0x9a7856341201),(0x9b,0xab9a897a69584736251403,0x9a7856341201),(0x9c,0xbcab9a897a69584736251403,0x9a7856341201),(0xab,0,0xab8967452301),(0xac,0xbc,0xab8967452301),(0xbc,0xbcac,0xab8967452301)] [] []
    (by decide +kernel) ⟨d30 lb,d30 lb,d30 lb,d30 lb,d24 lb,d24 lb,d24 lb,d30 lb,d30 lb,d30 lb,d24 lb,d24 lb,d24 lb,d30 lb,d30 lb,d24 lb,d24 lb,d24 lb,d30 lb,d24 lb,d24 lb,d24 lb,d24 lb,d24 lb,d24 lb,d31 lb,d31 lb,d31 lb,trivial⟩

private theorem d18 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6745132301 :=
  node lb full 0x6745132301 0 [(0x15,0,0x671545132301),(0x17,0x5746,0x671545132301),(0x18,0x78675645,0x785614132301),(0x19,0x8978675645,0x785614132301),(0x1a,0x9a8978675645,0x785614132301),(0x1b,0xab9a8978675645,0x785614132301),(0x1c,0xbcab9a8978675645,0x785614132301),(0x57,0,0x576745132301),(0x58,0x7867564636251403,0x784656341201),(0x59,0x897867564636251403,0x784656341201),(0x5a,0x9a897867564636251403,0x784656341201),(0x5b,0xab9a897867564636251403,0x784656341201),(0x5c,0xbcab9a897867564636251403,0x784656341201),(0x78,0x584736251403,0x784656341201),(0x79,0x89584736251403,0x784656341201),(0x7a,0x9a89584736251403,0x784656341201),(0x7b,0xab9a89584736251403,0x784656341201),(0x7c,0xbcab9a89584736251403,0x784656341201),(0x89,0,0x896745132301),(0x8a,0x9a,0x896745132301),(0x8b,0xab9a,0x896745132301),(0x8c,0xbcab9a,0x896745132301),(0x9a,0x9a8a,0x896745132301),(0x9b,0xab9a8a,0x896745132301),(0x9c,0xbcab9a8a,0x896745132301),(0xab,0x9b8a,0x896745132301),(0xac,0xbc9b8a,0x896745132301),(0xbc,0xbcac9b8a,0x896745132301)] [] []
    (by decide +kernel) ⟨d28 lb,d28 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d29 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d30 lb,d30 lb,d30 lb,d30 lb,d30 lb,d30 lb,d30 lb,d30 lb,d30 lb,d30 lb,trivial⟩

private theorem d17 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x1545132301 :=
  node lb full 0x1545132301 0 [(0x67,0,0x671545132301),(0x68,0x78,0x671545132301),(0x69,0x8978,0x671545132301),(0x6a,0x9a8978,0x671545132301),(0x6b,0xab9a8978,0x671545132301),(0x6c,0xbcab9a8978,0x671545132301),(0x78,0x7868,0x671545132301),(0x79,0x897868,0x671545132301),(0x7a,0x9a897868,0x671545132301),(0x7b,0xab9a897868,0x671545132301),(0x7c,0xbcab9a897868,0x671545132301),(0x89,0x7968,0x671545132301),(0x8a,0x9a7968,0x671545132301),(0x8b,0xab9a7968,0x671545132301),(0x8c,0xbcab9a7968,0x671545132301),(0x9a,0x9a8a7968,0x671545132301),(0x9b,0xab9a8a7968,0x671545132301),(0x9c,0xbcab9a8a7968,0x671545132301),(0xab,0x9b8a7968,0x671545132301),(0xac,0xbc9b8a7968,0x671545132301),(0xbc,0xbcac9b8a7968,0x671545132301)] [] [(0x16,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x18,0,1,false,[0,1]),(0x19,0,1,false,[0,1]),(0x1a,0,1,false,[0,1]),(0x1b,0,1,false,[0,1]),(0x1c,0,1,false,[0,1])]
    (by decide +kernel) ⟨d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,d28 lb,trivial⟩

private theorem d16 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x5614132301 :=
  node lb full 0x5614132301 0 [(0x46,0,0x465614132301),(0x47,0x6756,0x674514132301),(0x48,0x786756,0x674514132301),(0x49,0x89786756,0x674514132301),(0x4a,0x9a89786756,0x674514132301),(0x4b,0xab9a89786756,0x674514132301),(0x4c,0xbcab9a89786756,0x674514132301),(0x67,0x67564736251403,0x474656341201),(0x68,0x7867564736251403,0x474656341201),(0x69,0x897867564736251403,0x474656341201),(0x6a,0x9a897867564736251403,0x474656341201),(0x6b,0xab9a897867564736251403,0x474656341201),(0x6c,0xbcab9a897867564736251403,0x474656341201),(0x78,0,0x785614132301),(0x79,0x89,0x785614132301),(0x7a,0x9a89,0x785614132301),(0x7b,0xab9a89,0x785614132301),(0x7c,0xbcab9a89,0x785614132301),(0x89,0x8979,0x785614132301),(0x8a,0x9a8979,0x785614132301),(0x8b,0xab9a8979,0x785614132301),(0x8c,0xbcab9a8979,0x785614132301),(0x9a,0x8a79,0x785614132301),(0x9b,0xab8a79,0x785614132301),(0x9c,0xbcab8a79,0x785614132301),(0xab,0xab9b8a79,0x785614132301),(0xac,0xbcab9b8a79,0x785614132301),(0xbc,0xac9b8a79,0x785614132301)] [] []
    (by decide +kernel) ⟨d26 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d22 lb,d22 lb,d22 lb,d22 lb,d22 lb,d22 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,d27 lb,trivial⟩

private theorem d15 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4514132301 :=
  node lb full 0x4514132301 0 [(0x67,0,0x674514132301),(0x68,0x78,0x674514132301),(0x69,0x8978,0x674514132301),(0x6a,0x9a8978,0x674514132301),(0x6b,0xab9a8978,0x674514132301),(0x6c,0xbcab9a8978,0x674514132301),(0x78,0x7868,0x674514132301),(0x79,0x897868,0x674514132301),(0x7a,0x9a897868,0x674514132301),(0x7b,0xab9a897868,0x674514132301),(0x7c,0xbcab9a897868,0x674514132301),(0x89,0x7968,0x674514132301),(0x8a,0x9a7968,0x674514132301),(0x8b,0xab9a7968,0x674514132301),(0x8c,0xbcab9a7968,0x674514132301),(0x9a,0x9a8a7968,0x674514132301),(0x9b,0xab9a8a7968,0x674514132301),(0x9c,0xbcab9a8a7968,0x674514132301),(0xab,0x9b8a7968,0x674514132301),(0xac,0xbc9b8a7968,0x674514132301),(0xbc,0xbcac9b8a7968,0x674514132301)] [] []
    (by decide +kernel) ⟨d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,d25 lb,trivial⟩

private theorem d14 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x7856341201 :=
  node lb full 0x7856341201 0 [(0x46,0,0x784656341201),(0x48,0x6857,0x784656341201),(0x49,0x89786756,0x896745341201),(0x4a,0x9a89786756,0x896745341201),(0x4b,0xab9a89786756,0x896745341201),(0x4c,0xbcab9a89786756,0x896745341201),(0x68,0x68574837,0x784656341201),(0x69,0x897867564736,0x896745341201),(0x6a,0x9a897867564736,0x896745341201),(0x6b,0xab9a897867564736,0x896745341201),(0x6c,0xbcab9a897867564736,0x896745341201),(0x89,0x897969584736,0x896745341201),(0x8a,0x9a897969584736,0x896745341201),(0x8b,0xab9a897969584736,0x896745341201),(0x8c,0xbcab9a897969584736,0x896745341201),(0x9a,0,0x9a7856341201),(0x9b,0xab,0x9a7856341201),(0x9c,0xbcab,0x9a7856341201),(0xab,0xab9b,0x9a7856341201),(0xac,0xbcab9b,0x9a7856341201),(0xbc,0xac9b,0x9a7856341201)] [] []
    (by decide +kernel) ⟨d23 lb,d23 lb,d21 lb,d21 lb,d21 lb,d21 lb,d23 lb,d21 lb,d21 lb,d21 lb,d21 lb,d21 lb,d21 lb,d21 lb,d21 lb,d24 lb,d24 lb,d24 lb,d24 lb,d24 lb,d24 lb,trivial⟩

private theorem d13 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x4656341201 :=
  node lb full 0x4656341201 0 [(0x47,0,0x474656341201),(0x48,0x78,0x474656341201),(0x49,0x8978,0x474656341201),(0x4a,0x9a8978,0x474656341201),(0x4b,0xab9a8978,0x474656341201),(0x4c,0xbcab9a8978,0x474656341201),(0x78,0,0x784656341201),(0x79,0x89,0x784656341201),(0x7a,0x9a89,0x784656341201),(0x7b,0xab9a89,0x784656341201),(0x7c,0xbcab9a89,0x784656341201),(0x89,0x8979,0x784656341201),(0x8a,0x9a8979,0x784656341201),(0x8b,0xab9a8979,0x784656341201),(0x8c,0xbcab9a8979,0x784656341201),(0x9a,0x8a79,0x784656341201),(0x9b,0xab8a79,0x784656341201),(0x9c,0xbcab8a79,0x784656341201),(0xab,0xab9b8a79,0x784656341201),(0xac,0xbcab9b8a79,0x784656341201),(0xbc,0xac9b8a79,0x784656341201)] [] []
    (by decide +kernel) ⟨d22 lb,d22 lb,d22 lb,d22 lb,d22 lb,d22 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,d23 lb,trivial⟩

private theorem d12 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x6745341201 :=
  node lb full 0x6745341201 0 [(0x78,0,0x786745341201),(0x79,0x89,0x786745341201),(0x7a,0x9a89,0x786745341201),(0x7b,0xab9a89,0x786745341201),(0x7c,0xbcab9a89,0x786745341201),(0x89,0,0x896745341201),(0x8a,0x9a,0x896745341201),(0x8b,0xab9a,0x896745341201),(0x8c,0xbcab9a,0x896745341201),(0x9a,0x9a8a,0x896745341201),(0x9b,0xab9a8a,0x896745341201),(0x9c,0xbcab9a8a,0x896745341201),(0xab,0x9b8a,0x896745341201),(0xac,0xbc9b8a,0x896745341201),(0xbc,0xbcac9b8a,0x896745341201)] [] []
    (by decide +kernel) ⟨d20 lb,d20 lb,d20 lb,d20 lb,d20 lb,d21 lb,d21 lb,d21 lb,d21 lb,d21 lb,d21 lb,d21 lb,d21 lb,d21 lb,d21 lb,trivial⟩

private theorem d11 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x67452301 :=
  node lb full 0x67452301 0 [(0x13,0,0x6745132301),(0x15,0x3524,0x6745132301),(0x17,0x57463524,0x6745132301),(0x18,0x786756453423,0x7856341201),(0x19,0x89786756453423,0x7856341201),(0x1a,0x9a89786756453423,0x7856341201),(0x1b,0xab9a89786756453423,0x7856341201),(0x1c,0xbcab9a89786756453423,0x7856341201),(0x35,0x35241504,0x6745132301),(0x37,0x574635241504,0x6745132301),(0x38,0x7867564534231403,0x7856341201),(0x39,0x897867564534231403,0x7856341201),(0x3a,0x9a897867564534231403,0x7856341201),(0x3b,0xab9a897867564534231403,0x7856341201),(0x3c,0xbcab9a897867564534231403,0x7856341201),(0x57,0x37261504,0x6745132301),(0x58,0x7867564636251403,0x7856341201),(0x59,0x897867564636251403,0x7856341201),(0x5a,0x9a897867564636251403,0x7856341201),(0x5b,0xab9a897867564636251403,0x7856341201),(0x5c,0xbcab9a897867564636251403,0x7856341201),(0x78,0x584736251403,0x7856341201),(0x79,0x89584736251403,0x7856341201),(0x7a,0x9a89584736251403,0x7856341201),(0x7b,0xab9a89584736251403,0x7856341201),(0x7c,0xbcab9a89584736251403,0x7856341201),(0x89,0,0x8967452301),(0x8a,0x9a,0x8967452301),(0x8b,0xab9a,0x8967452301),(0x8c,0xbcab9a,0x8967452301),(0x9a,0x9a8a,0x8967452301),(0x9b,0xab9a8a,0x8967452301),(0x9c,0xbcab9a8a,0x8967452301),(0xab,0x9b8a,0x8967452301),(0xac,0xbc9b8a,0x8967452301),(0xbc,0xbcac9b8a,0x8967452301)] [] []
    (by decide +kernel) ⟨d18 lb,d18 lb,d18 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d18 lb,d18 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d18 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d19 lb,d19 lb,d19 lb,d19 lb,d19 lb,d19 lb,d19 lb,d19 lb,d19 lb,d19 lb,trivial⟩

private theorem d10 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x45132301 :=
  node lb full 0x45132301 0 [(0x15,0,0x1545132301),(0x16,0x5645,0x5614132301),(0x17,0x675645,0x5614132301),(0x18,0x78675645,0x5614132301),(0x19,0x8978675645,0x5614132301),(0x1a,0x9a8978675645,0x5614132301),(0x1b,0xab9a8978675645,0x5614132301),(0x1c,0xbcab9a8978675645,0x5614132301),(0x56,0x564636251403,0x4656341201),(0x57,0x67564636251403,0x4656341201),(0x58,0x7867564636251403,0x4656341201),(0x59,0x897867564636251403,0x4656341201),(0x5a,0x9a897867564636251403,0x4656341201),(0x5b,0xab9a897867564636251403,0x4656341201),(0x5c,0xbcab9a897867564636251403,0x4656341201),(0x67,0,0x6745132301),(0x68,0x78,0x6745132301),(0x69,0x8978,0x6745132301),(0x6a,0x9a8978,0x6745132301),(0x6b,0xab9a8978,0x6745132301),(0x6c,0xbcab9a8978,0x6745132301),(0x78,0x7868,0x6745132301),(0x79,0x897868,0x6745132301),(0x7a,0x9a897868,0x6745132301),(0x7b,0xab9a897868,0x6745132301),(0x7c,0xbcab9a897868,0x6745132301),(0x89,0x7968,0x6745132301),(0x8a,0x9a7968,0x6745132301),(0x8b,0xab9a7968,0x6745132301),(0x8c,0xbcab9a7968,0x6745132301),(0x9a,0x9a8a7968,0x6745132301),(0x9b,0xab9a8a7968,0x6745132301),(0x9c,0xbcab9a8a7968,0x6745132301),(0xab,0x9b8a7968,0x6745132301),(0xac,0xbc9b8a7968,0x6745132301),(0xbc,0xbcac9b8a7968,0x6745132301)] [] []
    (by decide +kernel) ⟨d17 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d13 lb,d13 lb,d13 lb,d13 lb,d13 lb,d13 lb,d13 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,d18 lb,trivial⟩

private theorem d9 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x14132301 :=
  node lb full 0x14132301 0 [(0x45,0,0x4514132301),(0x46,0x56,0x4514132301),(0x47,0x6756,0x4514132301),(0x48,0x786756,0x4514132301),(0x49,0x89786756,0x4514132301),(0x4a,0x9a89786756,0x4514132301),(0x4b,0xab9a89786756,0x4514132301),(0x4c,0xbcab9a89786756,0x4514132301),(0x56,0,0x5614132301),(0x57,0x67,0x5614132301),(0x58,0x7867,0x5614132301),(0x59,0x897867,0x5614132301),(0x5a,0x9a897867,0x5614132301),(0x5b,0xab9a897867,0x5614132301),(0x5c,0xbcab9a897867,0x5614132301),(0x67,0x6757,0x5614132301),(0x68,0x786757,0x5614132301),(0x69,0x89786757,0x5614132301),(0x6a,0x9a89786757,0x5614132301),(0x6b,0xab9a89786757,0x5614132301),(0x6c,0xbcab9a89786757,0x5614132301),(0x78,0x6857,0x5614132301),(0x79,0x896857,0x5614132301),(0x7a,0x9a896857,0x5614132301),(0x7b,0xab9a896857,0x5614132301),(0x7c,0xbcab9a896857,0x5614132301),(0x89,0x89796857,0x5614132301),(0x8a,0x9a89796857,0x5614132301),(0x8b,0xab9a89796857,0x5614132301),(0x8c,0xbcab9a89796857,0x5614132301),(0x9a,0x8a796857,0x5614132301),(0x9b,0xab8a796857,0x5614132301),(0x9c,0xbcab8a796857,0x5614132301),(0xab,0xab9b8a796857,0x5614132301),(0xac,0xbcab9b8a796857,0x5614132301),(0xbc,0xac9b8a796857,0x5614132301)] [] []
    (by decide +kernel) ⟨d15 lb,d15 lb,d15 lb,d15 lb,d15 lb,d15 lb,d15 lb,d15 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,trivial⟩

private theorem d8 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x56341201 :=
  node lb full 0x56341201 0 [(0x46,0,0x4656341201),(0x47,0x6756,0x6745341201),(0x48,0x786756,0x6745341201),(0x49,0x89786756,0x6745341201),(0x4a,0x9a89786756,0x6745341201),(0x4b,0xab9a89786756,0x6745341201),(0x4c,0xbcab9a89786756,0x6745341201),(0x67,0x67564736,0x6745341201),(0x68,0x7867564736,0x6745341201),(0x69,0x897867564736,0x6745341201),(0x6a,0x9a897867564736,0x6745341201),(0x6b,0xab9a897867564736,0x6745341201),(0x6c,0xbcab9a897867564736,0x6745341201),(0x78,0,0x7856341201),(0x79,0x89,0x7856341201),(0x7a,0x9a89,0x7856341201),(0x7b,0xab9a89,0x7856341201),(0x7c,0xbcab9a89,0x7856341201),(0x89,0x8979,0x7856341201),(0x8a,0x9a8979,0x7856341201),(0x8b,0xab9a8979,0x7856341201),(0x8c,0xbcab9a8979,0x7856341201),(0x9a,0x8a79,0x7856341201),(0x9b,0xab8a79,0x7856341201),(0x9c,0xbcab8a79,0x7856341201),(0xab,0xab9b8a79,0x7856341201),(0xac,0xbcab9b8a79,0x7856341201),(0xbc,0xac9b8a79,0x7856341201)] [] []
    (by decide +kernel) ⟨d13 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,d14 lb,trivial⟩

private theorem d7 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x45341201 :=
  node lb full 0x45341201 0 [(0x67,0,0x6745341201),(0x68,0x78,0x6745341201),(0x69,0x8978,0x6745341201),(0x6a,0x9a8978,0x6745341201),(0x6b,0xab9a8978,0x6745341201),(0x6c,0xbcab9a8978,0x6745341201),(0x78,0x7868,0x6745341201),(0x79,0x897868,0x6745341201),(0x7a,0x9a897868,0x6745341201),(0x7b,0xab9a897868,0x6745341201),(0x7c,0xbcab9a897868,0x6745341201),(0x89,0x7968,0x6745341201),(0x8a,0x9a7968,0x6745341201),(0x8b,0xab9a7968,0x6745341201),(0x8c,0xbcab9a7968,0x6745341201),(0x9a,0x9a8a7968,0x6745341201),(0x9b,0xab9a8a7968,0x6745341201),(0x9c,0xbcab9a8a7968,0x6745341201),(0xab,0x9b8a7968,0x6745341201),(0xac,0xbc9b8a7968,0x6745341201),(0xbc,0xbcac9b8a7968,0x6745341201)] [] []
    (by decide +kernel) ⟨d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,d12 lb,trivial⟩

private theorem d6 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x452301 :=
  node lb full 0x452301 0 [(0x13,0,0x45132301),(0x15,0x3524,0x45132301),(0x16,0x56453423,0x56341201),(0x17,0x6756453423,0x56341201),(0x18,0x786756453423,0x56341201),(0x19,0x89786756453423,0x56341201),(0x1a,0x9a89786756453423,0x56341201),(0x1b,0xab9a89786756453423,0x56341201),(0x1c,0xbcab9a89786756453423,0x56341201),(0x35,0x35241504,0x45132301),(0x36,0x564534231403,0x56341201),(0x37,0x67564534231403,0x56341201),(0x38,0x7867564534231403,0x56341201),(0x39,0x897867564534231403,0x56341201),(0x3a,0x9a897867564534231403,0x56341201),(0x3b,0xab9a897867564534231403,0x56341201),(0x3c,0xbcab9a897867564534231403,0x56341201),(0x56,0x564636251403,0x56341201),(0x57,0x67564636251403,0x56341201),(0x58,0x7867564636251403,0x56341201),(0x59,0x897867564636251403,0x56341201),(0x5a,0x9a897867564636251403,0x56341201),(0x5b,0xab9a897867564636251403,0x56341201),(0x5c,0xbcab9a897867564636251403,0x56341201),(0x67,0,0x67452301),(0x68,0x78,0x67452301),(0x69,0x8978,0x67452301),(0x6a,0x9a8978,0x67452301),(0x6b,0xab9a8978,0x67452301),(0x6c,0xbcab9a8978,0x67452301),(0x78,0x7868,0x67452301),(0x79,0x897868,0x67452301),(0x7a,0x9a897868,0x67452301),(0x7b,0xab9a897868,0x67452301),(0x7c,0xbcab9a897868,0x67452301),(0x89,0x7968,0x67452301),(0x8a,0x9a7968,0x67452301),(0x8b,0xab9a7968,0x67452301),(0x8c,0xbcab9a7968,0x67452301),(0x9a,0x9a8a7968,0x67452301),(0x9b,0xab9a8a7968,0x67452301),(0x9c,0xbcab9a8a7968,0x67452301),(0xab,0x9b8a7968,0x67452301),(0xac,0xbc9b8a7968,0x67452301),(0xbc,0xbcac9b8a7968,0x67452301)] [] []
    (by decide +kernel) ⟨d10 lb,d10 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d10 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,d11 lb,trivial⟩

private theorem d5 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x132301 :=
  node lb full 0x132301 0 [(0x14,0,0x14132301),(0x15,0x45,0x14132301),(0x16,0x5645,0x14132301),(0x17,0x675645,0x14132301),(0x18,0x78675645,0x14132301),(0x19,0x8978675645,0x14132301),(0x1a,0x9a8978675645,0x14132301),(0x1b,0xab9a8978675645,0x14132301),(0x1c,0xbcab9a8978675645,0x14132301),(0x45,0,0x45132301),(0x46,0x56,0x45132301),(0x47,0x6756,0x45132301),(0x48,0x786756,0x45132301),(0x49,0x89786756,0x45132301),(0x4a,0x9a89786756,0x45132301),(0x4b,0xab9a89786756,0x45132301),(0x4c,0xbcab9a89786756,0x45132301),(0x56,0x5646,0x45132301),(0x57,0x675646,0x45132301),(0x58,0x78675646,0x45132301),(0x59,0x8978675646,0x45132301),(0x5a,0x9a8978675646,0x45132301),(0x5b,0xab9a8978675646,0x45132301),(0x5c,0xbcab9a8978675646,0x45132301),(0x67,0x5746,0x45132301),(0x68,0x785746,0x45132301),(0x69,0x89785746,0x45132301),(0x6a,0x9a89785746,0x45132301),(0x6b,0xab9a89785746,0x45132301),(0x6c,0xbcab9a89785746,0x45132301),(0x78,0x78685746,0x45132301),(0x79,0x8978685746,0x45132301),(0x7a,0x9a8978685746,0x45132301),(0x7b,0xab9a8978685746,0x45132301),(0x7c,0xbcab9a8978685746,0x45132301),(0x89,0x79685746,0x45132301),(0x8a,0x9a79685746,0x45132301),(0x8b,0xab9a79685746,0x45132301),(0x8c,0xbcab9a79685746,0x45132301),(0x9a,0x9a8a79685746,0x45132301),(0x9b,0xab9a8a79685746,0x45132301),(0x9c,0xbcab9a8a79685746,0x45132301),(0xab,0x9b8a79685746,0x45132301),(0xac,0xbc9b8a79685746,0x45132301),(0xbc,0xbcac9b8a79685746,0x45132301)] [] []
    (by decide +kernel) ⟨d9 lb,d9 lb,d9 lb,d9 lb,d9 lb,d9 lb,d9 lb,d9 lb,d9 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,trivial⟩

private theorem d4 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x341201 :=
  node lb full 0x341201 0 [(0x45,0,0x45341201),(0x46,0x56,0x45341201),(0x47,0x6756,0x45341201),(0x48,0x786756,0x45341201),(0x49,0x89786756,0x45341201),(0x4a,0x9a89786756,0x45341201),(0x4b,0xab9a89786756,0x45341201),(0x4c,0xbcab9a89786756,0x45341201),(0x56,0,0x56341201),(0x57,0x67,0x56341201),(0x58,0x7867,0x56341201),(0x59,0x897867,0x56341201),(0x5a,0x9a897867,0x56341201),(0x5b,0xab9a897867,0x56341201),(0x5c,0xbcab9a897867,0x56341201),(0x67,0x6757,0x56341201),(0x68,0x786757,0x56341201),(0x69,0x89786757,0x56341201),(0x6a,0x9a89786757,0x56341201),(0x6b,0xab9a89786757,0x56341201),(0x6c,0xbcab9a89786757,0x56341201),(0x78,0x6857,0x56341201),(0x79,0x896857,0x56341201),(0x7a,0x9a896857,0x56341201),(0x7b,0xab9a896857,0x56341201),(0x7c,0xbcab9a896857,0x56341201),(0x89,0x89796857,0x56341201),(0x8a,0x9a89796857,0x56341201),(0x8b,0xab9a89796857,0x56341201),(0x8c,0xbcab9a89796857,0x56341201),(0x9a,0x8a796857,0x56341201),(0x9b,0xab8a796857,0x56341201),(0x9c,0xbcab8a796857,0x56341201),(0xab,0xab9b8a796857,0x56341201),(0xac,0xbcab9b8a796857,0x56341201),(0xbc,0xac9b8a796857,0x56341201)] [] []
    (by decide +kernel) ⟨d7 lb,d7 lb,d7 lb,d7 lb,d7 lb,d7 lb,d7 lb,d7 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,trivial⟩

private theorem d3 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x2301 :=
  node lb full 0x2301 0 [(0x13,0,0x132301),(0x14,0x3423,0x341201),(0x15,0x453423,0x341201),(0x16,0x56453423,0x341201),(0x17,0x6756453423,0x341201),(0x18,0x786756453423,0x341201),(0x19,0x89786756453423,0x341201),(0x1a,0x9a89786756453423,0x341201),(0x1b,0xab9a89786756453423,0x341201),(0x1c,0xbcab9a89786756453423,0x341201),(0x34,0x34231403,0x341201),(0x35,0x4534231403,0x341201),(0x36,0x564534231403,0x341201),(0x37,0x67564534231403,0x341201),(0x38,0x7867564534231403,0x341201),(0x39,0x897867564534231403,0x341201),(0x3a,0x9a897867564534231403,0x341201),(0x3b,0xab9a897867564534231403,0x341201),(0x3c,0xbcab9a897867564534231403,0x341201),(0x45,0,0x452301),(0x46,0x56,0x452301),(0x47,0x6756,0x452301),(0x48,0x786756,0x452301),(0x49,0x89786756,0x452301),(0x4a,0x9a89786756,0x452301),(0x4b,0xab9a89786756,0x452301),(0x4c,0xbcab9a89786756,0x452301),(0x56,0x5646,0x452301),(0x57,0x675646,0x452301),(0x58,0x78675646,0x452301),(0x59,0x8978675646,0x452301),(0x5a,0x9a8978675646,0x452301),(0x5b,0xab9a8978675646,0x452301),(0x5c,0xbcab9a8978675646,0x452301),(0x67,0x5746,0x452301),(0x68,0x785746,0x452301),(0x69,0x89785746,0x452301),(0x6a,0x9a89785746,0x452301),(0x6b,0xab9a89785746,0x452301),(0x6c,0xbcab9a89785746,0x452301),(0x78,0x78685746,0x452301),(0x79,0x8978685746,0x452301),(0x7a,0x9a8978685746,0x452301),(0x7b,0xab9a8978685746,0x452301),(0x7c,0xbcab9a8978685746,0x452301),(0x89,0x79685746,0x452301),(0x8a,0x9a79685746,0x452301),(0x8b,0xab9a79685746,0x452301),(0x8c,0xbcab9a79685746,0x452301),(0x9a,0x9a8a79685746,0x452301),(0x9b,0xab9a8a79685746,0x452301),(0x9c,0xbcab9a8a79685746,0x452301),(0xab,0x9b8a79685746,0x452301),(0xac,0xbc9b8a79685746,0x452301),(0xbc,0xbcac9b8a79685746,0x452301)] [] []
    (by decide +kernel) ⟨d5 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,trivial⟩

private theorem d2 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0x1201 :=
  node lb full 0x1201 0 [(0x34,0,0x341201),(0x35,0x45,0x341201),(0x36,0x5645,0x341201),(0x37,0x675645,0x341201),(0x38,0x78675645,0x341201),(0x39,0x8978675645,0x341201),(0x3a,0x9a8978675645,0x341201),(0x3b,0xab9a8978675645,0x341201),(0x3c,0xbcab9a8978675645,0x341201),(0x45,0x4535,0x341201),(0x46,0x564535,0x341201),(0x47,0x67564535,0x341201),(0x48,0x7867564535,0x341201),(0x49,0x897867564535,0x341201),(0x4a,0x9a897867564535,0x341201),(0x4b,0xab9a897867564535,0x341201),(0x4c,0xbcab9a897867564535,0x341201),(0x56,0x4635,0x341201),(0x57,0x674635,0x341201),(0x58,0x78674635,0x341201),(0x59,0x8978674635,0x341201),(0x5a,0x9a8978674635,0x341201),(0x5b,0xab9a8978674635,0x341201),(0x5c,0xbcab9a8978674635,0x341201),(0x67,0x67574635,0x341201),(0x68,0x7867574635,0x341201),(0x69,0x897867574635,0x341201),(0x6a,0x9a897867574635,0x341201),(0x6b,0xab9a897867574635,0x341201),(0x6c,0xbcab9a897867574635,0x341201),(0x78,0x68574635,0x341201),(0x79,0x8968574635,0x341201),(0x7a,0x9a8968574635,0x341201),(0x7b,0xab9a8968574635,0x341201),(0x7c,0xbcab9a8968574635,0x341201),(0x89,0x897968574635,0x341201),(0x8a,0x9a897968574635,0x341201),(0x8b,0xab9a897968574635,0x341201),(0x8c,0xbcab9a897968574635,0x341201),(0x9a,0x8a7968574635,0x341201),(0x9b,0xab8a7968574635,0x341201),(0x9c,0xbcab8a7968574635,0x341201),(0xab,0xab9b8a7968574635,0x341201),(0xac,0xbcab9b8a7968574635,0x341201),(0xbc,0xac9b8a7968574635,0x341201)] [] []
    (by decide +kernel) ⟨d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,trivial⟩

private theorem d1 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 1 :=
  node lb full 1 0 [(0x12,0,0x1201),(0x13,0x23,0x1201),(0x14,0x3423,0x1201),(0x15,0x453423,0x1201),(0x16,0x56453423,0x1201),(0x17,0x6756453423,0x1201),(0x18,0x786756453423,0x1201),(0x19,0x89786756453423,0x1201),(0x1a,0x9a89786756453423,0x1201),(0x1b,0xab9a89786756453423,0x1201),(0x1c,0xbcab9a89786756453423,0x1201),(0x23,0,0x2301),(0x24,0x34,0x2301),(0x25,0x4534,0x2301),(0x26,0x564534,0x2301),(0x27,0x67564534,0x2301),(0x28,0x7867564534,0x2301),(0x29,0x897867564534,0x2301),(0x2a,0x9a897867564534,0x2301),(0x2b,0xab9a897867564534,0x2301),(0x2c,0xbcab9a897867564534,0x2301),(0x34,0x3424,0x2301),(0x35,0x453424,0x2301),(0x36,0x56453424,0x2301),(0x37,0x6756453424,0x2301),(0x38,0x786756453424,0x2301),(0x39,0x89786756453424,0x2301),(0x3a,0x9a89786756453424,0x2301),(0x3b,0xab9a89786756453424,0x2301),(0x3c,0xbcab9a89786756453424,0x2301),(0x45,0x3524,0x2301),(0x46,0x563524,0x2301),(0x47,0x67563524,0x2301),(0x48,0x7867563524,0x2301),(0x49,0x897867563524,0x2301),(0x4a,0x9a897867563524,0x2301),(0x4b,0xab9a897867563524,0x2301),(0x4c,0xbcab9a897867563524,0x2301),(0x56,0x56463524,0x2301),(0x57,0x6756463524,0x2301),(0x58,0x786756463524,0x2301),(0x59,0x89786756463524,0x2301),(0x5a,0x9a89786756463524,0x2301),(0x5b,0xab9a89786756463524,0x2301),(0x5c,0xbcab9a89786756463524,0x2301),(0x67,0x57463524,0x2301),(0x68,0x7857463524,0x2301),(0x69,0x897857463524,0x2301),(0x6a,0x9a897857463524,0x2301),(0x6b,0xab9a897857463524,0x2301),(0x6c,0xbcab9a897857463524,0x2301),(0x78,0x786857463524,0x2301),(0x79,0x89786857463524,0x2301),(0x7a,0x9a89786857463524,0x2301),(0x7b,0xab9a89786857463524,0x2301),(0x7c,0xbcab9a89786857463524,0x2301),(0x89,0x796857463524,0x2301),(0x8a,0x9a796857463524,0x2301),(0x8b,0xab9a796857463524,0x2301),(0x8c,0xbcab9a796857463524,0x2301),(0x9a,0x9a8a796857463524,0x2301),(0x9b,0xab9a8a796857463524,0x2301),(0x9c,0xbcab9a8a796857463524,0x2301),(0xab,0x9b8a796857463524,0x2301),(0xac,0xbc9b8a796857463524,0x2301),(0xbc,0xbcac9b8a796857463524,0x2301)] [] []
    (by decide +kernel) ⟨d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,trivial⟩

private theorem d0 (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0 :=
  node lb full 0 0 [(1,0,1),(2,0x12,1),(3,0x2312,1),(4,0x342312,1),(5,0x45342312,1),(6,0x5645342312,1),(7,0x675645342312,1),(8,0x78675645342312,1),(9,0x8978675645342312,1),(0xa,0x9a8978675645342312,1),(0xb,0xab9a8978675645342312,1),(0xc,0xbcab9a8978675645342312,1),(0x12,0x1202,1),(0x13,0x231202,1),(0x14,0x34231202,1),(0x15,0x4534231202,1),(0x16,0x564534231202,1),(0x17,0x67564534231202,1),(0x18,0x7867564534231202,1),(0x19,0x897867564534231202,1),(0x1a,0x9a897867564534231202,1),(0x1b,0xab9a897867564534231202,1),(0x1c,0xbcab9a897867564534231202,1),(0x23,0x1302,1),(0x24,0x341302,1),(0x25,0x45341302,1),(0x26,0x5645341302,1),(0x27,0x675645341302,1),(0x28,0x78675645341302,1),(0x29,0x8978675645341302,1),(0x2a,0x9a8978675645341302,1),(0x2b,0xab9a8978675645341302,1),(0x2c,0xbcab9a8978675645341302,1),(0x34,0x34241302,1),(0x35,0x4534241302,1),(0x36,0x564534241302,1),(0x37,0x67564534241302,1),(0x38,0x7867564534241302,1),(0x39,0x897867564534241302,1),(0x3a,0x9a897867564534241302,1),(0x3b,0xab9a897867564534241302,1),(0x3c,0xbcab9a897867564534241302,1),(0x45,0x35241302,1),(0x46,0x5635241302,1),(0x47,0x675635241302,1),(0x48,0x78675635241302,1),(0x49,0x8978675635241302,1),(0x4a,0x9a8978675635241302,1),(0x4b,0xab9a8978675635241302,1),(0x4c,0xbcab9a8978675635241302,1),(0x56,0x564635241302,1),(0x57,0x67564635241302,1),(0x58,0x7867564635241302,1),(0x59,0x897867564635241302,1),(0x5a,0x9a897867564635241302,1),(0x5b,0xab9a897867564635241302,1),(0x5c,0xbcab9a897867564635241302,1),(0x67,0x574635241302,1),(0x68,0x78574635241302,1),(0x69,0x8978574635241302,1),(0x6a,0x9a8978574635241302,1),(0x6b,0xab9a8978574635241302,1),(0x6c,0xbcab9a8978574635241302,1),(0x78,0x7868574635241302,1),(0x79,0x897868574635241302,1),(0x7a,0x9a897868574635241302,1),(0x7b,0xab9a897868574635241302,1),(0x7c,0xbcab9a897868574635241302,1),(0x89,0x7968574635241302,1),(0x8a,0x9a7968574635241302,1),(0x8b,0xab9a7968574635241302,1),(0x8c,0xbcab9a7968574635241302,1),(0x9a,0x9a8a7968574635241302,1),(0x9b,0xab9a8a7968574635241302,1),(0x9c,0xbcab9a8a7968574635241302,1),(0xab,0x9b8a7968574635241302,1),(0xac,0xbc9b8a7968574635241302,1),(0xbc,0xbcac9b8a7968574635241302,1)] [] []
    (by decide +kernel) ⟨d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,trivial⟩

theorem certificate (lb : PinCuts.Costs 13 6 28) : Excludes 13 6 28 0 := d0 lb
open LayerCuts

theorem lower29 (gs : Net (Fin 13)) (out : List (Fin 13)) (nd : out.Nodup)
    (len : out.length = 6) (ok : Selects gs out) : 29 ≤ gs.length :=
  PathBounds.fromBound 29 (PinCuts.m13 Order9.certificate Order11.certificate certificate) gs out nd len ok

#print axioms certificate
#print axioms lower29

end Order13
