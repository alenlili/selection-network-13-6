import GapBounds

/-! 10 wires. Prefixes at depths 11 and above. -/

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Order10
open Packed LayerCuts GapBounds

private def pairs : List Nat := [1,2,3,4,5,6,7,8,9,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x23,0x24,0x25,0x26,0x27,0x28,0x29,0x34,0x35,0x36,0x37,0x38,0x39,0x45,0x46,0x47,0x48,0x49,0x56,0x57,0x58,0x59,0x67,0x68,0x69,0x78,0x79,0x89]
private theorem full : Complete 10 pairs := by decide +kernel

private theorem d1718 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x14494837780779277846265624341201 :=
  GapBounds.node lb full 0x14494837780779277846265624341201 4 [] [] [(0x47,2,2,false,[4]),(0x49,16,16,true,[9]),(0x79,2,2,true,[9])]
    (by decide +kernel) trivial

private theorem d1717 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x572556698945044746155614132301 :=
  GapBounds.node lb full 0x572556698945044746155614132301 3 [] [] [(0x34,0,0,false,[3]),(0x35,2,2,false,[3]),(0x36,16,24,false,[4,5]),(0x37,16,24,false,[4,5]),(0x45,16,17,true,[3,6]),(0x47,0,0,false,[]),(0x48,18,19,true,[3,7]),(0x56,2,2,false,[]),(0x58,16,17,true,[3,6]),(0x67,21,24,false,[4])]
    (by decide +kernel) trivial

private theorem d1716 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x353925590558784546155614132301 :=
  GapBounds.node lb full 0x353925590558784546155614132301 3 [] [] [(0x34,16,17,true,[5]),(0x36,9,9,false,[]),(0x37,0,2,true,[8]),(0x38,9,9,false,[3]),(0x45,16,17,true,[5]),(0x47,16,17,true,[5]),(0x56,16,17,false,[4]),(0x58,16,17,false,[4]),(0x68,0,2,false,[3])]
    (by decide +kernel) trivial

private theorem d1715 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x491447243428480447264656341201 :=
  GapBounds.node lb full 0x491447243428480447264656341201 2 [] [] [(0x24,16,18,true,[9]),(0x25,16,18,true,[9]),(0x29,16,18,true,[9]),(0x45,19,24,true,[7,8]),(0x78,18,21,false,[2]),(0x79,16,18,false,[2]),(0x89,16,18,false,[2])]
    (by decide +kernel) trivial

private theorem d1714 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x685667698907792778265624341201 :=
  GapBounds.node lb full 0x685667698907792778265624341201 1 [(0x46,0x89352414,0x14494837780779277846265624341201)] [] [(0x16,16,16,true,[4]),(0x36,16,16,true,[4]),(0x47,16,16,false,[6]),(0x48,16,16,false,[6]),(0x78,16,17,true,[4,8])]
    (by decide +kernel) ⟨d1718 lb,trivial⟩

private theorem d1713 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x571669687807792778265624341201 :=
  GapBounds.node lb full 0x571669687807792778265624341201 3 [(0x46,0x4534,0x14494837780779277846265624341201),(0x47,0x674534,0x14494837780779277846265624341201),(0x49,0x8979674534,0x14494837780779277846265624341201)] [] [(0x67,16,18,true,[4,7]),(0x69,16,16,true,[4,9]),(0x79,2,2,true,[9])]
    (by decide +kernel) ⟨d1718 lb,d1718 lb,d1718 lb,trivial⟩

private theorem d1712 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x496968377807792778265624341201 :=
  GapBounds.node lb full 0x496968377807792778265624341201 1 [(0x16,0x897967,0x14494837780779277846265624341201)] [] [(0x46,16,16,false,[]),(0x47,16,17,true,[7]),(0x67,16,16,false,[6])]
    (by decide +kernel) ⟨d1718 lb,trivial⟩

private theorem d1711 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x166968377807792778265624341201 :=
  GapBounds.node lb full 0x166968377807792778265624341201 4 [(0x46,0,0x14494837780779277846265624341201),(0x49,0x897967,0x14494837780779277846265624341201)] [] [(0x67,16,18,true,[4,7]),(0x69,16,16,true,[4,9]),(0x79,2,2,true,[9])]
    (by decide +kernel) ⟨d1718 lb,d1718 lb,trivial⟩

private theorem d1710 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x144948780779277846265624341201 :=
  GapBounds.node lb full 0x144948780779277846265624341201 3 [(0x37,0,0x14494837780779277846265624341201),(0x57,0x4534,0x14494837780779277846265624341201)] [] [(0x47,0,0,false,[4]),(0x49,16,16,true,[9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1718 lb,d1718 lb,trivial⟩

private theorem d1709 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x494837780779277846265624341201 :=
  GapBounds.node lb full 0x494837780779277846265624341201 1 [(0x14,0,0x14494837780779277846265624341201),(0x45,0x342414,0x14494837780779277846265624341201),(0x47,0x342414,0x14494837780779277846265624341201)] [] [(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1718 lb,d1718 lb,d1718 lb,trivial⟩

private theorem d1708 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6979577837791778165634132301 :=
  GapBounds.node lb full 0x6979577837791778165634132301 0 [(7,0x8923,0x571669687807792778265624341201),(0x27,0x89231303,0x571669687807792778265624341201),(0x46,0x89251303,0x144948780779277846265624341201),(0x47,0x896747251303,0x144948780779277846265624341201),(0x48,0x8969251303,0x144948780779277846265624341201)] [] [(0x67,16,18,true,[4]),(0x68,16,20,true,[4,8]),(0x78,5,5,false,[])]
    (by decide +kernel) ⟨d1713 lb,d1713 lb,d1710 lb,d1710 lb,d1710 lb,trivial⟩

private theorem d1707 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x779577837791778165634132301 :=
  GapBounds.node lb full 0x779577837791778165634132301 2 [(0x46,0x683525,0x166968377807792778265624341201),(0x47,0x7867473525,0x166968377807792778265624341201),(0x48,0x463525,0x166968377807792778265624341201),(0x49,0x89463525,0x166968377807792778265624341201),(0x68,0x23,0x571669687807792778265624341201),(0x69,0x8923,0x571669687807792778265624341201)] [] [(0x67,16,16,true,[4,7]),(0x78,16,17,true,[4,8]),(0x79,0,0,false,[]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1711 lb,d1711 lb,d1711 lb,d1711 lb,d1713 lb,d1713 lb,trivial⟩

private theorem d1706 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6846363906691668785614132301 :=
  GapBounds.node lb full 0x6846363906691668785614132301 2 [(0x23,0x8969574734,0x144948780779277846265624341201),(0x35,0x672412,0x496968377807792778265624341201),(0x37,0x562412,0x496968377807792778265624341201),(0x45,0x896957473723,0x144948780779277846265624341201),(0x47,0x897967473723,0x144948780779277846265624341201)] [] [(0x34,0,1,false,[3]),(0x36,0,1,false,[]),(0x46,16,16,true,[6])]
    (by decide +kernel) ⟨d1710 lb,d1712 lb,d1712 lb,d1710 lb,d1710 lb,trivial⟩

private theorem d1705 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3858454724480447465614132301 :=
  GapBounds.node lb full 0x3858454724480447465614132301 1 [] [] [(0x15,16,18,true,[6]),(0x35,16,17,true,[5]),(0x36,16,18,false,[5]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x56,7,7,false,[]),(0x57,5,5,false,[]),(0x59,5,5,false,[5]),(0x67,16,18,false,[5]),(0x69,7,7,true,[9]),(0x79,18,19,true,[9])]
    (by decide +kernel) trivial

private theorem d1704 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1339387848044736465614132301 :=
  GapBounds.node lb full 0x1339387848044736465614132301 2 [(0x24,0x5737,0x144948780779277846265624341201),(0x34,0x897868562412,0x496968377807792778265624341201),(0x35,0x4723,0x144948780779277846265624341201),(0x37,0x4723,0x144948780779277846265624341201),(0x45,0x573724,0x144948780779277846265624341201)] [] [(0x39,2,2,false,[2]),(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1710 lb,d1712 lb,d1710 lb,d1710 lb,d1710 lb,trivial⟩

private theorem d1703 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x489395936464878155614132301 :=
  GapBounds.node lb full 0x489395936464878155614132301 2 [(0x25,0x78682312,0x496968377807792778265624341201),(0x37,0x89574523,0x144948780779277846265624341201),(0x45,0x7868342412,0x496968377807792778265624341201)] [(0x57,0x89453412,0x4837780779277846265624341201)] [(0x34,0,0,false,[3]),(0x38,16,18,false,[]),(0x48,16,18,true,[8])]
    (by decide +kernel) ⟨d1712 lb,d1710 lb,d1712 lb,trivial⟩

private theorem d1702 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x457395936464878155614132301 :=
  GapBounds.node lb full 0x457395936464878155614132301 2 [(0x38,0x453412,0x494837780779277846265624341201)] [(0x89,0x89453412,0x4837780779277846265624341201)] [(0x34,0,0,false,[3]),(0x37,5,5,false,[3]),(0x47,7,7,false,[4]),(0x48,0,0,false,[]),(0x49,7,7,true,[9]),(0x78,5,5,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1709 lb,trivial⟩

private theorem d1701 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3868066958896757155614132301 :=
  GapBounds.node lb full 0x3868066958896757155614132301 2 [] [] [(0x26,16,18,true,[4]),(0x34,16,17,true,[4]),(0x36,0,0,false,[3]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x46,16,18,true,[6]),(0x47,8,8,true,[7]),(0x49,16,18,false,[6]),(0x67,0,0,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) trivial

private theorem d1700 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3439685889376757155614132301 :=
  GapBounds.node lb full 0x3439685889376757155614132301 0 [] [] [(3,21,22,true,[8]),(6,16,18,true,[4]),(0x23,21,22,true,[8]),(0x26,16,18,true,[4]),(0x36,16,18,true,[4]),(0x38,21,22,true,[8]),(0x46,4,4,false,[4]),(0x48,16,18,false,[6]),(0x49,16,18,false,[6]),(0x69,4,4,false,[]),(0x89,4,4,false,[])]
    (by decide +kernel) trivial

private theorem d1699 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3606685889376757155614132301 :=
  GapBounds.node lb full 0x3606685889376757155614132301 2 [] [] [(0x23,18,24,true,[9]),(0x34,0,0,false,[3]),(0x38,0,0,false,[]),(0x39,0,0,false,[3]),(0x46,8,8,true,[6]),(0x48,16,18,true,[8]),(0x49,16,18,true,[9]),(0x68,16,17,true,[8]),(0x69,18,24,false,[3]),(0x89,21,22,true,[9])]
    (by decide +kernel) trivial

private theorem d1698 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5803343989376757155614132301 :=
  GapBounds.node lb full 0x5803343989376757155614132301 2 [] [(0x49,0x8967453412,0x4837780779277846265624341201)] [(0x34,0,0,false,[]),(0x36,0,0,false,[3]),(0x38,0,0,false,[3]),(0x39,0,0,false,[]),(0x46,8,8,true,[6]),(0x48,16,18,true,[8]),(0x68,21,22,true,[8]),(0x69,0,0,true,[9]),(0x89,0,0,true,[9])]
    (by decide +kernel) trivial

private theorem d1697 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6959053834376757155614132301 :=
  GapBounds.node lb full 0x6959053834376757155614132301 2 [] [] [(0x23,16,17,true,[9]),(0x25,18,21,true,[4]),(0x26,16,18,true,[4]),(0x35,16,17,true,[9]),(0x36,16,17,true,[9]),(0x39,16,17,true,[9]),(0x46,16,17,false,[3]),(0x48,5,5,true,[8]),(0x49,16,17,false,[3]),(0x68,8,8,false,[3,6]),(0x89,16,17,false,[3])]
    (by decide +kernel) trivial

private theorem d1696 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8925033834376757155614132301 :=
  GapBounds.node lb full 0x8925033834376757155614132301 3 [] [(0x49,0x89672312,0x4837780779277846265624341201)] [(0x34,0,0,false,[]),(0x35,0,0,false,[3]),(0x36,0,0,false,[3]),(0x39,0,0,false,[]),(0x45,8,8,true,[5]),(0x46,8,8,true,[6]),(0x56,2,3,false,[]),(0x59,0,0,true,[9]),(0x69,0,0,true,[9])]
    (by decide +kernel) trivial

private theorem d1695 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989244904484757155614132301 :=
  GapBounds.node lb full 0x7989244904484757155614132301 3 [] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,16,17,false,[5]),(0x38,5,5,true,[8]),(0x45,16,17,true,[3]),(0x46,18,21,true,[3,6]),(0x47,16,18,true,[3,7]),(0x48,8,8,false,[4]),(0x58,16,17,true,[3]),(0x67,8,8,true,[7]),(0x68,18,21,true,[3,8]),(0x78,8,8,false,[])]
    (by decide +kernel) trivial

private theorem d1694 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7848244904484757155614132301 :=
  GapBounds.node lb full 0x7848244904484757155614132301 3 [] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,5,5,true,[7]),(0x39,5,5,true,[9]),(0x45,18,19,true,[3]),(0x46,2,2,false,[4]),(0x47,8,8,false,[]),(0x49,2,2,false,[]),(0x67,8,8,true,[7]),(0x69,2,3,true,[9]),(0x79,16,18,true,[3,9])]
    (by decide +kernel) trivial

private theorem d1693 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7848244604484757155614132301 :=
  GapBounds.node lb full 0x7848244604484757155614132301 3 [] [] [(0x34,4,4,false,[]),(0x36,18,19,false,[5]),(0x37,5,5,true,[7]),(0x39,16,18,true,[9]),(0x45,18,19,true,[3]),(0x46,2,2,false,[]),(0x47,8,8,false,[]),(0x49,2,2,false,[4]),(0x67,2,2,true,[7]),(0x69,2,3,true,[9]),(0x79,16,18,true,[3,9])]
    (by decide +kernel) trivial

private theorem d1692 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7846674948580557155614132301 :=
  GapBounds.node lb full 0x7846674948580557155614132301 2 [] [] [(0x25,18,21,true,[3]),(0x36,18,21,false,[5]),(0x37,18,21,false,[5]),(0x39,5,5,true,[9]),(0x67,16,21,true,[3,7]),(0x69,21,22,true,[9]),(0x79,16,17,true,[3,9])]
    (by decide +kernel) trivial

private theorem d1691 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3979244958044746155614132301 :=
  GapBounds.node lb full 0x3979244958044746155614132301 3 [] [] [(0x34,16,17,false,[5]),(0x35,16,17,true,[5]),(0x36,16,17,false,[5]),(0x37,16,17,false,[5]),(0x38,4,4,true,[8]),(0x45,16,17,true,[3]),(0x46,7,7,true,[6]),(0x47,7,7,false,[4]),(0x48,21,22,true,[6,8]),(0x57,16,17,true,[3]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x78,21,22,true,[6,8])]
    (by decide +kernel) trivial

private theorem d1690 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8959482558044746155614132301 :=
  GapBounds.node lb full 0x8959482558044746155614132301 3 [] [] [(0x34,0,0,false,[3]),(0x36,16,17,false,[5]),(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x45,16,17,true,[3]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x48,0,0,false,[4]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x78,24,25,true,[8])]
    (by decide +kernel) trivial

private theorem d1689 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3859482558044746155614132301 :=
  GapBounds.node lb full 0x3859482558044746155614132301 3 [] [] [(0x34,0,0,false,[3]),(0x36,2,2,true,[6]),(0x37,16,17,false,[5]),(0x39,4,4,true,[9]),(0x45,16,17,true,[3]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,0,0,false,[4]),(0x67,7,7,false,[]),(0x69,0,0,true,[9]),(0x79,0,0,true,[9])]
    (by decide +kernel) trivial

private theorem d1688 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2556698945044746155614132301 :=
  GapBounds.node lb full 0x2556698945044746155614132301 3 [(0x57,0,0x572556698945044746155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,17,true,[5,6]),(0x36,18,24,false,[4]),(0x37,5,5,true,[7]),(0x45,18,24,true,[3]),(0x47,0,0,false,[]),(0x48,18,24,true,[3]),(0x56,2,2,false,[]),(0x67,2,2,true,[7])]
    (by decide +kernel) ⟨d1717 lb,trivial⟩

private theorem d1687 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4889375745044746155614132301 :=
  GapBounds.node lb full 0x4889375745044746155614132301 2 [] [] [(0x25,18,24,true,[9]),(0x35,16,17,true,[5]),(0x36,8,8,true,[6]),(0x38,16,17,true,[8]),(0x39,4,4,true,[9]),(0x56,0,0,false,[]),(0x58,4,4,false,[5]),(0x59,0,18,false,[5]),(0x68,7,7,true,[8]),(0x69,18,24,false,[5]),(0x89,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1686 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989572445044746155614132301 :=
  GapBounds.node lb full 0x7989572445044746155614132301 3 [] [] [(0x34,4,4,false,[]),(0x35,16,17,true,[5]),(0x36,18,24,false,[5]),(0x37,4,4,true,[7]),(0x45,4,4,false,[4]),(0x46,2,2,false,[]),(0x47,2,2,false,[4]),(0x56,0,0,false,[]),(0x57,16,24,true,[3]),(0x58,18,24,true,[3]),(0x67,2,2,true,[7])]
    (by decide +kernel) trivial

private theorem d1685 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989472445044746155614132301 :=
  GapBounds.node lb full 0x7989472445044746155614132301 3 [] [] [(0x34,2,2,false,[3]),(0x35,16,18,true,[5,6]),(0x36,16,24,false,[4]),(0x37,5,5,true,[7]),(0x45,2,2,false,[]),(0x46,2,2,false,[]),(0x47,2,2,false,[4]),(0x48,16,24,true,[3]),(0x56,0,0,false,[]),(0x57,23,24,true,[7]),(0x67,0,0,true,[7])]
    (by decide +kernel) trivial

private theorem d1684 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6989472445044746155614132301 :=
  GapBounds.node lb full 0x6989472445044746155614132301 3 [] [] [(0x34,2,2,false,[3]),(0x35,16,18,true,[5]),(0x36,4,4,true,[6]),(0x37,5,5,true,[7]),(0x45,2,2,false,[]),(0x46,16,24,true,[3]),(0x48,16,24,true,[3]),(0x56,18,24,true,[3]),(0x57,18,19,true,[3,7]),(0x67,0,0,true,[7])]
    (by decide +kernel) trivial

private theorem d1683 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7858472445044746155614132301 :=
  GapBounds.node lb full 0x7858472445044746155614132301 3 [] [] [(0x34,2,2,false,[3]),(0x36,16,17,false,[4]),(0x37,5,5,true,[7]),(0x39,16,17,false,[4]),(0x45,16,17,true,[3]),(0x46,2,2,false,[]),(0x47,2,2,false,[]),(0x49,2,2,false,[4]),(0x67,16,18,true,[3,7]),(0x69,7,7,true,[9]),(0x79,23,24,true,[9])]
    (by decide +kernel) trivial

private theorem d1682 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3858472445044746155614132301 :=
  GapBounds.node lb full 0x3858472445044746155614132301 3 [] [] [(0x34,2,2,false,[3]),(0x36,2,2,true,[6]),(0x37,5,5,true,[7]),(0x39,16,17,false,[4]),(0x45,16,17,true,[3]),(0x46,2,2,false,[]),(0x49,2,2,false,[4]),(0x67,0,0,true,[7]),(0x69,7,7,true,[9]),(0x79,18,19,false,[5])]
    (by decide +kernel) trivial

private theorem d1681 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3925590558784546155614132301 :=
  GapBounds.node lb full 0x3925590558784546155614132301 3 [(0x35,0,0x353925590558784546155614132301)] [] [(0x34,18,23,true,[8]),(0x36,2,2,true,[6]),(0x38,18,23,false,[4]),(0x45,18,23,true,[8]),(0x47,18,23,true,[8]),(0x56,16,18,true,[6]),(0x58,18,23,false,[4]),(0x68,18,23,false,[4])]
    (by decide +kernel) ⟨d1716 lb,trivial⟩

private theorem d1680 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3905597947784546155614132301 :=
  GapBounds.node lb full 0x3905597947784546155614132301 2 [] [] [(0x27,16,18,true,[6]),(0x35,20,21,true,[5,6]),(0x36,16,18,false,[7]),(0x38,16,23,true,[8]),(0x56,0,0,false,[]),(0x58,16,23,true,[8]),(0x68,16,18,false,[7])]
    (by decide +kernel) trivial

private theorem d1679 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x669683837574546155614132301 :=
  GapBounds.node lb full 0x669683837574546155614132301 2 [(0x24,0x6757,0x144948780779277846265624341201),(0x25,0x675747,0x144948780779277846265624341201),(0x34,0x675723,0x144948780779277846265624341201),(0x35,0x67574723,0x144948780779277846265624341201),(0x46,0x6757453523,0x144948780779277846265624341201),(0x56,0x67473523,0x144948780779277846265624341201)] [] [(0x49,4,4,false,[]),(0x69,0,0,false,[])]
    (by decide +kernel) ⟨d1710 lb,d1710 lb,d1710 lb,d1710 lb,d1710 lb,d1710 lb,trivial⟩

private theorem d1678 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8949255878044546155614132301 :=
  GapBounds.node lb full 0x8949255878044546155614132301 3 [] [] [(0x35,16,17,true,[5]),(0x36,18,23,false,[4]),(0x38,16,17,true,[8]),(0x45,18,23,true,[3]),(0x47,18,23,true,[3]),(0x56,2,2,false,[]),(0x58,20,21,true,[6,8]),(0x68,2,2,true,[8])]
    (by decide +kernel) trivial

private theorem d1677 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3848588957044546155614132301 :=
  GapBounds.node lb full 0x3848588957044546155614132301 2 [] [] [(0x24,16,18,true,[6]),(0x34,0,0,false,[3]),(0x36,7,7,true,[6]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,0,0,false,[4]),(0x67,7,7,false,[]),(0x69,16,18,false,[4]),(0x79,0,0,true,[9])]
    (by decide +kernel) trivial

private theorem d1676 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3748588957044546155614132301 :=
  GapBounds.node lb full 0x3748588957044546155614132301 2 [] [] [(0x24,16,18,true,[6]),(0x34,16,18,true,[6]),(0x36,7,7,false,[]),(0x38,16,17,true,[8]),(0x39,16,24,true,[9]),(0x46,0,0,false,[]),(0x49,0,0,false,[4]),(0x68,7,7,true,[8]),(0x69,16,18,false,[4]),(0x89,16,17,true,[9])]
    (by decide +kernel) trivial

private theorem d1675 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6989452557044546155614132301 :=
  GapBounds.node lb full 0x6989452557044546155614132301 3 [] [] [(0x34,0,0,false,[3]),(0x35,16,17,true,[3,5]),(0x36,4,4,true,[6]),(0x37,16,24,false,[4]),(0x46,16,24,true,[3]),(0x47,0,0,false,[]),(0x48,16,24,true,[3]),(0x56,7,7,true,[6]),(0x57,16,17,true,[3,7]),(0x67,20,21,true,[7])]
    (by decide +kernel) trivial

private theorem d1674 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3837452557044546155614132301 :=
  GapBounds.node lb full 0x3837452557044546155614132301 3 [] [] [(0x34,16,23,true,[8]),(0x48,16,23,true,[8]),(0x49,16,23,true,[8]),(0x56,7,7,true,[6]),(0x58,16,23,false,[4]),(0x59,16,17,true,[9]),(0x68,16,23,false,[4]),(0x69,7,7,true,[9]),(0x89,16,23,false,[4])]
    (by decide +kernel) trivial

private theorem d1673 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989255747044546155614132301 :=
  GapBounds.node lb full 0x7989255747044546155614132301 3 [] [] [(0x35,16,17,true,[5]),(0x36,18,24,false,[4]),(0x37,4,4,true,[7]),(0x48,18,24,true,[3]),(0x56,2,2,false,[]),(0x57,20,21,true,[6,7]),(0x67,2,2,true,[7])]
    (by decide +kernel) trivial

private theorem d1672 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6989255747044546155614132301 :=
  GapBounds.node lb full 0x6989255747044546155614132301 3 [] [] [(0x35,16,17,true,[5,7]),(0x36,4,4,true,[6]),(0x37,18,24,false,[4]),(0x46,18,24,true,[3]),(0x48,18,24,true,[3]),(0x56,20,21,true,[6,7]),(0x57,2,2,false,[]),(0x67,2,2,true,[7])]
    (by decide +kernel) trivial

private theorem d1671 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7858255747044546155614132301 :=
  GapBounds.node lb full 0x7858255747044546155614132301 3 [] [] [(0x36,16,17,false,[5]),(0x37,16,17,false,[5]),(0x39,16,17,false,[5]),(0x45,16,17,true,[3]),(0x67,16,18,true,[3,7]),(0x69,16,18,true,[3,9]),(0x79,20,21,true,[6,9])]
    (by decide +kernel) trivial

private theorem d1670 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3648572447044546155614132301 :=
  GapBounds.node lb full 0x3648572447044546155614132301 3 [] [] [(0x35,16,17,true,[7]),(0x37,2,2,true,[7]),(0x38,16,17,true,[7,8]),(0x39,16,18,true,[9]),(0x45,18,19,true,[8]),(0x58,0,18,false,[5]),(0x59,0,18,false,[5]),(0x78,18,19,false,[5]),(0x79,2,2,true,[9]),(0x89,18,19,false,[5])]
    (by decide +kernel) trivial

private theorem d1669 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x339387858473646155614132301 :=
  GapBounds.node lb full 0x339387858473646155614132301 2 [(0x24,0x5745,0x144948780779277846265624341201),(0x25,0x47,0x144948780779277846265624341201),(0x34,0x574523,0x144948780779277846265624341201),(0x35,0x4723,0x144948780779277846265624341201),(0x45,0x57453523,0x144948780779277846265624341201)] [] [(0x37,0,0,false,[3]),(0x39,0,0,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1710 lb,d1710 lb,d1710 lb,d1710 lb,d1710 lb,trivial⟩

private theorem d1668 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2559055878453646155614132301 :=
  GapBounds.node lb full 0x2559055878453646155614132301 3 [] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x38,18,23,false,[4]),(0x39,2,2,true,[9]),(0x45,18,23,true,[8]),(0x47,18,23,true,[8]),(0x49,4,4,false,[4]),(0x58,18,23,false,[4]),(0x59,2,2,false,[]),(0x89,18,23,false,[4])]
    (by decide +kernel) trivial

private theorem d1667 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3989674669066816674514132301 :=
  GapBounds.node lb full 0x3989674669066816674514132301 2 [] [] [(0x26,18,24,true,[3]),(0x35,6,6,true,[5]),(0x36,0,0,false,[3]),(0x37,18,24,false,[6]),(0x38,16,17,true,[8]),(0x56,5,5,false,[5]),(0x57,8,8,true,[7]),(0x58,16,18,true,[8]),(0x68,6,6,false,[6]),(0x78,20,21,true,[5,8])]
    (by decide +kernel) trivial

private theorem d1666 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8937674669066816674514132301 :=
  GapBounds.node lb full 0x8937674669066816674514132301 2 [] [] [(0x26,18,24,true,[9]),(0x35,8,8,true,[5]),(0x36,16,17,true,[9]),(0x38,18,22,true,[8]),(0x39,18,24,false,[6]),(0x56,5,5,false,[5]),(0x58,16,18,true,[8]),(0x59,18,24,false,[6]),(0x68,6,6,false,[6]),(0x69,5,5,false,[])]
    (by decide +kernel) trivial

private theorem d1665 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3867782669066816674514132301 :=
  GapBounds.node lb full 0x3867782669066816674514132301 3 [] [] [(0x35,6,6,true,[5]),(0x36,16,16,false,[3]),(0x37,18,19,true,[7]),(0x39,18,22,true,[9]),(0x46,16,18,true,[5]),(0x56,16,18,true,[6]),(0x57,16,18,false,[6]),(0x59,2,2,true,[9]),(0x69,16,16,false,[6]),(0x79,18,19,true,[9])]
    (by decide +kernel) trivial

private theorem d1664 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7958782669066816674514132301 :=
  GapBounds.node lb full 0x7958782669066816674514132301 3 [] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x39,16,18,false,[7]),(0x47,16,18,true,[3]),(0x56,2,2,false,[5]),(0x57,16,18,false,[5]),(0x59,2,2,true,[9]),(0x67,6,6,false,[6]),(0x69,2,2,false,[])]
    (by decide +kernel) trivial

private theorem d1663 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989672669066816674514132301 :=
  GapBounds.node lb full 0x7989672669066816674514132301 3 [] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x46,20,24,true,[5]),(0x56,2,2,false,[5]),(0x57,20,24,false,[6]),(0x58,16,18,true,[3,8]),(0x67,2,2,false,[]),(0x68,6,6,false,[6]),(0x78,18,19,true,[3])]
    (by decide +kernel) trivial

private theorem d1662 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5989672669066816674514132301 :=
  GapBounds.node lb full 0x5989672669066816674514132301 3 [] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x46,20,24,true,[5]),(0x56,20,24,true,[6]),(0x57,20,24,false,[6]),(0x58,16,18,true,[3]),(0x68,6,6,false,[6]),(0x78,18,19,true,[3,8])]
    (by decide +kernel) trivial

private theorem d1661 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3989672669066816674514132301 :=
  GapBounds.node lb full 0x3989672669066816674514132301 3 [] [] [(0x35,6,6,true,[5]),(0x36,16,17,true,[6]),(0x37,4,4,true,[7]),(0x38,16,17,true,[8]),(0x46,20,24,true,[5]),(0x56,2,2,false,[5]),(0x57,20,24,false,[6]),(0x58,16,18,true,[8]),(0x68,6,6,false,[6]),(0x78,18,19,true,[8])]
    (by decide +kernel) trivial

private theorem d1660 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2527477834480447264656341201 :=
  GapBounds.node lb full 0x2527477834480447264656341201 1 [(0x59,0x452515,0x491447243428480447264656341201)] [] [(0x14,16,19,true,[7]),(0x45,16,19,true,[7]),(0x49,16,19,true,[7]),(0x57,5,5,false,[]),(0x58,16,17,true,[8]),(0x78,16,19,false,[4]),(0x79,16,19,false,[4]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1715 lb,trivial⟩

private theorem d1659 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1227294934480447264656341201 :=
  GapBounds.node lb full 0x1227294934480447264656341201 2 [] [] [(0x24,16,21,true,[9]),(0x27,2,2,false,[]),(0x28,2,2,false,[2]),(0x29,2,2,false,[]),(0x45,16,21,true,[9]),(0x78,2,2,true,[8]),(0x79,16,21,false,[4]),(0x89,16,21,false,[4])]
    (by decide +kernel) trivial

private theorem d1658 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7978252434480447264656341201 :=
  GapBounds.node lb full 0x7978252434480447264656341201 1 [] [] [(0x17,16,19,true,[4]),(0x45,5,5,false,[]),(0x47,16,19,true,[7]),(0x48,16,19,false,[7]),(0x49,16,19,false,[7]),(0x57,16,19,true,[4]),(0x58,16,17,true,[8]),(0x59,23,24,true,[8,9]),(0x89,9,9,false,[7])]
    (by decide +kernel) trivial

private theorem d1657 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1557252434480447264656341201 :=
  GapBounds.node lb full 0x1557252434480447264656341201 4 [] [] [(0x45,16,19,true,[5]),(0x47,2,2,true,[7]),(0x48,16,17,true,[8]),(0x49,16,19,true,[9]),(0x57,2,2,false,[]),(0x58,16,17,true,[8]),(0x59,18,25,true,[9]),(0x78,2,2,true,[8]),(0x79,2,2,true,[9]),(0x89,16,17,true,[9])]
    (by decide +kernel) trivial

private theorem d1656 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1447243428480447264656341201 :=
  GapBounds.node lb full 0x1447243428480447264656341201 2 [(0x49,0,0x491447243428480447264656341201)] [] [(0x24,18,21,true,[8]),(0x25,18,21,true,[8]),(0x29,18,21,true,[8]),(0x47,2,2,false,[]),(0x48,16,17,true,[8]),(0x78,18,21,false,[2]),(0x79,2,2,true,[9]),(0x89,3,3,true,[9])]
    (by decide +kernel) ⟨d1715 lb,trivial⟩

private theorem d1655 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7889492448270447264656341201 :=
  GapBounds.node lb full 0x7889492448270447264656341201 1 [(0x14,0x57452312,0x494837780779277846265624341201),(0x17,0x2312,0x494837780779277846265624341201),(0x34,0x5745,0x494837780779277846265624341201),(0x37,0,0x494837780779277846265624341201),(0x45,0x574535,0x494837780779277846265624341201),(0x47,0x574535,0x494837780779277846265624341201),(0x57,0x35,0x494837780779277846265624341201)] [] []
    (by decide +kernel) ⟨d1709 lb,d1709 lb,d1709 lb,d1709 lb,d1709 lb,d1709 lb,d1709 lb,trivial⟩

private theorem d1654 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8914492448270447264656341201 :=
  GapBounds.node lb full 0x8914492448270447264656341201 3 [(0x78,0x57452312,0x494837780779277846265624341201)] [(0x79,0x892312,0x4837780779277846265624341201)] [(0x47,23,23,true,[7,9]),(0x48,24,25,true,[8,9]),(0x49,2,2,false,[])]
    (by decide +kernel) ⟨d1709 lb,trivial⟩

private theorem d1653 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4914482449044827264656341201 :=
  GapBounds.node lb full 0x4914482449044827264656341201 3 [(0x34,0x78685745,0x166968377807792778265624341201),(0x45,0x7868574535,0x166968377807792778265624341201),(0x78,0x2312,0x494837780779277846265624341201),(0x89,0x8947,0x144948780779277846265624341201)] [] [(0x47,2,2,false,[4]),(0x48,2,2,false,[]),(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1711 lb,d1711 lb,d1709 lb,d1710 lb,trivial⟩

private theorem d1652 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3667698907792778244656341201 :=
  GapBounds.node lb full 0x3667698907792778244656341201 1 [(0x48,0x8979675747342414,0x144948780779277846265624341201)] [(0x47,0x8967,0x4837780779277846265624341201),(0x68,0x796859482313,0x3837452557044546155614132301)] [(0x67,3,3,false,[]),(0x78,2,2,false,[1])]
    (by decide +kernel) ⟨d1710 lb,trivial⟩

private theorem d1651 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1667698907792778244656341201 :=
  GapBounds.node lb full 0x1667698907792778244656341201 3 [(0x48,0x89796747,0x144948780779277846265624341201)] [(0x47,0x89672312,0x4837780779277846265624341201)] [(0x67,16,16,true,[4,7]),(0x68,16,18,true,[4,8]),(0x78,2,2,false,[])]
    (by decide +kernel) ⟨d1710 lb,trivial⟩

private theorem d1650 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4969687807792778244656341201 :=
  GapBounds.node lb full 0x4969687807792778244656341201 1 [(0x16,0x8969,0x144948780779277846265624341201),(0x37,0,0x496968377807792778265624341201),(0x57,0x4534,0x496968377807792778265624341201)] [] [(0x46,16,16,false,[]),(0x47,16,17,true,[7]),(0x67,16,16,false,[6])]
    (by decide +kernel) ⟨d1710 lb,d1712 lb,d1712 lb,trivial⟩

private theorem d1649 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1669687807792778244656341201 :=
  GapBounds.node lb full 0x1669687807792778244656341201 3 [(0x37,0,0x166968377807792778265624341201),(0x46,0,0x144948780779277846265624341201),(0x49,0x8969,0x144948780779277846265624341201),(0x57,0x35,0x166968377807792778265624341201)] [] [(0x67,16,18,true,[4,7]),(0x69,16,16,true,[4,9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1711 lb,d1710 lb,d1710 lb,d1711 lb,trivial⟩

private theorem d1648 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5667698907792778265624341201 :=
  GapBounds.node lb full 0x5667698907792778265624341201 1 [(0x46,0x683514,0x496968377807792778265624341201),(0x48,0x3514,0x496968377807792778265624341201),(0x68,0,0x685667698907792778265624341201)] [(0x47,0x89674534,0x4837780779277846265624341201)] [(0x67,5,5,false,[]),(0x78,16,17,true,[4,8])]
    (by decide +kernel) ⟨d1712 lb,d1712 lb,d1714 lb,trivial⟩

private theorem d1647 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4867698907792778265624341201 :=
  GapBounds.node lb full 0x4867698907792778265624341201 1 [(0x16,0x56342312,0x496968377807792778265624341201),(0x36,0x5614,0x496968377807792778265624341201),(0x45,0x897967574535,0x494837780779277846265624341201),(0x46,0x453514,0x496968377807792778265624341201),(0x56,0x3514,0x496968377807792778265624341201)] [] [(0x47,16,17,true,[7])]
    (by decide +kernel) ⟨d1712 lb,d1712 lb,d1709 lb,d1712 lb,d1712 lb,trivial⟩

private theorem d1646 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1667698907792778265624341201 :=
  GapBounds.node lb full 0x1667698907792778265624341201 3 [(0x48,0x56342312,0x496968377807792778265624341201)] [(0x47,0x89672312,0x4837780779277846265624341201)] [(0x67,16,16,true,[4,7]),(0x68,16,18,true,[4,8]),(0x78,16,17,true,[4,8])]
    (by decide +kernel) ⟨d1712 lb,trivial⟩

private theorem d1645 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4969687807792778265624341201 :=
  GapBounds.node lb full 0x4969687807792778265624341201 1 [(0x16,0x8969,0x144948780779277846265624341201),(0x36,0x674514,0x496968377807792778265624341201),(0x37,0,0x496968377807792778265624341201),(0x57,0x897967352313,0x144948780779277846265624341201)] [] [(0x46,16,16,false,[]),(0x47,16,17,true,[7]),(0x67,16,16,false,[6])]
    (by decide +kernel) ⟨d1710 lb,d1712 lb,d1712 lb,d1710 lb,trivial⟩

private theorem d1644 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3669687807792778265624341201 :=
  GapBounds.node lb full 0x3669687807792778265624341201 1 [(0x46,0x342414,0x144948780779277846265624341201),(0x49,0x674514,0x496968377807792778265624341201),(0x57,0x2313,0x571669687807792778265624341201)] [] [(0x67,7,7,false,[6]),(0x69,3,3,false,[]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1710 lb,d1712 lb,d1713 lb,trivial⟩

private theorem d1643 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1669687807792778265624341201 :=
  GapBounds.node lb full 0x1669687807792778265624341201 3 [(0x37,0,0x166968377807792778265624341201),(0x46,0,0x144948780779277846265624341201),(0x49,0x8969,0x144948780779277846265624341201),(0x57,0,0x571669687807792778265624341201)] [] [(0x67,16,18,true,[4,7]),(0x69,16,16,true,[4,9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1711 lb,d1710 lb,d1710 lb,d1713 lb,trivial⟩

private theorem d1642 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6768577807792778265624341201 :=
  GapBounds.node lb full 0x6768577807792778265624341201 1 [] [] [(0x16,18,19,true,[4]),(0x36,18,19,true,[4]),(0x46,18,19,false,[4]),(0x47,18,19,false,[6]),(0x49,18,19,false,[6]),(0x69,18,19,false,[6]),(0x79,16,17,true,[4,9])]
    (by decide +kernel) trivial

private theorem d1641 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6968377807792778265624341201 :=
  GapBounds.node lb full 0x6968377807792778265624341201 1 [(0x16,0,0x166968377807792778265624341201),(0x46,0,0x494837780779277846265624341201),(0x49,0,0x496968377807792778265624341201)] [] [(0x67,7,7,false,[6]),(0x79,16,17,true,[4,9])]
    (by decide +kernel) ⟨d1711 lb,d1709 lb,d1712 lb,trivial⟩

private theorem d1640 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6768377807792778265624341201 :=
  GapBounds.node lb full 0x6768377807792778265624341201 1 [] [] [(0x16,18,21,true,[4]),(0x47,18,21,false,[6]),(0x49,18,21,false,[6]),(0x56,18,21,true,[4]),(0x69,7,7,false,[6]),(0x79,16,17,true,[4,9])]
    (by decide +kernel) trivial

private theorem d1639 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4948780779277846265624341201 :=
  GapBounds.node lb full 0x4948780779277846265624341201 1 [(0x14,0,0x144948780779277846265624341201),(0x34,0x342414,0x144948780779277846265624341201),(0x37,0,0x494837780779277846265624341201),(0x45,0x2414,0x144948780779277846265624341201),(0x47,0x2414,0x144948780779277846265624341201),(0x57,0x35,0x494837780779277846265624341201)] [] [(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1710 lb,d1710 lb,d1709 lb,d1710 lb,d1710 lb,d1709 lb,trivial⟩

private theorem d1638 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4837780779277846265624341201 :=
  GapBounds.node lb full 0x4837780779277846265624341201 1 [(0x49,0,0x494837780779277846265624341201)] [] [(0x47,18,21,false,[4]),(0x79,18,21,false,[])]
    (by decide +kernel) ⟨d1709 lb,trivial⟩

private theorem d1637 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x34353905598917576745132301 :=
  GapBounds.node lb full 0x34353905598917576745132301 1 [] [] [(0x14,4,4,false,[1]),(0x15,0,17,true,[5,7]),(0x18,8,8,true,[7]),(0x45,4,4,false,[]),(0x57,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1636 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x13353905598917576745132301 :=
  GapBounds.node lb full 0x13353905598917576745132301 2 [] [] [(0x35,0,17,true,[5,7]),(0x57,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1635 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x13355989370115576745132301 :=
  GapBounds.node lb full 0x13355989370115576745132301 2 [] [(0x59,0x78341402,0x694549482778265624341201)] [(0x35,0,0,false,[]),(0x39,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1634 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x13353989370115576745132301 :=
  GapBounds.node lb full 0x13353989370115576745132301 2 [] [(0x59,0x78341402,0x694549482778265624341201)] [(0x35,0,0,false,[]),(0x39,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1633 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4477939891417673545132301 :=
  GapBounds.node lb full 0x4477939891417673545132301 2 [] [] [(0x34,0,0,false,[3]),(0x36,6,6,true,[5]),(0x37,16,18,true,[5]),(0x47,0,0,false,[]),(0x57,6,6,false,[6])]
    (by decide +kernel) trivial

private theorem d1632 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3377989481417673545132301 :=
  GapBounds.node lb full 0x3377989481417673545132301 2 [] [] [(0x24,8,8,true,[5]),(0x34,8,8,true,[5]),(0x37,16,16,true,[5,7]),(0x46,6,6,true,[5]),(0x57,6,6,false,[6])]
    (by decide +kernel) trivial

private theorem d1631 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6696849141878363545132301 :=
  GapBounds.node lb full 0x6696849141878363545132301 2 [] [] [(0x24,9,9,true,[5]),(0x34,6,6,true,[5]),(0x37,6,6,true,[5]),(0x46,9,9,true,[5]),(0x47,7,7,true,[5]),(0x56,6,6,false,[3]),(0x59,6,6,false,[3]),(0x69,16,16,true,[5,9])]
    (by decide +kernel) trivial

private theorem d1630 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69687837791778165634132301 :=
  GapBounds.node lb full 0x69687837791778165634132301 0 [(6,0x89796958493428,0x8937674669066816674514132301),(0x26,0x897969584934281808,0x8937674669066816674514132301),(0x46,0x89786856462301,0x4867698907792778265624341201),(0x49,0x6735251303,0x4969687807792778244656341201),(0x57,0x792301,0x6768577807792778265624341201)] [] [(0x67,7,7,false,[6]),(0x79,4,4,false,[])]
    (by decide +kernel) ⟨d1666 lb,d1666 lb,d1647 lb,d1650 lb,d1642 lb,trivial⟩

private theorem d1629 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79577837791778165634132301 :=
  GapBounds.node lb full 0x79577837791778165634132301 0 [(7,0,0x779577837791778165634132301),(0x27,0x1202,0x779577837791778165634132301),(0x46,0x7848251303,0x4914482449044827264656341201),(0x47,0x7868251303,0x4914482449044827264656341201),(0x48,0x6847251303,0x4914482449044827264656341201),(0x49,0x8946251303,0x1669687807792778244656341201),(0x68,0x79692301,0x6768577807792778265624341201),(0x69,0,0x6979577837791778165634132301)] [] [(0x67,16,18,true,[4,7]),(0x78,5,5,false,[]),(0x89,16,20,true,[4,9])]
    (by decide +kernel) ⟨d1707 lb,d1707 lb,d1653 lb,d1653 lb,d1653 lb,d1649 lb,d1642 lb,d1708 lb,trivial⟩

private theorem d1628 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3361639494868785614132301 :=
  GapBounds.node lb full 0x3361639494868785614132301 2 [(0x24,0x8978675645352512,0x5667698907792778265624341201),(0x34,0x89786756453512,0x5667698907792778265624341201)] [] [(0x36,16,16,true,[6,9]),(0x69,5,5,false,[5])]
    (by decide +kernel) ⟨d1648 lb,d1648 lb,trivial⟩

private theorem d1627 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x36163904494868785614132301 :=
  GapBounds.node lb full 0x36163904494868785614132301 2 [(0x23,0x8978675645352512,0x5667698907792778265624341201),(0x34,0x89786756453512,0x5667698907792778265624341201)] [] [(0x35,5,5,true,[9]),(0x37,7,7,true,[9]),(0x46,16,16,true,[6,9]),(0x69,5,5,false,[5])]
    (by decide +kernel) ⟨d1648 lb,d1648 lb,trivial⟩

private theorem d1626 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x46363906691668785614132301 :=
  GapBounds.node lb full 0x46363906691668785614132301 2 [(0x23,0x89796746392512,0x6768577807792778265624341201),(0x35,0x896957462512,0x6968377807792778265624341201),(0x37,0x8969462512,0x6968377807792778265624341201),(0x45,0x8979675946362512,0x6768377807792778265624341201),(0x47,0x89796746362512,0x6768377807792778265624341201),(0x48,0x896957473412,0x7889492448270447264656341201),(0x68,0,0x6846363906691668785614132301)] [] [(0x34,0,1,false,[3]),(0x38,0,1,false,[])]
    (by decide +kernel) ⟨d1642 lb,d1641 lb,d1641 lb,d1640 lb,d1640 lb,d1655 lb,d1706 lb,trivial⟩

private theorem d1625 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x35373917798947465614132301 :=
  GapBounds.node lb full 0x35373917798947465614132301 0 [] [] [(4,16,24,true,[7]),(0x24,16,24,true,[7]),(0x48,16,24,true,[7]),(0x56,7,7,false,[4]),(0x57,5,5,false,[]),(0x67,16,24,false,[4])]
    (by decide +kernel) trivial

private theorem d1624 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x26676989480447465614132301 :=
  GapBounds.node lb full 0x26676989480447465614132301 1 [(0x45,0x67362414,0x2556698945044746155614132301)] [] [(0x14,21,24,true,[7]),(0x15,21,24,true,[7]),(0x18,21,24,true,[7]),(0x36,16,17,true,[6]),(0x37,21,24,false,[1]),(0x67,0,0,true,[7])]
    (by decide +kernel) ⟨d1688 lb,trivial⟩

private theorem d1623 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x35383979480447465614132301 :=
  GapBounds.node lb full 0x35383979480447465614132301 1 [(0x15,0x896857,0x1227294934480447264656341201),(0x17,0x7867573525,0x2556698945044746155614132301)] [] [(0x14,18,23,true,[8]),(0x24,18,23,true,[8]),(0x47,18,23,true,[8]),(0x56,7,7,true,[6]),(0x58,5,5,false,[]),(0x68,18,23,false,[4])]
    (by decide +kernel) ⟨d1659 lb,d1688 lb,trivial⟩

private theorem d1622 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x17383979480447465614132301 :=
  GapBounds.node lb full 0x17383979480447465614132301 2 [(0x35,0x7867573525,0x2556698945044746155614132301)] [] [(0x24,18,23,true,[8]),(0x36,7,7,true,[6]),(0x37,7,7,false,[3]),(0x45,18,23,true,[8]),(0x47,18,23,true,[8]),(0x67,7,7,false,[]),(0x68,18,23,false,[4]),(0x78,16,17,true,[8])]
    (by decide +kernel) ⟨d1688 lb,trivial⟩

private theorem d1621 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x13383979480447465614132301 :=
  GapBounds.node lb full 0x13383979480447465614132301 2 [(0x35,0x896857,0x1227294934480447264656341201)] [] [(0x24,18,23,true,[8]),(0x36,7,7,true,[6]),(0x38,2,2,false,[2]),(0x45,18,23,true,[8]),(0x47,18,23,true,[8]),(0x68,18,23,false,[4])]
    (by decide +kernel) ⟨d1659 lb,trivial⟩

private theorem d1620 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79577845480447465614132301 :=
  GapBounds.node lb full 0x79577845480447465614132301 1 [] [] [(0x15,16,18,true,[3,6]),(0x17,16,18,true,[3,6]),(0x25,16,18,true,[3,6]),(0x27,16,18,true,[3,6]),(0x35,0,0,false,[3]),(0x36,16,18,false,[5,7]),(0x38,16,18,false,[5,7]),(0x39,16,18,false,[5,7]),(0x56,0,0,false,[]),(0x57,16,18,true,[3,6]),(0x68,16,18,false,[5,7]),(0x69,16,18,false,[5,7]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) trivial

private theorem d1619 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79387824480447465614132301 :=
  GapBounds.node lb full 0x79387824480447465614132301 1 [(0x15,0x79695945392312,0x6768377807792778265624341201)] [] [(0x17,16,18,true,[6]),(0x34,16,17,true,[4]),(0x36,16,18,false,[7]),(0x39,2,2,true,[9]),(0x46,7,7,true,[6]),(0x47,16,18,true,[6]),(0x49,18,25,true,[9]),(0x57,16,18,true,[6]),(0x69,16,18,false,[7])]
    (by decide +kernel) ⟨d1640 lb,trivial⟩

private theorem d1618 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89784924480447465614132301 :=
  GapBounds.node lb full 0x89784924480447465614132301 1 [(0x15,0x895746372312,0x6768377807792778265624341201),(0x17,0x895746372312,0x6768377807792778265624341201),(0x18,0x895746372312,0x6768377807792778265624341201)] [] [(0x14,20,21,true,[6]),(0x36,20,21,false,[4]),(0x37,16,17,true,[7]),(0x38,16,17,true,[8]),(0x45,20,21,true,[6]),(0x47,20,21,true,[6]),(0x67,7,7,false,[]),(0x68,20,21,false,[4]),(0x78,18,19,true,[3])]
    (by decide +kernel) ⟨d1640 lb,d1640 lb,d1640 lb,trivial⟩

private theorem d1617 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x58454724480447465614132301 :=
  GapBounds.node lb full 0x58454724480447465614132301 1 [(0x36,0x89796956352414,0x3989672669066816674514132301),(0x38,0,0x3858454724480447465614132301),(0x67,0x897956352414,0x3989672669066816674514132301),(0x68,0x896756372616,0x3989674669066816674514132301)] [] [(0x15,16,18,true,[3,6]),(0x35,16,17,true,[5,8]),(0x37,5,5,true,[7]),(0x39,16,17,true,[8,9]),(0x56,7,7,false,[]),(0x57,5,5,false,[]),(0x59,5,5,false,[5]),(0x69,7,7,true,[9]),(0x78,16,17,true,[3,8]),(0x79,18,19,true,[3,9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1661 lb,d1705 lb,d1661 lb,d1667 lb,trivial⟩

private theorem d1616 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39387848044736465614132301 :=
  GapBounds.node lb full 0x39387848044736465614132301 1 [(0x13,0,0x1339387848044736465614132301),(0x14,0x8978683612,0x4867698907792778265624341201),(0x15,0x47342312,0x4948780779277846265624341201),(0x17,0x47342312,0x4948780779277846265624341201),(0x23,0x2313,0x1339387848044736465614132301),(0x24,0x57473417,0x4948780779277846265624341201),(0x34,0x13,0x1339387848044736465614132301),(0x35,0x13,0x1339387848044736465614132301),(0x37,0x13,0x1339387848044736465614132301),(0x45,0x5747342717,0x4948780779277846265624341201)] [] [(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1704 lb,d1647 lb,d1639 lb,d1639 lb,d1704 lb,d1639 lb,d1704 lb,d1704 lb,d1704 lb,d1639 lb,trivial⟩

private theorem d1615 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x36566945494878155614132301 :=
  GapBounds.node lb full 0x36566945494878155614132301 0 [(0x37,0x45251303,0x4914482449044827264656341201)] [] [(5,16,18,true,[8]),(0x25,16,18,true,[8]),(0x35,5,5,false,[3]),(0x38,16,18,false,[5]),(0x39,4,4,false,[]),(0x57,16,18,true,[8]),(0x58,5,5,false,[]),(0x89,16,18,false,[5])]
    (by decide +kernel) ⟨d1653 lb,trivial⟩

private theorem d1614 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89395936464878155614132301 :=
  GapBounds.node lb full 0x89395936464878155614132301 0 [(4,0,0x489395936464878155614132301),(5,0x4537,0x489395936464878155614132301),(0x24,0x1202,0x489395936464878155614132301),(0x25,0x45371202,0x489395936464878155614132301),(0x37,0x89231202,0x339387858473646155614132301),(0x45,0x78685745251303,0x4969687807792778244656341201)] [(0x34,0x6857453412,0x69454979482778265624341201),(0x57,0x68574712,0x69454979482778265624341201)] [(0x38,16,18,false,[]),(0x48,4,4,false,[])]
    (by decide +kernel) ⟨d1703 lb,d1703 lb,d1703 lb,d1703 lb,d1669 lb,d1650 lb,trivial⟩

private theorem d1613 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x57395936464878155614132301 :=
  GapBounds.node lb full 0x57395936464878155614132301 0 [(4,0,0x457395936464878155614132301),(0x24,0x1202,0x457395936464878155614132301),(0x34,0x796948251303,0x1667698907792778244656341201),(0x38,0x4734251303,0x4948780779277846265624341201)] [(0x89,0x68574712,0x69454979482778265624341201)] [(0x37,5,5,false,[3]),(0x47,4,4,false,[4]),(0x49,4,4,false,[]),(0x78,5,5,false,[]),(0x79,7,7,false,[])]
    (by decide +kernel) ⟨d1702 lb,d1702 lb,d1651 lb,d1639 lb,trivial⟩

private theorem d1612 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48460447798957155614132301 :=
  GapBounds.node lb full 0x48460447798957155614132301 2 [(0x36,0x78574737,0x1227294934480447264656341201),(0x37,0x7868574737,0x1227294934480447264656341201),(0x39,0x8979573423,0x1669687807792778244656341201),(0x69,0x8979573423,0x1669687807792778265624341201),(0x79,0x8979573423,0x1669687807792778265624341201)] [] [(0x25,18,24,true,[3,9]),(0x38,5,5,true,[8]),(0x58,18,24,true,[3,9]),(0x67,8,8,true,[7]),(0x68,8,8,false,[]),(0x78,16,18,true,[3,8]),(0x89,0,0,false,[])]
    (by decide +kernel) ⟨d1659 lb,d1659 lb,d1649 lb,d1643 lb,d1643 lb,trivial⟩

private theorem d1611 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x36460447798957155614132301 :=
  GapBounds.node lb full 0x36460447798957155614132301 2 [(0x24,0x897945,0x2559055878453646155614132301),(0x25,0x79684736,0x1669687807792778265624341201),(0x45,0x796857453625,0x1669687807792778265624341201),(0x48,0x78574737,0x1227294934480447264656341201),(0x58,0x7968473625,0x1669687807792778265624341201)] [] [(0x34,0,0,false,[3]),(0x37,16,18,true,[7]),(0x39,18,24,false,[4,5]),(0x47,0,0,false,[]),(0x49,0,0,false,[]),(0x79,18,24,false,[4,5])]
    (by decide +kernel) ⟨d1668 lb,d1643 lb,d1643 lb,d1659 lb,d1643 lb,trivial⟩

private theorem d1610 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x24460447798957155614132301 :=
  GapBounds.node lb full 0x24460447798957155614132301 3 [(0x36,0x897945,0x2559055878453646155614132301),(0x37,0x89796945,0x2559055878453646155614132301),(0x39,0x89795734,0x1669687807792778244656341201),(0x49,0x89795734,0x1669687807792778244656341201),(0x69,0x89795734,0x1669687807792778244656341201),(0x79,0x89795734,0x1669687807792778244656341201)] [] [(0x34,4,4,false,[]),(0x45,18,24,true,[3,9]),(0x46,2,2,false,[]),(0x47,16,18,true,[3,7]),(0x58,18,24,true,[3,9]),(0x67,2,2,true,[7])]
    (by decide +kernel) ⟨d1668 lb,d1668 lb,d1649 lb,d1649 lb,d1649 lb,d1649 lb,trivial⟩

private theorem d1609 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x34044739798957155614132301 :=
  GapBounds.node lb full 0x34044739798957155614132301 2 [(0x23,0x897957,0x1669687807792778244656341201)] [] [(0x25,16,24,true,[4]),(0x35,16,24,true,[4]),(0x36,0,0,false,[3]),(0x37,0,0,false,[]),(0x46,16,24,false,[5]),(0x47,16,24,false,[5]),(0x58,16,24,true,[4]),(0x67,16,18,true,[7])]
    (by decide +kernel) ⟨d1649 lb,trivial⟩

private theorem d1608 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x37470446698957155614132301 :=
  GapBounds.node lb full 0x37470446698957155614132301 2 [(0x24,0x897869574536,0x1669687807792778265624341201),(0x25,0x8978694736,0x1669687807792778265624341201),(0x45,0x89786957453625,0x1669687807792778265624341201),(0x48,0x786957463623,0x1669687807792778244656341201),(0x58,0x89786956473623,0x1669687807792778244656341201)] [] [(0x34,0,0,false,[3]),(0x36,16,18,true,[6]),(0x39,18,24,false,[4,5]),(0x46,0,0,false,[]),(0x49,0,0,false,[]),(0x69,18,24,false,[4,5])]
    (by decide +kernel) ⟨d1643 lb,d1643 lb,d1643 lb,d1649 lb,d1649 lb,trivial⟩

private theorem d1607 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x47044639698957155614132301 :=
  GapBounds.node lb full 0x47044639698957155614132301 2 [(0x24,0x7967584838,0x4914482449044827264656341201),(0x25,0x79675838,0x4914482449044827264656341201),(0x45,0x796758483823,0x4914482449044827264656341201),(0x48,0x796758483823,0x4914482449044827264656341201),(0x58,0x7967583823,0x4914482449044827264656341201)] [] [(0x34,0,0,false,[3]),(0x36,18,24,false,[4,5]),(0x37,18,24,false,[4,5]),(0x46,0,0,false,[]),(0x67,16,18,true,[7])]
    (by decide +kernel) ⟨d1653 lb,d1653 lb,d1653 lb,d1653 lb,d1653 lb,trivial⟩

private theorem d1606 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4463739698957155614132301 :=
  GapBounds.node lb full 0x4463739698957155614132301 2 [] [] [(0x25,16,24,true,[7]),(0x34,0,0,false,[3]),(0x36,16,18,true,[6]),(0x45,16,24,true,[7]),(0x46,0,0,false,[]),(0x47,16,24,false,[5]),(0x58,16,24,true,[7]),(0x67,16,24,false,[5])]
    (by decide +kernel) trivial

private theorem d1605 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3343739698957155614132301 :=
  GapBounds.node lb full 0x3343739698957155614132301 2 [] [] [(0x25,16,24,true,[7]),(0x34,0,0,false,[]),(0x35,16,24,true,[7]),(0x36,0,0,false,[3]),(0x37,0,0,false,[]),(0x46,16,18,true,[6]),(0x47,16,24,false,[5]),(0x58,16,24,true,[7]),(0x67,0,0,true,[7])]
    (by decide +kernel) trivial

private theorem d1604 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x67077879588957155614132301 :=
  GapBounds.node lb full 0x67077879588957155614132301 2 [(0x37,0x8978675946392512,0x3669687807792778265624341201),(0x38,0x49352512,0x6768377807792778265624341201),(0x39,0x45,0x3989674669066816674514132301),(0x49,0x89453412,0x6768377807792778265624341201),(0x79,0x89695949,0x7846674948580557155614132301)] [] [(0x26,18,24,true,[3,9]),(0x34,4,4,false,[]),(0x36,0,0,false,[3]),(0x46,0,0,false,[4]),(0x47,16,17,true,[3,7]),(0x48,16,18,true,[3,8]),(0x68,0,0,false,[]),(0x69,0,0,false,[]),(0x78,16,17,true,[3,8])]
    (by decide +kernel) ⟨d1644 lb,d1640 lb,d1667 lb,d1640 lb,d1692 lb,trivial⟩

private theorem d1603 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x38487958896757155614132301 :=
  GapBounds.node lb full 0x38487958896757155614132301 0 [] [] [(4,0,0,true,[9]),(0x24,2,2,true,[9]),(0x34,4,4,false,[]),(0x36,16,18,true,[6]),(0x37,16,18,true,[7]),(0x39,0,0,false,[0]),(0x46,4,4,false,[4]),(0x47,4,4,false,[4]),(0x67,21,22,true,[7,9])]
    (by decide +kernel) trivial

private theorem d1602 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x78486958896757155614132301 :=
  GapBounds.node lb full 0x78486958896757155614132301 0 [(4,0x79453412,0x6768377807792778265624341201),(0x24,0x79453401,0x6768377807792778265624341201)] [] [(6,16,18,true,[3]),(0x26,16,18,true,[3]),(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,16,18,false,[6]),(0x39,16,18,false,[6]),(0x46,16,18,true,[3]),(0x47,4,4,false,[4]),(0x49,4,4,false,[]),(0x67,16,18,false,[6]),(0x79,21,22,true,[9])]
    (by decide +kernel) ⟨d1640 lb,d1640 lb,trivial⟩

private theorem d1601 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x68066958896757155614132301 :=
  GapBounds.node lb full 0x68066958896757155614132301 2 [(0x37,0x796757473724,0x3979244958044746155614132301),(0x38,0,0x3868066958896757155614132301),(0x39,0x78584628,0x6989472445044746155614132301),(0x49,0x8979453412,0x6768377807792778265624341201)] [] [(0x26,16,18,true,[3,4]),(0x34,4,4,false,[]),(0x36,0,0,false,[3]),(0x46,16,18,true,[3,6]),(0x47,8,8,true,[7]),(0x48,16,17,true,[3,8]),(0x67,0,0,false,[]),(0x78,16,17,true,[3,8]),(0x79,0,0,true,[9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1691 lb,d1701 lb,d1684 lb,d1640 lb,trivial⟩

private theorem d1600 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39685889376757155614132301 :=
  GapBounds.node lb full 0x39685889376757155614132301 0 [(0x34,0,0x3439685889376757155614132301)] [] [(6,16,24,true,[9]),(0x26,16,24,true,[9]),(0x36,16,24,true,[9]),(0x38,21,22,true,[8]),(0x46,4,4,false,[4]),(0x48,21,22,true,[8]),(0x49,16,24,false,[6]),(0x69,4,4,false,[]),(0x89,4,4,false,[])]
    (by decide +kernel) ⟨d1700 lb,trivial⟩

private theorem d1599 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6685889376757155614132301 :=
  GapBounds.node lb full 0x6685889376757155614132301 2 [(0x36,0,0x3606685889376757155614132301)] [] [(0x34,16,18,true,[4]),(0x38,21,22,true,[8]),(0x39,16,24,true,[9]),(0x46,16,18,true,[6]),(0x48,16,18,true,[8]),(0x49,16,18,true,[9]),(0x68,0,0,false,[]),(0x69,16,24,true,[9]),(0x89,21,22,true,[9])]
    (by decide +kernel) ⟨d1699 lb,trivial⟩

private theorem d1598 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3343989376757155614132301 :=
  GapBounds.node lb full 0x3343989376757155614132301 2 [(0x25,0x79584735,0x1667698907792778265624341201),(0x35,0x7958473525,0x1667698907792778265624341201),(0x58,0,0x5803343989376757155614132301)] [(0x49,0x785745341402,0x69454979482778265624341201)] [(0x34,0,0,false,[]),(0x36,0,0,false,[3]),(0x39,0,0,false,[]),(0x46,16,18,true,[6]),(0x69,0,0,true,[9])]
    (by decide +kernel) ⟨d1646 lb,d1646 lb,d1698 lb,trivial⟩

private theorem d1597 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69593538376757155614132301 :=
  GapBounds.node lb full 0x69593538376757155614132301 0 [(5,0x795834,0x3989674669066816674514132301),(6,0x796856453424,0x5989672669066816674514132301),(0x25,0x7958341202,0x3989674669066816674514132301),(0x26,0x7968564534241404,0x5989672669066816674514132301),(0x45,0x78685845251303,0x4914482449044827264656341201)] [] [(0x46,4,4,false,[4]),(0x48,5,5,true,[8]),(0x49,16,18,false,[5,6]),(0x68,16,18,false,[5,6]),(0x89,16,21,true,[9])]
    (by decide +kernel) ⟨d1667 lb,d1662 lb,d1667 lb,d1662 lb,d1653 lb,trivial⟩

private theorem d1596 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x49593538376757155614132301 :=
  GapBounds.node lb full 0x49593538376757155614132301 0 [] [] [(5,16,18,true,[9]),(0x25,16,18,true,[9]),(0x45,16,18,true,[9]),(0x46,4,4,false,[4]),(0x48,16,21,true,[8]),(0x68,16,18,false,[5]),(0x69,16,18,false,[5]),(0x89,16,18,false,[5])]
    (by decide +kernel) trivial

private theorem d1595 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5698934376757155614132301 :=
  GapBounds.node lb full 0x5698934376757155614132301 2 [(0x38,0x795834,0x3989674669066816674514132301)] [] [(0x26,16,18,true,[4]),(0x35,0,1,false,[3]),(0x36,16,18,true,[4]),(0x39,0,0,true,[9]),(0x45,16,18,false,[6]),(0x46,16,18,false,[4]),(0x49,16,18,false,[6]),(0x56,5,5,false,[5]),(0x59,0,1,false,[])]
    (by decide +kernel) ⟨d1667 lb,trivial⟩

private theorem d1594 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x59053834376757155614132301 :=
  GapBounds.node lb full 0x59053834376757155614132301 2 [(0x23,0x7968563424,0x3989674669066816674514132301),(0x36,0x79685634,0x3989674669066816674514132301),(0x39,0x79685634,0x3989674669066816674514132301),(0x69,0,0x6959053834376757155614132301)] [] [(0x25,18,21,true,[4]),(0x35,18,21,true,[4]),(0x46,16,18,true,[6]),(0x48,5,5,true,[8]),(0x49,18,21,false,[5]),(0x68,16,18,true,[4]),(0x89,16,18,true,[4,9])]
    (by decide +kernel) ⟨d1667 lb,d1667 lb,d1667 lb,d1697 lb,trivial⟩

private theorem d1593 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89033834376757155614132301 :=
  GapBounds.node lb full 0x89033834376757155614132301 2 [(0x25,0,0x8925033834376757155614132301),(0x35,0x23,0x8925033834376757155614132301),(0x58,0x793523,0x1667698907792778244656341201)] [(0x49,0x785745341402,0x69454979482778265624341201)] [(0x34,0,0,false,[]),(0x36,0,0,false,[3]),(0x39,0,0,false,[]),(0x46,8,8,true,[6]),(0x69,0,0,true,[9])]
    (by decide +kernel) ⟨d1696 lb,d1696 lb,d1651 lb,trivial⟩

private theorem d1592 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x25033834376757155614132301 :=
  GapBounds.node lb full 0x25033834376757155614132301 3 [(0x58,0x897968563424,0x3989674669066816674514132301),(0x59,0x7968563424,0x3989674669066816674514132301),(0x89,0,0x8925033834376757155614132301)] [] [(0x34,0,0,false,[]),(0x35,0,0,false,[3]),(0x36,0,0,false,[3]),(0x38,0,0,false,[]),(0x39,0,0,false,[3]),(0x45,8,8,true,[5]),(0x46,8,8,true,[6]),(0x48,5,5,true,[8]),(0x49,5,5,true,[9]),(0x56,2,3,false,[]),(0x68,16,18,true,[4]),(0x69,21,22,true,[9])]
    (by decide +kernel) ⟨d1667 lb,d1667 lb,d1696 lb,trivial⟩

private theorem d1591 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79894904484757155614132301 :=
  GapBounds.node lb full 0x79894904484757155614132301 2 [(0x24,0,0x7989244904484757155614132301)] [] [(0x25,16,17,true,[3]),(0x36,4,4,true,[6]),(0x37,16,17,false,[5]),(0x38,5,5,true,[8]),(0x45,16,17,true,[3]),(0x58,16,17,true,[3]),(0x67,8,8,true,[7]),(0x68,21,25,true,[8]),(0x78,8,8,false,[])]
    (by decide +kernel) ⟨d1695 lb,trivial⟩

private theorem d1590 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39894904484757155614132301 :=
  GapBounds.node lb full 0x39894904484757155614132301 2 [(0x24,0x6745,0x2556698945044746155614132301)] [] [(0x25,16,17,true,[3]),(0x36,4,4,true,[6]),(0x37,16,17,false,[5]),(0x38,16,17,false,[5]),(0x45,16,17,true,[3]),(0x58,16,17,true,[3]),(0x67,8,8,true,[7]),(0x68,21,25,true,[8]),(0x78,8,8,false,[])]
    (by decide +kernel) ⟨d1688 lb,trivial⟩

private theorem d1589 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x37894904484757155614132301 :=
  GapBounds.node lb full 0x37894904484757155614132301 2 [(0x24,0x897869574536,0x1669687807792778265624341201)] [] [(0x25,16,17,true,[9]),(0x36,8,8,true,[6]),(0x38,16,18,true,[8]),(0x39,16,17,false,[5]),(0x45,16,17,true,[9]),(0x58,16,17,true,[9]),(0x68,21,25,true,[8,9]),(0x69,16,17,false,[5])]
    (by decide +kernel) ⟨d1643 lb,trivial⟩

private theorem d1588 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x37694904484757155614132301 :=
  GapBounds.node lb full 0x37694904484757155614132301 2 [] [] [(0x24,2,3,true,[9]),(0x25,16,17,true,[9]),(0x36,16,18,true,[6]),(0x38,16,18,true,[8]),(0x39,16,17,false,[5]),(0x45,16,17,true,[9]),(0x68,21,25,true,[8,9]),(0x89,16,17,false,[5])]
    (by decide +kernel) trivial

private theorem d1587 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89244904484757155614132301 :=
  GapBounds.node lb full 0x89244904484757155614132301 3 [(0x37,0x897869574536,0x1669687807792778265624341201),(0x39,0x6745,0x2556698945044746155614132301),(0x69,0x685848,0x6989255747044546155614132301),(0x79,0,0x7989244904484757155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x38,5,5,true,[8]),(0x45,16,17,true,[3,9]),(0x46,18,21,true,[3,6]),(0x47,8,8,true,[7]),(0x48,8,8,false,[4]),(0x49,2,2,false,[]),(0x58,16,17,true,[3,9]),(0x67,8,8,true,[7]),(0x68,18,21,true,[3,8]),(0x78,8,8,false,[])]
    (by decide +kernel) ⟨d1643 lb,d1688 lb,d1672 lb,d1695 lb,trivial⟩

private theorem d1586 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48244904484757155614132301 :=
  GapBounds.node lb full 0x48244904484757155614132301 3 [(0x37,0x897956463524,0x3989674669066816674514132301),(0x68,0x89685624,0x3989674669066816674514132301),(0x78,0,0x7848244904484757155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x38,5,5,true,[8]),(0x39,5,5,true,[9]),(0x45,18,19,true,[3,8]),(0x46,2,2,false,[4]),(0x47,8,8,false,[]),(0x49,2,2,false,[]),(0x67,8,8,true,[7]),(0x69,2,3,true,[9]),(0x79,2,2,true,[9]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1667 lb,d1667 lb,d1694 lb,trivial⟩

private theorem d1585 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48244604484757155614132301 :=
  GapBounds.node lb full 0x48244604484757155614132301 3 [(0x36,0,0x3648572447044546155614132301),(0x37,0x897956463524,0x3989674669066816674514132301),(0x68,0x895624,0x3989674669066816674514132301),(0x78,0,0x7848244604484757155614132301)] [] [(0x34,4,4,false,[]),(0x38,5,5,true,[8]),(0x39,16,18,true,[7,9]),(0x45,18,19,true,[3,8]),(0x46,2,2,false,[]),(0x47,8,8,false,[]),(0x49,2,2,false,[4]),(0x67,2,2,true,[7]),(0x69,2,3,true,[9]),(0x79,8,8,true,[9]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1670 lb,d1667 lb,d1667 lb,d1693 lb,trivial⟩

private theorem d1584 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39266989670557155614132301 :=
  GapBounds.node lb full 0x39266989670557155614132301 3 [] [] [(0x34,16,18,true,[4]),(0x35,16,24,true,[5]),(0x36,16,24,true,[6]),(0x37,0,0,true,[7]),(0x45,16,18,true,[5]),(0x46,16,18,true,[6]),(0x47,16,18,true,[7]),(0x56,5,24,false,[5]),(0x57,0,0,false,[]),(0x67,2,2,false,[])]
    (by decide +kernel) trivial

private theorem d1583 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79674948580557155614132301 :=
  GapBounds.node lb full 0x79674948580557155614132301 2 [(0x24,0x78685848,0x6989255747044546155614132301),(0x25,0x7858,0x6989255747044546155614132301),(0x45,0x78563524,0x3989672669066816674514132301),(0x46,0x897969563412,0x6768377807792778265624341201),(0x57,0x897956463412,0x6768377807792778265624341201)] [] [(0x36,4,4,true,[6]),(0x37,5,5,true,[7]),(0x38,18,21,false,[4,5]),(0x67,20,24,true,[8]),(0x68,16,17,true,[3,8]),(0x78,9,9,false,[4])]
    (by decide +kernel) ⟨d1672 lb,d1672 lb,d1661 lb,d1640 lb,d1640 lb,trivial⟩

private theorem d1582 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x78674948580557155614132301 :=
  GapBounds.node lb full 0x78674948580557155614132301 2 [(0x24,0x8978685848,0x7989255747044546155614132301),(0x25,0x8958,0x6989452557044546155614132301),(0x45,0x8968563726,0x3989674669066816674514132301),(0x46,0,0x7846674948580557155614132301)] [] [(0x36,4,4,true,[6]),(0x37,18,21,false,[4,5]),(0x39,5,5,true,[9]),(0x67,16,17,true,[3]),(0x69,20,24,true,[9]),(0x79,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1673 lb,d1675 lb,d1667 lb,d1692 lb,trivial⟩

private theorem d1581 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x46674948580557155614132301 :=
  GapBounds.node lb full 0x46674948580557155614132301 2 [(0x36,0x8978453523,0x4914482449044827264656341201),(0x37,0x89796856,0x3989674669066816674514132301),(0x38,0x89675738,0x3905597947784546155614132301),(0x78,0,0x7846674948580557155614132301),(0x79,0x897969563412,0x6768377807792778265624341201)] [] [(0x25,18,21,true,[3,7]),(0x39,5,5,true,[9]),(0x67,9,9,false,[]),(0x68,9,9,true,[8]),(0x69,21,22,true,[7,9]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1653 lb,d1667 lb,d1680 lb,d1692 lb,d1640 lb,trivial⟩

private theorem d1580 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x37674948580557155614132301 :=
  GapBounds.node lb full 0x37674948580557155614132301 2 [(0x24,0x8979685624,0x3989674669066816674514132301),(0x25,0x89796745,0x3979244958044746155614132301),(0x34,0x8979685634,0x3989674669066816674514132301),(0x45,0x89796856,0x3989674669066816674514132301),(0x46,0x89796856,0x3989674669066816674514132301)] [] [(0x36,16,17,true,[8]),(0x38,18,21,false,[4,5]),(0x39,5,5,true,[9]),(0x68,16,17,true,[8]),(0x69,20,24,true,[8,9]),(0x89,9,9,false,[4])]
    (by decide +kernel) ⟨d1667 lb,d1691 lb,d1667 lb,d1667 lb,d1667 lb,trivial⟩

private theorem d1579 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x67244948580557155614132301 :=
  GapBounds.node lb full 0x67244948580557155614132301 3 [(0x37,0x8979685624,0x3989674669066816674514132301),(0x38,0x695745392312,0x3669687807792778265624341201),(0x78,0x8978685848,0x7989255747044546155614132301),(0x79,0x78685848,0x6989255747044546155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x39,5,5,true,[9]),(0x45,18,21,true,[3,7]),(0x46,2,2,false,[4]),(0x47,0,0,true,[7]),(0x48,2,2,false,[]),(0x49,2,2,false,[]),(0x68,2,2,true,[8]),(0x69,21,22,true,[7,9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1667 lb,d1644 lb,d1673 lb,d1672 lb,trivial⟩

private theorem d1578 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x46244948580557155614132301 :=
  GapBounds.node lb full 0x46244948580557155614132301 3 [(0x36,0x78695624,0x3989674669066816674514132301)] [] [(0x34,2,2,false,[3]),(0x37,4,4,true,[7]),(0x38,2,9,false,[4]),(0x39,5,5,true,[9]),(0x45,16,17,true,[3,8]),(0x47,2,2,false,[4]),(0x48,2,2,false,[]),(0x49,2,2,false,[]),(0x67,0,0,true,[7]),(0x68,2,9,false,[4]),(0x69,0,0,true,[9]),(0x78,2,2,true,[8]),(0x79,21,22,true,[6,9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1667 lb,trivial⟩

private theorem d1577 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x67493848580557155614132301 :=
  GapBounds.node lb full 0x67493848580557155614132301 2 [(0x24,0x695745392312,0x3669687807792778265624341201),(0x25,0x796946392312,0x6768377807792778265624341201),(0x45,0x89796856,0x8937674669066816674514132301),(0x46,0x89675738,0x3905597947784546155614132301)] [] [(0x36,16,17,true,[6]),(0x37,18,21,false,[4,5]),(0x39,16,17,true,[9]),(0x69,20,24,true,[9]),(0x79,18,21,false,[4,5])]
    (by decide +kernel) ⟨d1644 lb,d1640 lb,d1666 lb,d1680 lb,trivial⟩

private theorem d1576 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x45493848580557155614132301 :=
  GapBounds.node lb full 0x45493848580557155614132301 2 [(0x25,0x786734,0x1557252434480447264656341201),(0x67,0x89796856,0x8937674669066816674514132301)] [] [(0x35,8,8,false,[]),(0x36,7,7,true,[6]),(0x37,9,9,true,[7]),(0x39,16,17,true,[9]),(0x56,8,8,false,[5]),(0x57,7,7,false,[5]),(0x59,8,8,false,[]),(0x69,20,24,true,[9]),(0x79,20,24,true,[9])]
    (by decide +kernel) ⟨d1657 lb,d1666 lb,trivial⟩

private theorem d1575 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x68488967450557155614132301 :=
  GapBounds.node lb full 0x68488967450557155614132301 2 [] [] [(0x26,16,18,true,[3,5]),(0x35,8,8,true,[5]),(0x36,16,18,true,[5,6]),(0x37,18,5,false,[6]),(0x38,18,5,false,[6]),(0x39,4,4,true,[9]),(0x56,4,4,false,[5]),(0x57,8,8,true,[7]),(0x58,16,18,true,[3,8]),(0x59,16,18,true,[3,9]),(0x69,4,4,false,[]),(0x78,21,22,true,[7,8]),(0x79,0,0,true,[9]),(0x89,21,22,true,[7,9])]
    (by decide +kernel) trivial

private theorem d1574 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48893767450557155614132301 :=
  GapBounds.node lb full 0x48893767450557155614132301 2 [(0x38,0x89675734,0x1227294934480447264656341201)] [] [(0x35,8,8,true,[5]),(0x36,16,18,true,[5]),(0x39,0,4,true,[9]),(0x56,16,18,true,[6]),(0x58,8,8,false,[]),(0x59,16,18,true,[9]),(0x68,18,5,false,[6]),(0x69,18,24,true,[9]),(0x89,0,4,false,[])]
    (by decide +kernel) ⟨d1659 lb,trivial⟩

private theorem d1573 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39683767450557155614132301 :=
  GapBounds.node lb full 0x39683767450557155614132301 2 [(0x34,0x564535,0x3748588957044546155614132301)] [] [(0x26,16,18,true,[5]),(0x36,16,18,true,[5]),(0x46,16,18,true,[5]),(0x48,0,1,false,[]),(0x49,0,1,false,[4]),(0x58,16,18,false,[6]),(0x59,16,18,false,[6]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1676 lb,trivial⟩

private theorem d1572 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x36894958044746155614132301 :=
  GapBounds.node lb full 0x36894958044746155614132301 2 [] [] [(0x24,2,2,true,[9]),(0x25,2,2,true,[9]),(0x37,16,18,true,[7]),(0x38,16,18,true,[8]),(0x39,2,2,false,[2]),(0x45,16,17,true,[9]),(0x78,7,9,false,[4,7]),(0x79,2,2,false,[2])]
    (by decide +kernel) trivial

private theorem d1571 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89794958044746155614132301 :=
  GapBounds.node lb full 0x89794958044746155614132301 2 [(0x24,0x675848,0x6989255747044546155614132301)] [] [(0x25,16,17,true,[3]),(0x36,16,17,false,[5]),(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x45,16,17,true,[3]),(0x57,16,17,true,[3]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x78,24,25,true,[8])]
    (by decide +kernel) ⟨d1672 lb,trivial⟩

private theorem d1570 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69794958044746155614132301 :=
  GapBounds.node lb full 0x69794958044746155614132301 2 [(0x24,0x675848,0x6989452557044546155614132301)] [] [(0x25,16,17,true,[3]),(0x36,16,17,false,[5]),(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x45,16,17,true,[3]),(0x57,16,17,true,[3]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x78,7,9,false,[4,7])]
    (by decide +kernel) ⟨d1675 lb,trivial⟩

private theorem d1569 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39794958044746155614132301 :=
  GapBounds.node lb full 0x39794958044746155614132301 2 [(0x24,0,0x3979244958044746155614132301)] [] [(0x25,16,17,true,[3]),(0x35,16,17,true,[5]),(0x36,16,17,false,[5]),(0x37,16,17,false,[5]),(0x38,4,4,true,[8]),(0x45,16,17,true,[3]),(0x57,16,17,true,[3]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x78,24,25,true,[8])]
    (by decide +kernel) ⟨d1691 lb,trivial⟩

private theorem d1568 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x57454958044746155614132301 :=
  GapBounds.node lb full 0x57454958044746155614132301 2 [] [] [(0x25,16,18,true,[3,6]),(0x35,0,0,false,[3]),(0x36,0,18,false,[5]),(0x37,0,18,false,[5]),(0x38,4,4,true,[8]),(0x39,5,5,true,[9]),(0x56,0,0,false,[]),(0x58,5,5,false,[5]),(0x59,5,5,false,[]),(0x67,8,8,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,20,21,true,[6,8]),(0x79,16,17,true,[3,9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) trivial

private theorem d1567 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79244958044746155614132301 :=
  GapBounds.node lb full 0x79244958044746155614132301 3 [(0x36,0x8979685645392312,0x6768377807792778265624341201),(0x39,0,0x3979244958044746155614132301),(0x69,0x675848,0x6989452557044546155614132301),(0x89,0x675848,0x6989255747044546155614132301)] [] [(0x34,4,4,false,[]),(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x45,16,17,true,[3,9]),(0x46,7,7,true,[6]),(0x47,7,7,false,[4]),(0x48,21,22,true,[6,8]),(0x49,2,2,false,[]),(0x57,16,17,true,[3,9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x78,21,22,true,[6,8])]
    (by decide +kernel) ⟨d1640 lb,d1691 lb,d1675 lb,d1672 lb,trivial⟩

private theorem d1566 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x47244958044746155614132301 :=
  GapBounds.node lb full 0x47244958044746155614132301 3 [(0x36,0x89796956,0x3989672669066816674514132301),(0x67,0x8978,0x3859482558044746155614132301),(0x78,0x8978675624,0x3989674669066816674514132301)] [] [(0x34,4,4,false,[]),(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x39,5,5,true,[9]),(0x45,18,19,true,[3,7]),(0x46,7,7,false,[]),(0x48,2,2,false,[4]),(0x49,2,2,false,[]),(0x68,7,7,true,[8]),(0x69,2,2,true,[9]),(0x79,18,19,true,[3,9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1661 lb,d1689 lb,d1667 lb,trivial⟩

private theorem d1565 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79782558044746155614132301 :=
  GapBounds.node lb full 0x79782558044746155614132301 3 [(0x36,0x342312,0x7978252434480447264656341201),(0x38,0x684737,0x4914482449044827264656341201),(0x39,0x89684737,0x4914482449044827264656341201),(0x68,0x78674838,0x4914482449044827264656341201),(0x69,0x8978674838,0x4914482449044827264656341201)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x45,0,0,false,[4]),(0x46,0,0,false,[]),(0x47,16,18,true,[3,6]),(0x48,0,0,false,[]),(0x49,23,24,true,[8,9]),(0x56,2,2,false,[]),(0x57,16,18,true,[3,6]),(0x58,0,0,true,[8]),(0x59,23,24,true,[8,9]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1658 lb,d1653 lb,d1653 lb,d1653 lb,d1653 lb,trivial⟩

private theorem d1564 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x59482558044746155614132301 :=
  GapBounds.node lb full 0x59482558044746155614132301 3 [(0x36,0x89786956,0x3989672669066816674514132301),(0x38,0,0x3859482558044746155614132301),(0x89,0,0x8959482558044746155614132301)] [] [(0x34,0,0,false,[3]),(0x37,5,5,true,[7]),(0x39,4,4,true,[9]),(0x45,16,17,true,[3,8]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,0,0,false,[4]),(0x67,7,7,false,[]),(0x68,2,2,true,[8]),(0x69,0,0,true,[9]),(0x78,2,2,true,[8]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1661 lb,d1689 lb,d1690 lb,trivial⟩

private theorem d1563 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x57482558044746155614132301 :=
  GapBounds.node lb full 0x57482558044746155614132301 3 [(0x36,0,0x3648572447044546155614132301),(0x37,0x8979564624,0x3989674669066816674514132301),(0x38,0x895624,0x3989674669066816674514132301),(0x78,0,0x7858255747044546155614132301)] [] [(0x34,0,0,false,[3]),(0x35,2,2,false,[3]),(0x39,16,17,true,[8,9]),(0x45,16,17,true,[3,8]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,0,0,false,[4]),(0x56,2,2,false,[]),(0x58,2,2,false,[]),(0x59,2,2,false,[5]),(0x67,0,0,true,[7]),(0x68,2,2,true,[8]),(0x69,7,7,true,[9]),(0x79,0,0,true,[9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1670 lb,d1667 lb,d1667 lb,d1671 lb,trivial⟩

private theorem d1562 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x56698945044746155614132301 :=
  GapBounds.node lb full 0x56698945044746155614132301 2 [(0x25,0,0x2556698945044746155614132301)] [] [(0x24,18,24,true,[3]),(0x34,0,0,false,[3]),(0x35,16,17,true,[5,6]),(0x36,18,24,false,[4]),(0x37,5,5,true,[7]),(0x45,18,24,true,[3]),(0x47,0,0,false,[]),(0x48,18,24,true,[3]),(0x57,4,5,false,[4,5]),(0x67,16,17,true,[3,7])]
    (by decide +kernel) ⟨d1688 lb,trivial⟩

private theorem d1561 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x57598945044746155614132301 :=
  GapBounds.node lb full 0x57598945044746155614132301 2 [] [] [(0x24,2,2,true,[9]),(0x25,2,2,true,[9]),(0x34,0,0,false,[3]),(0x35,0,0,false,[3]),(0x36,0,18,false,[4,5]),(0x37,0,18,false,[4,5]),(0x39,2,2,false,[2]),(0x45,16,18,true,[3,6]),(0x47,0,0,false,[]),(0x48,16,24,true,[3,9]),(0x56,0,0,false,[]),(0x58,16,18,true,[3,6]),(0x67,2,2,true,[7,9]),(0x69,2,2,false,[2]),(0x79,2,2,false,[2])]
    (by decide +kernel) trivial

private theorem d1560 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79895745044746155614132301 :=
  GapBounds.node lb full 0x79895745044746155614132301 2 [(0x24,0,0x7989572445044746155614132301),(0x25,0x67,0x6989255747044546155614132301),(0x47,0x8979573423,0x1669687807792778265624341201),(0x48,0x67563726,0x3989674669066816674514132301),(0x58,0x896756463412,0x6768377807792778265624341201)] [] [(0x34,0,0,false,[3]),(0x35,16,17,true,[5]),(0x36,18,24,false,[4,5]),(0x37,4,4,true,[7]),(0x45,0,0,false,[]),(0x56,0,0,false,[]),(0x57,18,24,false,[4,5]),(0x67,16,17,true,[3,7])]
    (by decide +kernel) ⟨d1686 lb,d1672 lb,d1643 lb,d1667 lb,d1640 lb,trivial⟩

private theorem d1559 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x58895745044746155614132301 :=
  GapBounds.node lb full 0x58895745044746155614132301 2 [(0x36,0x69564624,0x5989672669066816674514132301),(0x37,0x7967564624,0x5989672669066816674514132301),(0x38,0x7968473512,0x7978252434480447264656341201),(0x69,0x8956463412,0x6768377807792778265624341201),(0x79,0x896756463412,0x6768377807792778265624341201)] [] [(0x24,18,24,true,[3,9]),(0x34,0,0,false,[3]),(0x39,4,4,true,[9]),(0x48,0,0,false,[]),(0x49,18,24,true,[3,9]),(0x67,8,8,true,[7]),(0x68,7,7,true,[8]),(0x78,8,8,false,[]),(0x89,18,24,true,[3,9])]
    (by decide +kernel) ⟨d1662 lb,d1662 lb,d1658 lb,d1640 lb,d1640 lb,trivial⟩

private theorem d1558 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48895745044746155614132301 :=
  GapBounds.node lb full 0x48895745044746155614132301 2 [(0x36,0x695635,0x3989674669066816674514132301),(0x37,0,0x4889375745044746155614132301),(0x69,0x563524,0x3989672669066816674514132301),(0x79,0x67563726,0x3989674669066816674514132301)] [] [(0x25,18,24,true,[3,9]),(0x35,8,8,true,[5]),(0x38,16,17,true,[7,8]),(0x39,4,4,true,[9]),(0x56,0,0,false,[]),(0x58,4,4,false,[5]),(0x59,16,24,true,[3,9]),(0x67,8,8,true,[7]),(0x68,7,7,true,[8]),(0x78,8,8,false,[]),(0x89,8,8,false,[8])]
    (by decide +kernel) ⟨d1667 lb,d1687 lb,d1661 lb,d1667 lb,trivial⟩

private theorem d1557 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x49585745044746155614132301 :=
  GapBounds.node lb full 0x49585745044746155614132301 2 [] [] [(0x25,16,18,true,[3,6]),(0x36,0,18,false,[5]),(0x37,0,18,false,[5]),(0x38,0,18,false,[5]),(0x39,16,17,true,[7,9]),(0x59,16,18,true,[3,6]),(0x67,16,17,true,[3,7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,8,8,false,[5]),(0x79,16,17,true,[3,9]),(0x89,16,24,true,[3,9])]
    (by decide +kernel) trivial

private theorem d1556 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89375745044746155614132301 :=
  GapBounds.node lb full 0x89375745044746155614132301 2 [(0x24,0x796858483524,0x3989674669066816674514132301),(0x25,0x78675946,0x3867782669066816674514132301),(0x48,0,0x4889375745044746155614132301),(0x49,0x89786957453625,0x1669687807792778265624341201),(0x58,0x7967564624,0x5989672669066816674514132301)] [] [(0x34,0,0,false,[3]),(0x35,16,17,true,[5]),(0x36,16,17,true,[6]),(0x39,4,4,true,[9]),(0x45,0,0,false,[]),(0x56,0,0,false,[]),(0x59,0,18,false,[4,5]),(0x69,18,24,false,[4,5])]
    (by decide +kernel) ⟨d1667 lb,d1665 lb,d1687 lb,d1643 lb,d1662 lb,trivial⟩

private theorem d1555 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89255745044746155614132301 :=
  GapBounds.node lb full 0x89255745044746155614132301 3 [(0x36,0x685946,0x3867782669066816674514132301),(0x37,0x78675946,0x3867782669066816674514132301),(0x69,0,0x6989255747044546155614132301),(0x79,0x67,0x6989255747044546155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,17,true,[5,7]),(0x39,4,4,true,[9]),(0x45,0,0,false,[]),(0x48,18,24,true,[3,9]),(0x49,18,24,true,[3,9]),(0x56,16,18,true,[3,6]),(0x57,2,2,false,[]),(0x59,0,0,true,[9]),(0x67,2,2,true,[7])]
    (by decide +kernel) ⟨d1665 lb,d1665 lb,d1672 lb,d1672 lb,trivial⟩

private theorem d1554 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69892445044746155614132301 :=
  GapBounds.node lb full 0x69892445044746155614132301 3 [(0x47,0,0x6989472445044746155614132301),(0x57,0x8979675746,0x7958782669066816674514132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x36,4,4,true,[6]),(0x37,5,5,true,[7]),(0x45,2,2,false,[]),(0x46,2,2,false,[4]),(0x56,18,24,true,[3]),(0x67,21,24,true,[7])]
    (by decide +kernel) ⟨d1684 lb,d1664 lb,trivial⟩

private theorem d1553 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89572445044746155614132301 :=
  GapBounds.node lb full 0x89572445044746155614132301 3 [(0x36,0x8978695848,0x3989672669066816674514132301),(0x37,0x796858483524,0x3989674669066816674514132301),(0x69,0x8979675746,0x7958782669066816674514132301),(0x79,0,0x7989572445044746155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,17,true,[5,7]),(0x39,4,4,true,[9]),(0x45,4,4,false,[4]),(0x46,2,2,false,[]),(0x47,2,2,false,[]),(0x49,2,2,false,[4]),(0x56,0,0,false,[]),(0x58,18,24,true,[3,9]),(0x59,16,24,true,[3,9]),(0x67,2,2,true,[7])]
    (by decide +kernel) ⟨d1661 lb,d1667 lb,d1664 lb,d1686 lb,trivial⟩

private theorem d1552 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x58572445044746155614132301 :=
  GapBounds.node lb full 0x58572445044746155614132301 3 [] [] [(0x34,4,4,false,[]),(0x36,0,18,false,[5]),(0x37,0,18,false,[5]),(0x38,0,18,false,[5]),(0x39,16,17,true,[7,9]),(0x45,16,18,true,[3,6]),(0x46,2,2,false,[]),(0x47,2,2,false,[]),(0x48,18,19,true,[3,8]),(0x49,2,2,false,[4]),(0x59,16,18,true,[3,6]),(0x67,2,2,true,[7]),(0x68,2,2,true,[8]),(0x69,7,7,true,[9]),(0x78,2,2,true,[8]),(0x79,2,2,true,[9]),(0x89,16,24,true,[3,9])]
    (by decide +kernel) trivial

private theorem d1551 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x37572445044746155614132301 :=
  GapBounds.node lb full 0x37572445044746155614132301 3 [(0x89,0x796858483524,0x3989674669066816674514132301)] [] [(0x34,16,17,true,[4]),(0x35,16,17,true,[5]),(0x36,2,2,true,[6]),(0x38,16,17,true,[8]),(0x39,16,17,true,[9]),(0x45,4,4,false,[4]),(0x46,2,2,false,[]),(0x48,2,2,false,[4]),(0x49,2,2,false,[4]),(0x56,0,0,false,[]),(0x58,0,18,false,[5]),(0x59,0,18,false,[5]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1667 lb,trivial⟩

private theorem d1550 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89472445044746155614132301 :=
  GapBounds.node lb full 0x89472445044746155614132301 3 [(0x36,0x89786958,0x3989672669066816674514132301),(0x69,0,0x6989472445044746155614132301),(0x79,0,0x7989472445044746155614132301)] [] [(0x34,2,2,false,[3]),(0x35,16,18,true,[5,6]),(0x37,5,5,true,[7]),(0x39,4,4,true,[9]),(0x45,2,2,false,[]),(0x46,2,2,false,[]),(0x48,16,24,true,[3,9]),(0x49,2,2,false,[4]),(0x56,0,0,false,[]),(0x57,18,19,true,[3,7]),(0x59,2,2,true,[9]),(0x67,0,0,true,[7])]
    (by decide +kernel) ⟨d1661 lb,d1684 lb,d1685 lb,trivial⟩

private theorem d1549 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x58472445044746155614132301 :=
  GapBounds.node lb full 0x58472445044746155614132301 3 [(0x36,0x89796956,0x3989672669066816674514132301),(0x38,0,0x3858472445044746155614132301),(0x78,0,0x7858472445044746155614132301)] [] [(0x34,2,2,false,[3]),(0x37,5,5,true,[7]),(0x39,16,17,true,[8,9]),(0x45,16,17,true,[3,8]),(0x46,2,2,false,[]),(0x48,2,2,false,[]),(0x49,2,2,false,[4]),(0x67,0,0,true,[7]),(0x68,2,2,true,[8]),(0x69,7,7,true,[9]),(0x79,18,19,true,[3,9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1661 lb,d1682 lb,d1683 lb,trivial⟩

private theorem d1548 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x35393858784546155614132301 :=
  GapBounds.node lb full 0x35393858784546155614132301 0 [] [] [(4,16,23,true,[9]),(0x24,16,23,true,[9]),(0x45,4,4,false,[4]),(0x47,16,23,true,[9]),(0x49,4,4,false,[]),(0x56,9,9,false,[]),(0x59,16,18,true,[6]),(0x69,16,23,false,[4])]
    (by decide +kernel) trivial

private theorem d1547 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x57590558784546155614132301 :=
  GapBounds.node lb full 0x57590558784546155614132301 2 [(0x36,0x895737,0x1227294934480447264656341201),(0x38,0x897869583823,0x4914482449044827264656341201),(0x39,0x897968593912,0x2527477834480447264656341201),(0x68,0x6756463412,0x6768377807792778265624341201),(0x89,0x896756463412,0x6768377807792778265624341201)] [] [(0x24,18,23,true,[3,8]),(0x34,4,4,false,[]),(0x37,4,4,true,[7]),(0x47,18,23,true,[3,8]),(0x49,4,4,false,[4]),(0x67,9,9,true,[7]),(0x69,7,7,true,[9]),(0x78,0,0,false,[]),(0x79,7,7,false,[])]
    (by decide +kernel) ⟨d1659 lb,d1653 lb,d1660 lb,d1640 lb,d1640 lb,trivial⟩

private theorem d1546 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x45590558784546155614132301 :=
  GapBounds.node lb full 0x45590558784546155614132301 2 [(0x36,0x786857453625,0x1669687807792778265624341201),(0x38,0x573423,0x1669687807792778244656341201),(0x39,0x89796957453625,0x1669687807792778265624341201),(0x68,0x573423,0x1669687807792778265624341201),(0x89,0x89573423,0x1669687807792778265624341201)] [] [(0x25,18,23,true,[3,8]),(0x35,16,17,true,[5,9]),(0x56,0,0,false,[]),(0x57,18,23,true,[3,8]),(0x58,0,0,false,[]),(0x59,16,17,true,[3,9]),(0x69,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1643 lb,d1649 lb,d1643 lb,d1643 lb,d1643 lb,trivial⟩

private theorem d1545 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39590558784546155614132301 :=
  GapBounds.node lb full 0x39590558784546155614132301 2 [(0x24,0x897969574536,0x1669687807792778265624341201),(0x25,0,0x3925590558784546155614132301),(0x34,0x896957463525,0x1669687807792778265624341201),(0x45,0x89796957453625,0x1669687807792778265624341201),(0x47,0x89796957453625,0x1669687807792778265624341201),(0x57,0x897968593912,0x2527477834480447264656341201)] [] [(0x36,16,18,true,[6]),(0x38,18,23,false,[4,5]),(0x68,18,23,false,[4,5])]
    (by decide +kernel) ⟨d1643 lb,d1681 lb,d1643 lb,d1643 lb,d1643 lb,d1660 lb,trivial⟩

private theorem d1544 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x25590558784546155614132301 :=
  GapBounds.node lb full 0x25590558784546155614132301 3 [(0x36,0,0x2559055878453646155614132301),(0x38,0x8978695838,0x4914482449044827264656341201),(0x39,0,0x3925590558784546155614132301),(0x58,0x8978695838,0x4914482449044827264656341201),(0x68,0x8978695838,0x4914482449044827264656341201),(0x89,0x78695838,0x4914482449044827264656341201)] [] [(0x34,4,4,false,[]),(0x35,9,9,false,[]),(0x45,18,23,true,[3,8]),(0x47,18,23,true,[3,8]),(0x49,4,4,false,[4]),(0x56,16,18,true,[3,6]),(0x59,2,2,false,[]),(0x69,2,2,true,[9])]
    (by decide +kernel) ⟨d1668 lb,d1653 lb,d1681 lb,d1653 lb,d1653 lb,d1653 lb,trivial⟩

private theorem d1543 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39380558784546155614132301 :=
  GapBounds.node lb full 0x39380558784546155614132301 2 [] [] [(0x24,16,23,true,[9]),(0x34,16,23,true,[9]),(0x45,4,4,false,[4]),(0x47,16,23,true,[9]),(0x49,4,4,false,[]),(0x56,0,0,false,[]),(0x59,16,23,false,[4]),(0x69,16,23,false,[4])]
    (by decide +kernel) trivial

private theorem d1542 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69897947784546155614132301 :=
  GapBounds.node lb full 0x69897947784546155614132301 0 [] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x35,7,7,true,[5]),(0x36,16,18,false,[7]),(0x38,4,4,true,[8]),(0x56,0,2,false,[0,2]),(0x58,16,18,false,[5,7]),(0x68,16,18,false,[7])]
    (by decide +kernel) trivial

private theorem d1541 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39897947784546155614132301 :=
  GapBounds.node lb full 0x39897947784546155614132301 0 [] [] [(7,16,18,true,[6]),(0x27,16,18,true,[6]),(0x35,16,23,true,[5]),(0x36,16,18,false,[7]),(0x38,16,18,false,[7]),(0x58,16,18,false,[5,7]),(0x68,16,18,false,[7])]
    (by decide +kernel) trivial

private theorem d1540 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39597947784546155614132301 :=
  GapBounds.node lb full 0x39597947784546155614132301 0 [(5,0,0x3905597947784546155614132301),(0x25,0x1202,0x3905597947784546155614132301)] [] [(7,16,18,true,[6]),(0x27,16,18,true,[6]),(0x35,16,18,false,[7]),(0x36,16,18,false,[7]),(0x38,23,24,true,[8]),(0x58,16,18,false,[5,7]),(0x68,16,18,false,[7])]
    (by decide +kernel) ⟨d1680 lb,d1680 lb,trivial⟩

private theorem d1539 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5597947784546155614132301 :=
  GapBounds.node lb full 0x5597947784546155614132301 2 [(0x39,0,0x3905597947784546155614132301)] [] [(0x27,16,18,true,[3,6]),(0x35,7,7,true,[5]),(0x36,7,9,false,[7]),(0x38,4,4,true,[8]),(0x56,0,0,false,[]),(0x58,16,23,true,[3,8]),(0x59,0,0,false,[]),(0x68,7,9,false,[7]),(0x69,7,9,false,[7]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1680 lb,trivial⟩

private theorem d1538 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x35397947784546155614132301 :=
  GapBounds.node lb full 0x35397947784546155614132301 0 [(3,0x8956453523,0x1669687807792778244656341201),(0x23,0x89564535231303,0x1669687807792778244656341201),(0x38,0x895645251303,0x1669687807792778244656341201)] [] [(7,16,18,true,[6]),(0x27,16,18,true,[6]),(0x37,16,18,true,[6]),(0x56,16,18,false,[7]),(0x58,20,21,true,[6,8]),(0x68,16,18,false,[7])]
    (by decide +kernel) ⟨d1649 lb,d1649 lb,d1649 lb,trivial⟩

private theorem d1537 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69795847784546155614132301 :=
  GapBounds.node lb full 0x69795847784546155614132301 0 [(5,0x8979693412,0x6768377807792778265624341201),(0x25,0x8979693401,0x6768377807792778265624341201)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x35,16,18,false,[7]),(0x36,16,18,false,[7]),(0x38,16,18,false,[7]),(0x56,16,18,false,[5,7]),(0x57,16,18,true,[3]),(0x68,9,9,false,[7])]
    (by decide +kernel) ⟨d1640 lb,d1640 lb,trivial⟩

private theorem d1536 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x68795847784546155614132301 :=
  GapBounds.node lb full 0x68795847784546155614132301 0 [(5,0x79693412,0x6768377807792778265624341201),(0x25,0x79693401,0x6768377807792778265624341201)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x35,16,18,false,[7]),(0x36,16,18,false,[7]),(0x39,16,18,false,[7]),(0x57,16,18,true,[3]),(0x59,16,18,false,[5,7]),(0x69,20,21,true,[9])]
    (by decide +kernel) ⟨d1640 lb,d1640 lb,trivial⟩

private theorem d1535 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x38795847784546155614132301 :=
  GapBounds.node lb full 0x38795847784546155614132301 0 [(5,0x68473723,0x4914482449044827264656341201),(0x25,0x684737231303,0x4914482449044827264656341201)] [] [(7,16,18,true,[6]),(0x27,16,18,true,[6]),(0x35,16,18,false,[7]),(0x36,16,18,false,[7]),(0x39,20,21,true,[6,9]),(0x57,16,18,true,[6]),(0x59,16,18,false,[5,7]),(0x69,16,18,false,[7])]
    (by decide +kernel) ⟨d1653 lb,d1653 lb,trivial⟩

private theorem d1534 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x35893837574546155614132301 :=
  GapBounds.node lb full 0x35893837574546155614132301 0 [] [] [(4,16,23,true,[9]),(0x24,16,23,true,[9]),(0x45,4,4,false,[4]),(0x48,16,23,true,[9]),(0x49,4,4,false,[]),(0x56,7,7,false,[]),(0x59,4,4,false,[]),(0x69,16,23,false,[4])]
    (by decide +kernel) trivial

private theorem d1533 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69683837574546155614132301 :=
  GapBounds.node lb full 0x69683837574546155614132301 0 [(4,0x675745352312,0x4948780779277846265624341201),(5,0x6747352312,0x4948780779277846265624341201),(6,0,0x669683837574546155614132301),(0x24,0x675745351303,0x4948780779277846265624341201),(0x25,0x6747351303,0x4948780779277846265624341201),(0x26,0x1202,0x669683837574546155614132301),(0x34,0x67574535251303,0x4948780779277846265624341201),(0x35,0x674735251303,0x4948780779277846265624341201),(0x36,0x231202,0x669683837574546155614132301),(0x46,0x564636231202,0x669683837574546155614132301),(0x56,0x5636231202,0x669683837574546155614132301)] [] [(0x49,4,4,false,[])]
    (by decide +kernel) ⟨d1639 lb,d1639 lb,d1679 lb,d1639 lb,d1639 lb,d1679 lb,d1639 lb,d1639 lb,d1679 lb,d1679 lb,d1679 lb,trivial⟩

private theorem d1532 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89495878044546155614132301 :=
  GapBounds.node lb full 0x89495878044546155614132301 2 [(0x25,0,0x8949255878044546155614132301)] [] [(0x24,18,23,true,[3]),(0x35,16,18,true,[5,6]),(0x36,18,23,false,[4]),(0x38,16,18,true,[6,8]),(0x45,18,23,true,[3]),(0x47,18,23,true,[3]),(0x58,4,5,false,[5]),(0x68,16,18,true,[3,8])]
    (by decide +kernel) ⟨d1678 lb,trivial⟩

private theorem d1531 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x68495878044546155614132301 :=
  GapBounds.node lb full 0x68495878044546155614132301 2 [(0x25,0x8979693625,0x3748588957044546155614132301)] [] [(0x24,18,23,true,[3]),(0x35,16,18,true,[5]),(0x36,18,23,false,[4]),(0x39,16,18,true,[9]),(0x45,18,23,true,[3]),(0x47,18,23,true,[3]),(0x59,4,5,false,[5]),(0x69,16,18,true,[3,9])]
    (by decide +kernel) ⟨d1676 lb,trivial⟩

private theorem d1530 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x49385878044546155614132301 :=
  GapBounds.node lb full 0x49385878044546155614132301 2 [(0x25,0x8979693625,0x3748588957044546155614132301)] [] [(0x24,18,23,true,[3]),(0x35,16,18,true,[6]),(0x36,18,23,false,[4]),(0x39,16,18,true,[6,9]),(0x45,18,23,true,[3]),(0x47,18,23,true,[3]),(0x59,0,18,false,[4,5]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1676 lb,trivial⟩

private theorem d1529 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x68255878044546155614132301 :=
  GapBounds.node lb full 0x68255878044546155614132301 3 [(0x36,0x2312,0x4837780779277846265624341201),(0x49,0x8979693625,0x3748588957044546155614132301),(0x59,0x7867584838,0x4914482449044827264656341201)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x39,16,18,true,[9]),(0x45,4,23,false,[4]),(0x46,0,0,false,[]),(0x56,2,2,false,[]),(0x69,0,2,true,[9])]
    (by decide +kernel) ⟨d1638 lb,d1676 lb,d1653 lb,trivial⟩

private theorem d1528 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x49255878044546155614132301 :=
  GapBounds.node lb full 0x49255878044546155614132301 3 [(0x36,0x796846392312,0x6768377807792778265624341201),(0x38,0x8979693625,0x3748588957044546155614132301),(0x68,0x8979693625,0x3748588957044546155614132301),(0x89,0,0x8949255878044546155614132301)] [] [(0x35,16,17,true,[5,9]),(0x39,16,17,true,[3,9]),(0x45,18,23,true,[3,8]),(0x47,18,23,true,[3,8]),(0x56,2,2,false,[]),(0x58,0,0,true,[8]),(0x59,16,17,true,[3,9]),(0x69,2,2,true,[9])]
    (by decide +kernel) ⟨d1640 lb,d1676 lb,d1676 lb,d1678 lb,trivial⟩

private theorem d1527 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48588957044546155614132301 :=
  GapBounds.node lb full 0x48588957044546155614132301 2 [(0x37,0,0x3748588957044546155614132301),(0x38,0,0x3848588957044546155614132301)] [] [(0x24,16,18,true,[3,6]),(0x34,0,0,false,[3]),(0x36,7,8,false,[4]),(0x39,4,4,true,[9]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,0,0,false,[4]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,8,false,[4]),(0x78,16,17,true,[3,8]),(0x79,0,0,true,[9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1676 lb,d1677 lb,trivial⟩

private theorem d1526 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89452557044546155614132301 :=
  GapBounds.node lb full 0x89452557044546155614132301 3 [(0x36,0x79685746,0x3867782669066816674514132301),(0x37,0x8939,0x3837452557044546155614132301),(0x59,0x695838,0x4914482449044827264656341201),(0x69,0,0x6989452557044546155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,17,true,[3,5]),(0x39,4,4,true,[9]),(0x47,0,0,false,[]),(0x48,16,24,true,[3,9]),(0x49,16,24,true,[3,9]),(0x56,7,7,true,[6]),(0x57,16,17,true,[3,7]),(0x67,7,7,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1665 lb,d1674 lb,d1653 lb,d1675 lb,trivial⟩

private theorem d1525 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x37452557044546155614132301 :=
  GapBounds.node lb full 0x37452557044546155614132301 3 [(0x34,0x67,0x1557252434480447264656341201),(0x38,0,0x3837452557044546155614132301),(0x39,0x89,0x3837452557044546155614132301),(0x48,0x6734,0x1557252434480447264656341201),(0x49,0x6734,0x1557252434480447264656341201),(0x89,0x8939,0x3837452557044546155614132301)] [] [(0x35,16,17,true,[5]),(0x36,7,7,false,[]),(0x56,7,7,true,[6]),(0x58,16,17,true,[8]),(0x59,16,17,true,[9]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1657 lb,d1674 lb,d1674 lb,d1657 lb,d1657 lb,d1674 lb,trivial⟩

private theorem d1524 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69795847044546155614132301 :=
  GapBounds.node lb full 0x69795847044546155614132301 2 [(0x24,0x897867584838,0x4914482449044827264656341201)] [] [(0x25,16,17,true,[3]),(0x36,16,17,false,[5]),(0x38,16,17,false,[5]),(0x45,16,17,true,[3]),(0x57,16,17,true,[3]),(0x68,16,18,true,[3,8])]
    (by decide +kernel) ⟨d1653 lb,trivial⟩

private theorem d1523 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39795847044546155614132301 :=
  GapBounds.node lb full 0x39795847044546155614132301 2 [(0x24,0x896857342312,0x7978252434480447264656341201)] [] [(0x25,16,17,true,[3]),(0x35,16,17,true,[5]),(0x36,16,17,false,[5]),(0x38,16,17,false,[5]),(0x45,16,17,true,[3]),(0x57,16,17,true,[3]),(0x68,8,8,false,[5])]
    (by decide +kernel) ⟨d1658 lb,trivial⟩

private theorem d1522 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x59455847044546155614132301 :=
  GapBounds.node lb full 0x59455847044546155614132301 2 [] [] [(0x25,16,18,true,[3,6]),(0x36,0,18,false,[5]),(0x37,8,8,true,[7]),(0x38,0,18,false,[5]),(0x39,0,18,false,[5]),(0x67,8,8,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,16,17,true,[3,8]),(0x79,16,17,true,[3,9]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) trivial

private theorem d1521 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39385847044546155614132301 :=
  GapBounds.node lb full 0x39385847044546155614132301 2 [(0x25,0x69462312,0x6768377807792778265624341201),(0x35,0x89796723,0x4914482449044827264656341201)] [] [(0x24,18,24,true,[9]),(0x34,18,24,true,[9]),(0x45,18,24,true,[9]),(0x67,16,18,true,[7]),(0x69,18,24,false,[4]),(0x79,18,24,false,[4])]
    (by decide +kernel) ⟨d1640 lb,d1653 lb,trivial⟩

private theorem d1520 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x59255847044546155614132301 :=
  GapBounds.node lb full 0x59255847044546155614132301 3 [(0x36,0x796956,0x3989672669066816674514132301),(0x38,0x89786856,0x3989672669066816674514132301),(0x79,0x8979,0x7858255747044546155614132301)] [] [(0x37,8,8,true,[7]),(0x39,4,4,true,[9]),(0x45,16,17,true,[3,7]),(0x67,2,2,true,[7]),(0x68,8,8,false,[]),(0x69,0,0,true,[9]),(0x78,2,2,true,[8]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1661 lb,d1661 lb,d1671 lb,trivial⟩

private theorem d1519 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89255747044546155614132301 :=
  GapBounds.node lb full 0x89255747044546155614132301 3 [(0x36,0x89786958,0x3989672669066816674514132301),(0x37,0x8979675846,0x7989672669066816674514132301),(0x69,0,0x6989255747044546155614132301),(0x79,0,0x7989255747044546155614132301)] [] [(0x35,16,17,true,[5,7]),(0x39,4,4,true,[9]),(0x48,18,24,true,[3,9]),(0x56,2,2,false,[]),(0x57,2,2,false,[]),(0x59,0,0,true,[9]),(0x67,2,2,true,[7])]
    (by decide +kernel) ⟨d1661 lb,d1663 lb,d1672 lb,d1673 lb,trivial⟩

private theorem d1518 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x58255747044546155614132301 :=
  GapBounds.node lb full 0x58255747044546155614132301 3 [(0x36,0x89796956,0x3989672669066816674514132301),(0x37,0x89795624,0x3989674669066816674514132301),(0x38,0x89564624,0x3989674669066816674514132301),(0x78,0,0x7858255747044546155614132301)] [] [(0x39,16,17,true,[7,9]),(0x45,16,17,true,[3,7]),(0x67,2,2,true,[7]),(0x68,0,0,true,[8]),(0x69,16,18,true,[3,9]),(0x79,2,2,true,[9]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1661 lb,d1667 lb,d1667 lb,d1671 lb,trivial⟩

private theorem d1517 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x37255747044546155614132301 :=
  GapBounds.node lb full 0x37255747044546155614132301 3 [(0x58,0x89795624,0x3989674669066816674514132301),(0x59,0x795624,0x3989674669066816674514132301),(0x89,0x8979675846,0x7989672669066816674514132301)] [] [(0x35,16,17,true,[5]),(0x36,2,2,true,[6]),(0x38,16,17,true,[8]),(0x39,16,17,true,[9]),(0x56,2,2,false,[]),(0x68,16,18,true,[8]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1667 lb,d1667 lb,d1663 lb,trivial⟩

private theorem d1516 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48572447044546155614132301 :=
  GapBounds.node lb full 0x48572447044546155614132301 3 [(0x36,0,0x3648572447044546155614132301),(0x37,0x67,0x3648572447044546155614132301),(0x68,0x895635,0x3989672669066816674514132301),(0x78,0x89675635,0x3989672669066816674514132301)] [] [(0x35,16,17,true,[5,7]),(0x38,16,17,true,[7,8]),(0x39,16,17,true,[7,9]),(0x45,18,19,true,[3,8]),(0x58,18,19,true,[3,8]),(0x59,18,19,true,[3,8]),(0x67,2,2,true,[7]),(0x69,7,7,true,[9]),(0x79,2,2,true,[9]),(0x89,18,19,true,[3,9])]
    (by decide +kernel) ⟨d1670 lb,d1670 lb,d1661 lb,d1661 lb,trivial⟩

private theorem d1515 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x78452447044546155614132301 :=
  GapBounds.node lb full 0x78452447044546155614132301 3 [(0x36,0x79685746392312,0x6768377807792778265624341201)] [] [(0x34,2,2,false,[3]),(0x35,7,7,true,[5]),(0x38,4,23,false,[4]),(0x39,16,17,true,[8,9]),(0x47,16,17,true,[3,8]),(0x48,2,2,false,[]),(0x49,16,17,true,[3,8]),(0x56,16,18,true,[3,6]),(0x58,4,23,false,[4]),(0x59,18,19,true,[3,9]),(0x68,4,23,false,[4]),(0x69,7,7,true,[9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1640 lb,trivial⟩

private theorem d1514 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39387858473646155614132301 :=
  GapBounds.node lb full 0x39387858473646155614132301 0 [(3,0,0x339387858473646155614132301),(4,0x5745342312,0x4948780779277846265624341201),(5,0x47342312,0x4948780779277846265624341201),(0x23,0x1202,0x339387858473646155614132301),(0x24,0x5745341303,0x4948780779277846265624341201),(0x25,0x47341303,0x4948780779277846265624341201),(0x34,0x231202,0x339387858473646155614132301),(0x35,0x231202,0x339387858473646155614132301),(0x37,0x231202,0x339387858473646155614132301),(0x45,0x574534251303,0x4948780779277846265624341201)] [] [(0x79,16,18,false,[])]
    (by decide +kernel) ⟨d1669 lb,d1639 lb,d1639 lb,d1669 lb,d1639 lb,d1639 lb,d1669 lb,d1669 lb,d1669 lb,d1639 lb,trivial⟩

private theorem d1513 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x59894504473646155614132301 :=
  GapBounds.node lb full 0x59894504473646155614132301 2 [] [] [(0x24,2,2,true,[9]),(0x25,2,2,true,[9]),(0x34,0,0,false,[3]),(0x35,16,17,true,[5,9]),(0x37,16,18,true,[7]),(0x39,2,2,false,[2]),(0x45,16,24,true,[9]),(0x47,0,0,false,[]),(0x48,16,24,true,[9]),(0x57,0,18,false,[4,5]),(0x79,2,2,false,[2])]
    (by decide +kernel) trivial

private theorem d1512 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48894504473646155614132301 :=
  GapBounds.node lb full 0x48894504473646155614132301 2 [(0x57,0x695635,0x3989674669066816674514132301)] [] [(0x35,16,18,true,[5]),(0x37,8,8,true,[7]),(0x38,16,18,true,[8]),(0x39,4,4,true,[9]),(0x58,8,8,false,[]),(0x59,16,24,true,[9]),(0x78,7,8,false,[7]),(0x79,16,24,true,[9]),(0x89,8,8,false,[8])]
    (by decide +kernel) ⟨d1667 lb,trivial⟩

private theorem d1511 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89574504473646155614132301 :=
  GapBounds.node lb full 0x89574504473646155614132301 2 [(0x24,0x8978695848,0x3989672669066816674514132301),(0x25,0x685946,0x3867782669066816674514132301),(0x48,0x695635,0x3989674669066816674514132301),(0x49,0x685649392512,0x6768377807792778265624341201),(0x58,0x69564624,0x5989672669066816674514132301)] [] [(0x34,0,0,false,[3]),(0x35,16,18,true,[5]),(0x37,16,17,true,[7]),(0x39,4,4,true,[9]),(0x45,0,0,false,[]),(0x59,0,18,false,[4,5]),(0x79,18,24,false,[4,5])]
    (by decide +kernel) ⟨d1661 lb,d1665 lb,d1667 lb,d1640 lb,d1662 lb,trivial⟩

private theorem d1510 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x25574504473646155614132301 :=
  GapBounds.node lb full 0x25574504473646155614132301 3 [(0x48,0x34,0x1557252434480447264656341201),(0x49,0x34,0x1557252434480447264656341201),(0x58,0x685946392312,0x6768377807792778265624341201),(0x59,0x89685946392312,0x6768377807792778265624341201),(0x89,0x685946,0x3867782669066816674514132301)] [] [(0x34,0,0,false,[3]),(0x35,16,18,true,[5]),(0x37,2,2,true,[7]),(0x38,16,18,true,[8]),(0x39,16,18,true,[9]),(0x45,0,0,false,[]),(0x57,2,2,false,[]),(0x78,2,2,true,[8]),(0x79,2,2,true,[9])]
    (by decide +kernel) ⟨d1657 lb,d1657 lb,d1640 lb,d1640 lb,d1665 lb,trivial⟩

private theorem d1509 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x59055878453646155614132301 :=
  GapBounds.node lb full 0x59055878453646155614132301 2 [(0x24,0x79685645392312,0x6768377807792778265624341201),(0x25,0,0x2559055878453646155614132301),(0x45,0x786857453625,0x1669687807792778265624341201),(0x47,0x8978685649392512,0x6768377807792778265624341201),(0x57,0x895737,0x1227294934480447264656341201)] [] [(0x34,4,4,false,[]),(0x38,18,23,false,[4,5]),(0x39,16,18,true,[9]),(0x49,4,4,false,[4]),(0x89,18,23,false,[4,5])]
    (by decide +kernel) ⟨d1640 lb,d1668 lb,d1643 lb,d1640 lb,d1659 lb,trivial⟩

private theorem d1508 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89794778453646155614132301 :=
  GapBounds.node lb full 0x89794778453646155614132301 0 [] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x35,16,18,false,[7]),(0x37,16,18,true,[7]),(0x38,4,4,true,[8]),(0x39,16,18,false,[7]),(0x58,16,18,false,[5,7]),(0x59,16,23,true,[9])]
    (by decide +kernel) trivial

private theorem d1507 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x59487804453646155614132301 :=
  GapBounds.node lb full 0x59487804453646155614132301 2 [(0x24,0x79685645392312,0x6768377807792778265624341201)] [] [(0x25,16,23,true,[8]),(0x34,0,0,false,[3]),(0x38,16,23,false,[5]),(0x39,16,18,true,[9]),(0x45,16,23,true,[8]),(0x49,0,0,false,[]),(0x57,16,23,true,[8]),(0x89,16,23,false,[5])]
    (by decide +kernel) ⟨d1640 lb,trivial⟩

private theorem d1506 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x67565958786816674514132301 :=
  GapBounds.node lb full 0x67565958786816674514132301 0 [] [] [(6,16,18,true,[3]),(0x26,16,18,true,[3]),(0x36,4,4,true,[6]),(0x37,16,18,false,[6]),(0x39,16,18,false,[6]),(0x46,16,18,true,[3]),(0x69,6,6,false,[]),(0x79,16,18,false,[6])]
    (by decide +kernel) trivial

private theorem d1505 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x67363938786816674514132301 :=
  GapBounds.node lb full 0x67363938786816674514132301 0 [] [] [(6,16,18,true,[5]),(0x26,16,18,true,[5]),(0x46,16,18,true,[5]),(0x56,6,6,false,[5]),(0x57,16,18,false,[6]),(0x59,16,18,false,[6]),(0x69,6,6,false,[]),(0x79,16,18,false,[6])]
    (by decide +kernel) trivial

private theorem d1504 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x47343938786816674514132301 :=
  GapBounds.node lb full 0x47343938786816674514132301 0 [(6,0x79685823,0x4914482449044827264656341201),(0x26,0x796858231303,0x4914482449044827264656341201)] [] [(4,16,18,true,[5]),(0x24,16,18,true,[5]),(0x45,4,4,false,[4]),(0x46,16,18,true,[5]),(0x49,4,4,false,[]),(0x57,16,18,false,[4]),(0x59,16,18,false,[4]),(0x79,16,22,true,[9])]
    (by decide +kernel) ⟨d1653 lb,d1653 lb,trivial⟩

private theorem d1503 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79363878466816674514132301 :=
  GapBounds.node lb full 0x79363878466816674514132301 0 [(3,0x786758453523,0x4914482449044827264656341201),(0x23,0x7867584535231303,0x4914482449044827264656341201)] [] [(7,16,18,true,[5]),(0x27,16,18,true,[5]),(0x35,6,6,false,[]),(0x37,16,18,true,[5]),(0x39,6,6,false,[3]),(0x56,16,18,false,[7]),(0x59,16,18,false,[7]),(0x69,9,9,false,[7])]
    (by decide +kernel) ⟨d1653 lb,d1653 lb,trivial⟩

private theorem d1502 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x59797869466816674514132301 :=
  GapBounds.node lb full 0x59797869466816674514132301 0 [(6,0x78683524,0x3989672669066816674514132301),(0x26,0x786835241404,0x3989672669066816674514132301)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x38,16,18,false,[7]),(0x57,16,18,false,[5]),(0x58,20,21,true,[8])]
    (by decide +kernel) ⟨d1661 lb,d1661 lb,trivial⟩

private theorem d1501 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x58797869466816674514132301 :=
  GapBounds.node lb full 0x58797869466816674514132301 0 [(6,0x8978683524,0x3989672669066816674514132301),(0x26,0x89786835241404,0x3989672669066816674514132301)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x39,16,18,false,[7]),(0x57,16,18,false,[5]),(0x59,20,21,true,[9])]
    (by decide +kernel) ⟨d1661 lb,d1661 lb,trivial⟩

private theorem d1500 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39797869466816674514132301 :=
  GapBounds.node lb full 0x39797869466816674514132301 0 [(6,0x786835,0x3989674669066816674514132301),(0x26,0x7868351202,0x3989674669066816674514132301)] [] [(7,16,18,true,[5]),(0x27,16,18,true,[5]),(0x35,6,6,true,[5]),(0x37,16,18,false,[3]),(0x38,20,21,true,[5,8]),(0x57,16,18,false,[5]),(0x58,16,18,false,[7])]
    (by decide +kernel) ⟨d1667 lb,d1667 lb,trivial⟩

private theorem d1499 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79387869466816674514132301 :=
  GapBounds.node lb full 0x79387869466816674514132301 0 [(6,0x89786835,0x3989674669066816674514132301),(0x26,0x897868351202,0x3989674669066816674514132301),(0x36,0x78675845251303,0x4914482449044827264656341201)] [] [(7,16,18,true,[5]),(0x27,16,18,true,[5]),(0x35,6,6,true,[5]),(0x37,16,18,false,[3]),(0x39,20,21,true,[5,9]),(0x57,16,18,false,[5]),(0x59,16,18,false,[7])]
    (by decide +kernel) ⟨d1667 lb,d1667 lb,d1653 lb,trivial⟩

private theorem d1498 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x38783969466816674514132301 :=
  GapBounds.node lb full 0x38783969466816674514132301 0 [] [] [(6,0,0,true,[8]),(0x26,2,2,true,[8]),(0x35,20,20,true,[5,8]),(0x36,16,22,true,[8]),(0x37,22,23,true,[7,8]),(0x57,20,20,true,[7,8]),(0x58,0,0,false,[0])]
    (by decide +kernel) trivial

private theorem d1497 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x37783969466816674514132301 :=
  GapBounds.node lb full 0x37783969466816674514132301 0 [(6,0x89786757473712,0x7978252434480447264656341201),(0x26,0x89786757473701,0x7978252434480447264656341201)] [] [(3,16,18,true,[5]),(0x23,16,18,true,[5]),(0x35,16,18,true,[5]),(0x36,16,18,true,[5]),(0x57,16,18,false,[3]),(0x58,16,18,false,[3]),(0x78,22,23,true,[7,8])]
    (by decide +kernel) ⟨d1658 lb,d1658 lb,trivial⟩

private theorem d1496 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79565878066816674514132301 :=
  GapBounds.node lb full 0x79565878066816674514132301 2 [(0x25,0x78674838,0x4914482449044827264656341201),(0x45,0x79693412,0x6768377807792778265624341201)] [] [(0x27,16,18,true,[3]),(0x35,6,6,false,[]),(0x36,16,18,false,[7]),(0x39,16,18,false,[7]),(0x47,16,18,true,[3]),(0x57,16,18,true,[3]),(0x59,6,6,false,[5]),(0x69,20,22,true,[9])]
    (by decide +kernel) ⟨d1653 lb,d1640 lb,trivial⟩

private theorem d1495 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x46397969066816674514132301 :=
  GapBounds.node lb full 0x46397969066816674514132301 2 [(0x68,0x78,0x3989674669066816674514132301),(0x78,0x786835,0x3989674669066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,16,17,true,[6]),(0x37,16,17,true,[7]),(0x38,5,5,true,[8]),(0x56,9,9,false,[]),(0x57,16,18,true,[7]),(0x58,9,9,true,[8]),(0x67,9,9,false,[6])]
    (by decide +kernel) ⟨d1667 lb,d1667 lb,trivial⟩

private theorem d1494 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x59797869066816674514132301 :=
  GapBounds.node lb full 0x59797869066816674514132301 2 [(0x26,0x89,0x7958782669066816674514132301),(0x46,0x78683524,0x3989672669066816674514132301)] [] [(0x27,16,18,true,[3]),(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x38,16,18,false,[7]),(0x47,16,18,true,[3]),(0x57,16,18,false,[5]),(0x58,16,17,true,[3,8])]
    (by decide +kernel) ⟨d1664 lb,d1661 lb,trivial⟩

private theorem d1493 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x46797869066816674514132301 :=
  GapBounds.node lb full 0x46797869066816674514132301 2 [(0x38,0x89786835,0x3989674669066816674514132301),(0x39,0x786835,0x3989674669066816674514132301),(0x58,0x8978683524,0x3989672669066816674514132301),(0x59,0x78683524,0x3989672669066816674514132301)] [] [(0x27,16,18,true,[3,5]),(0x35,6,6,true,[5]),(0x36,16,17,true,[6,9]),(0x37,4,4,true,[7]),(0x56,9,9,false,[]),(0x57,16,18,true,[3,7]),(0x67,6,6,false,[6]),(0x68,18,22,true,[3,8]),(0x69,5,5,false,[]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1667 lb,d1667 lb,d1661 lb,d1661 lb,trivial⟩

private theorem d1492 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x39797869066816674514132301 :=
  GapBounds.node lb full 0x39797869066816674514132301 2 [(0x26,0x7868,0x3989672669066816674514132301),(0x46,0x786835,0x3989674669066816674514132301)] [] [(0x27,16,18,true,[5]),(0x35,6,6,true,[5]),(0x37,16,17,true,[7]),(0x38,16,17,true,[8]),(0x47,16,18,true,[5]),(0x57,16,18,false,[5]),(0x58,16,18,false,[7])]
    (by decide +kernel) ⟨d1661 lb,d1667 lb,trivial⟩

private theorem d1491 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x38797869066816674514132301 :=
  GapBounds.node lb full 0x38797869066816674514132301 2 [(0x26,0x897868,0x3989672669066816674514132301),(0x46,0x89786835,0x3989674669066816674514132301)] [] [(0x27,16,18,true,[5]),(0x35,6,6,true,[5]),(0x37,16,17,true,[9]),(0x39,16,17,true,[9]),(0x47,16,18,true,[5]),(0x57,16,18,false,[5]),(0x59,16,18,false,[7])]
    (by decide +kernel) ⟨d1661 lb,d1667 lb,trivial⟩

private theorem d1490 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79587869066816674514132301 :=
  GapBounds.node lb full 0x79587869066816674514132301 2 [(0x26,0,0x7958782669066816674514132301),(0x46,0x8978683524,0x3989672669066816674514132301),(0x56,0x7969453412,0x6768377807792778265624341201)] [] [(0x27,16,18,true,[3]),(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x39,16,18,false,[7]),(0x47,16,18,true,[3]),(0x57,16,18,false,[5]),(0x59,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1664 lb,d1661 lb,d1640 lb,trivial⟩

private theorem d1489 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x59587869066816674514132301 :=
  GapBounds.node lb full 0x59587869066816674514132301 2 [] [] [(0x25,2,2,true,[9]),(0x26,2,2,true,[9]),(0x35,16,17,true,[5,9]),(0x37,4,4,true,[7]),(0x39,2,2,false,[2]),(0x46,20,22,true,[9]),(0x56,20,22,true,[9]),(0x57,20,25,true,[9]),(0x79,2,2,false,[2])]
    (by decide +kernel) trivial

private theorem d1488 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89674669066816674514132301 :=
  GapBounds.node lb full 0x89674669066816674514132301 2 [(0x37,0,0x8937674669066816674514132301),(0x39,0,0x3989674669066816674514132301),(0x59,0x3524,0x3989672669066816674514132301),(0x79,0x3726,0x3989674669066816674514132301)] [] [(0x26,18,24,true,[3,9]),(0x35,6,6,true,[5]),(0x36,16,17,true,[6,9]),(0x38,4,4,true,[8]),(0x56,5,5,false,[5]),(0x57,8,8,true,[7]),(0x58,16,18,true,[3,8]),(0x68,6,6,false,[6]),(0x69,5,5,false,[]),(0x78,20,21,true,[5,8])]
    (by decide +kernel) ⟨d1666 lb,d1667 lb,d1661 lb,d1667 lb,trivial⟩

private theorem d1487 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x37674669066816674514132301 :=
  GapBounds.node lb full 0x37674669066816674514132301 2 [(0x26,0x6734,0x1557252434480447264656341201),(0x89,0,0x8937674669066816674514132301)] [] [(0x35,8,8,true,[5]),(0x36,16,18,true,[5]),(0x38,18,22,true,[8]),(0x39,18,22,true,[9]),(0x56,5,5,false,[5]),(0x58,9,9,true,[8]),(0x59,16,18,true,[9]),(0x68,0,18,false,[6]),(0x69,5,5,false,[])]
    (by decide +kernel) ⟨d1657 lb,d1666 lb,trivial⟩

private theorem d1486 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79782669066816674514132301 :=
  GapBounds.node lb full 0x79782669066816674514132301 3 [(0x38,0x897868,0x3989672669066816674514132301),(0x39,0x7868,0x3989672669066816674514132301),(0x58,0,0x7958782669066816674514132301),(0x59,0x89,0x7958782669066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x47,16,18,true,[3,5]),(0x56,16,18,true,[3,6]),(0x57,16,18,true,[3,7]),(0x67,6,6,false,[6]),(0x68,18,22,true,[3,8]),(0x69,2,2,false,[]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1661 lb,d1661 lb,d1664 lb,d1664 lb,trivial⟩

private theorem d1485 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x67782669066816674514132301 :=
  GapBounds.node lb full 0x67782669066816674514132301 3 [(0x38,0,0x3867782669066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,2,2,false,[3]),(0x37,4,4,true,[7]),(0x39,4,4,true,[9]),(0x46,16,18,true,[3,5]),(0x56,16,18,true,[3,6]),(0x57,0,20,false,[6]),(0x58,0,20,false,[6]),(0x59,2,2,true,[9]),(0x69,2,2,false,[]),(0x78,0,2,false,[]),(0x79,18,19,true,[3,9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1665 lb,trivial⟩

private theorem d1484 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x58782669066816674514132301 :=
  GapBounds.node lb full 0x58782669066816674514132301 3 [(0x79,0,0x7958782669066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x39,4,4,true,[9]),(0x56,2,2,false,[5]),(0x57,16,18,true,[3]),(0x59,2,2,true,[9]),(0x67,0,20,false,[6]),(0x69,2,2,false,[])]
    (by decide +kernel) ⟨d1664 lb,trivial⟩

private theorem d1483 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89672669066816674514132301 :=
  GapBounds.node lb full 0x89672669066816674514132301 3 [(0x39,0,0x3989672669066816674514132301),(0x57,0x8978675645392312,0x3669687807792778265624341201),(0x59,0,0x5989672669066816674514132301),(0x79,0,0x7989672669066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x46,20,24,true,[5,9]),(0x56,2,2,false,[5]),(0x58,16,18,true,[3,8]),(0x68,6,6,false,[6]),(0x69,2,2,false,[]),(0x78,18,19,true,[3,8])]
    (by decide +kernel) ⟨d1661 lb,d1644 lb,d1662 lb,d1663 lb,trivial⟩

private theorem d1482 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x46672669066816674514132301 :=
  GapBounds.node lb full 0x46672669066816674514132301 3 [(0x57,0x6734,0x1557252434480447264656341201)] [] [(0x35,6,6,true,[5]),(0x36,16,18,true,[5,6]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x39,4,4,true,[9]),(0x56,16,18,true,[3,6]),(0x58,9,9,true,[8]),(0x59,2,2,true,[9]),(0x67,5,5,false,[]),(0x68,20,21,true,[5,8]),(0x69,20,21,true,[5,9]),(0x78,5,5,true,[8]),(0x79,5,5,true,[9]),(0x89,20,24,true,[5,9])]
    (by decide +kernel) ⟨d1657 lb,trivial⟩

private theorem d1481 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x67232747794804474656341201 :=
  GapBounds.node lb full 0x67232747794804474656341201 1 [] [] [(0x36,16,19,true,[6]),(0x38,16,17,true,[8]),(0x39,18,21,true,[6]),(0x68,16,17,true,[8]),(0x69,0,0,true,[9]),(0x89,16,17,true,[9])]
    (by decide +kernel) trivial

private theorem d1480 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x29797849344804474656341201 :=
  GapBounds.node lb full 0x29797849344804474656341201 1 [(0x14,0x89796959452912,0x6768377807792778265624341201),(0x17,0x896756473626,0x1669687807792778265624341201),(0x45,0x8968472713,0x4914482449044827264656341201),(0x47,0x8946352615,0x1669687807792778265624341201),(0x57,0x896756472613,0x1669687807792778244656341201)] [] [(0x26,16,21,false,[4,7]),(0x27,7,7,false,[2]),(0x28,16,17,true,[8]),(0x67,7,7,false,[]),(0x68,16,21,false,[4,7])]
    (by decide +kernel) ⟨d1640 lb,d1643 lb,d1653 lb,d1643 lb,d1649 lb,trivial⟩

private theorem d1479 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x28797849344804474656341201 :=
  GapBounds.node lb full 0x28797849344804474656341201 1 [(0x14,0x796959452912,0x6768377807792778265624341201),(0x17,0x7959462912,0x6768377807792778265624341201),(0x45,0x68472713,0x4914482449044827264656341201),(0x47,0x796949392915,0x6768377807792778265624341201),(0x57,0x68572713,0x4914482449044827264656341201)] [] [(0x26,16,21,false,[4,7]),(0x27,7,7,false,[2]),(0x29,16,17,true,[9]),(0x67,7,7,false,[]),(0x69,16,21,false,[4,7])]
    (by decide +kernel) ⟨d1640 lb,d1640 lb,d1653 lb,d1640 lb,d1653 lb,trivial⟩

private theorem d1478 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x17797849344804474656341201 :=
  GapBounds.node lb full 0x17797849344804474656341201 2 [(0x26,0x78583828,0x4914482449044827264656341201),(0x28,0x7959462912,0x6768377807792778265624341201),(0x29,0x896756473626,0x1669687807792778265624341201),(0x68,0x7867583828,0x4914482449044827264656341201),(0x69,0x8957473424,0x1669687807792778244656341201)] [] [(0x27,16,17,true,[7,8]),(0x45,16,21,true,[2,6]),(0x47,16,21,true,[2,6]),(0x67,0,0,true,[7]),(0x78,2,2,false,[]),(0x79,2,2,false,[]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1653 lb,d1640 lb,d1643 lb,d1653 lb,d1649 lb,trivial⟩

private theorem d1477 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x29894549344804474656341201 :=
  GapBounds.node lb full 0x29894549344804474656341201 1 [(0x26,0x893424,0x4837780779277846265624341201),(0x57,0x897968573424,0x7978252434480447264656341201),(0x78,0x8968472713,0x4914482449044827264656341201)] [] [(0x25,16,17,true,[5]),(0x27,16,17,true,[7]),(0x28,16,17,true,[8]),(0x56,0,0,false,[]),(0x58,8,8,false,[5]),(0x67,7,7,false,[]),(0x68,7,7,true,[8])]
    (by decide +kernel) ⟨d1638 lb,d1658 lb,d1653 lb,trivial⟩

private theorem d1476 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89574549344804474656341201 :=
  GapBounds.node lb full 0x89574549344804474656341201 1 [(0x26,0x685649392915,0x6768377807792778265624341201),(0x27,0x78675649392915,0x6768377807792778265624341201),(0x29,0x897968573424,0x7978252434480447264656341201),(0x69,0x8969563424,0x6768377807792778265624341201),(0x79,0x897967563424,0x6768377807792778265624341201)] [] [(0x15,16,17,true,[2,9]),(0x25,5,5,false,[2]),(0x28,16,17,true,[8,9]),(0x58,16,17,true,[2,9]),(0x59,5,5,false,[]),(0x67,19,20,true,[7,9]),(0x68,7,7,true,[8]),(0x78,19,21,true,[6,8])]
    (by decide +kernel) ⟨d1640 lb,d1640 lb,d1658 lb,d1640 lb,d1640 lb,trivial⟩

private theorem d1475 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48791449344804474656341201 :=
  GapBounds.node lb full 0x48791449344804474656341201 2 [(0x26,0x897968462912,0x6768377807792778265624341201),(0x29,0x897959462912,0x6768377807792778265624341201),(0x68,0x7969473626,0x1669687807792778265624341201),(0x69,0x8968573727,0x4914482449044827264656341201),(0x89,0x896756473626,0x1669687807792778265624341201)] [] [(0x24,3,3,false,[]),(0x27,16,17,true,[7,8]),(0x28,16,17,true,[2,8]),(0x45,19,21,true,[6,9]),(0x46,7,7,true,[6]),(0x47,19,21,true,[6,9]),(0x49,2,2,false,[]),(0x67,7,7,false,[]),(0x78,16,17,true,[2,8])]
    (by decide +kernel) ⟨d1640 lb,d1640 lb,d1643 lb,d1653 lb,d1643 lb,trivial⟩

private theorem d1474 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79781449344804474656341201 :=
  GapBounds.node lb full 0x79781449344804474656341201 2 [(0x26,0x2412,0x7978252434480447264656341201),(0x28,0x796959452912,0x6768377807792778265624341201),(0x29,0x89796959452912,0x6768377807792778265624341201),(0x68,0x7867483828,0x4914482449044827264656341201),(0x69,0x897867483828,0x4914482449044827264656341201)] [] [(0x24,3,3,false,[]),(0x27,7,7,false,[2]),(0x46,7,7,true,[6]),(0x47,16,21,true,[2,6]),(0x48,9,9,true,[8]),(0x49,2,2,false,[]),(0x57,16,21,true,[2,6]),(0x67,7,7,false,[]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1658 lb,d1640 lb,d1640 lb,d1653 lb,d1653 lb,trivial⟩

private theorem d1473 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x68481447344804474656341201 :=
  GapBounds.node lb full 0x68481447344804474656341201 2 [(0x45,0x78673424,0x1557252434480447264656341201),(0x69,0x79473626,0x1669687807792778265624341201)] [] [(0x24,16,17,true,[4]),(0x26,16,17,true,[6]),(0x27,8,8,true,[7]),(0x29,16,17,true,[9]),(0x46,0,21,false,[]),(0x47,2,2,false,[]),(0x49,2,2,false,[4]),(0x67,19,21,true,[7]),(0x79,19,21,true,[9])]
    (by decide +kernel) ⟨d1657 lb,d1643 lb,trivial⟩

private theorem d1472 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x45481447344804474656341201 :=
  GapBounds.node lb full 0x45481447344804474656341201 2 [(0x26,0x3424,0x1557252434480447264656341201),(0x68,0x78673424,0x1557252434480447264656341201)] [] [(0x25,16,17,true,[5,8]),(0x27,5,5,true,[7]),(0x28,5,5,true,[8]),(0x29,16,17,true,[8,9]),(0x56,0,21,true,[6]),(0x57,19,21,true,[6,7]),(0x58,5,5,false,[]),(0x59,21,22,true,[6,9]),(0x67,2,2,true,[7]),(0x69,0,21,true,[9]),(0x78,5,5,true,[8]),(0x79,19,21,true,[6,9]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1657 lb,d1657 lb,trivial⟩

private theorem d1471 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x57347978284804474656341201 :=
  GapBounds.node lb full 0x57347978284804474656341201 1 [] [] [(0x24,16,17,true,[4]),(0x26,7,7,true,[6]),(0x27,16,17,true,[7]),(0x29,16,17,true,[9]),(0x46,0,0,false,[]),(0x47,16,16,false,[4]),(0x49,18,21,true,[6]),(0x67,7,7,false,[]),(0x69,0,0,true,[9]),(0x79,5,5,false,[])]
    (by decide +kernel) trivial

private theorem d1470 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x47347978284804474656341201 :=
  GapBounds.node lb full 0x47347978284804474656341201 1 [] [] [(0x26,7,7,true,[6]),(0x27,16,17,true,[7]),(0x29,16,17,true,[9]),(0x67,16,19,true,[7]),(0x69,0,0,true,[9]),(0x79,18,21,true,[6])]
    (by decide +kernel) trivial

private theorem d1469 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x24297978480447264656341201 :=
  GapBounds.node lb full 0x24297978480447264656341201 1 [] [] [(0x17,16,19,true,[9]),(0x37,16,19,true,[9]),(0x47,16,19,true,[9]),(0x48,23,23,true,[8,9]),(0x49,0,0,false,[]),(0x57,16,19,true,[9]),(0x89,16,19,false,[7])]
    (by decide +kernel) trivial

private theorem d1468 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x29797834480447264656341201 :=
  GapBounds.node lb full 0x29797834480447264656341201 1 [] [] [(0x17,16,19,true,[9]),(0x24,3,3,false,[2]),(0x27,16,19,true,[9]),(0x28,23,23,true,[8,9]),(0x47,16,19,true,[9]),(0x48,3,3,false,[]),(0x49,16,19,false,[7]),(0x57,16,19,true,[9]),(0x89,16,19,false,[7])]
    (by decide +kernel) trivial

private theorem d1467 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x27477834480447264656341201 :=
  GapBounds.node lb full 0x27477834480447264656341201 1 [(0x25,0,0x2527477834480447264656341201)] [] [(0x14,16,19,true,[7]),(0x24,16,19,true,[7]),(0x28,3,3,false,[]),(0x29,3,3,false,[2]),(0x45,16,19,true,[7]),(0x49,16,19,true,[7]),(0x78,16,19,false,[4]),(0x79,16,19,false,[4]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1660 lb,trivial⟩

private theorem d1466 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x27297834480447264656341201 :=
  GapBounds.node lb full 0x27297834480447264656341201 1 [(0x47,0x89792313,0x4914482449044827264656341201),(0x89,0x89,0x4837780779277846265624341201)] [] [(0x48,3,3,false,[]),(0x49,16,19,true,[9]),(0x78,9,9,false,[]),(0x79,16,19,true,[9])]
    (by decide +kernel) ⟨d1653 lb,d1638 lb,trivial⟩

private theorem d1465 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79784934480447264656341201 :=
  GapBounds.node lb full 0x79784934480447264656341201 1 [(0x14,0x2412,0x7978252434480447264656341201),(0x17,0x78583828,0x4914482449044827264656341201),(0x27,0x782313,0x4914482449044827264656341201),(0x45,0x3424,0x7978252434480447264656341201),(0x47,0x78482813,0x4914482449044827264656341201),(0x57,0x78582813,0x4914482449044827264656341201)] [] [(0x28,16,21,false,[4,7]),(0x29,16,21,false,[4,7]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1658 lb,d1653 lb,d1653 lb,d1658 lb,d1653 lb,d1653 lb,trivial⟩

private theorem d1464 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x78294934480447264656341201 :=
  GapBounds.node lb full 0x78294934480447264656341201 1 [(0x27,0x12,0x1227294934480447264656341201)] [] [(0x14,16,21,true,[9]),(0x28,16,17,true,[8]),(0x45,16,21,true,[9]),(0x47,16,21,true,[9]),(0x79,16,21,false,[4]),(0x89,16,21,false,[4])]
    (by decide +kernel) ⟨d1659 lb,trivial⟩

private theorem d1463 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x27294934480447264656341201 :=
  GapBounds.node lb full 0x27294934480447264656341201 1 [(0x12,0,0x1227294934480447264656341201),(0x25,0x12,0x1227294934480447264656341201),(0x28,0x12,0x1227294934480447264656341201)] [] [(0x14,16,21,true,[9]),(0x24,16,21,true,[9]),(0x45,16,21,true,[9]),(0x78,16,19,true,[8,9]),(0x79,16,21,false,[4]),(0x89,16,21,false,[4])]
    (by decide +kernel) ⟨d1659 lb,d1659 lb,d1659 lb,trivial⟩

private theorem d1462 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48894734480447264656341201 :=
  GapBounds.node lb full 0x48894734480447264656341201 1 [] [] [(0x27,9,9,true,[7]),(0x28,18,21,true,[8]),(0x29,3,3,true,[9]),(0x78,9,9,false,[]),(0x79,16,17,true,[9]),(0x89,3,3,false,[])]
    (by decide +kernel) trivial

private theorem d1461 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89144734480447264656341201 :=
  GapBounds.node lb full 0x89144734480447264656341201 2 [] [] [(0x24,18,21,true,[4]),(0x27,18,21,true,[7]),(0x29,3,3,true,[9]),(0x47,2,2,false,[]),(0x49,16,17,true,[9]),(0x79,2,2,true,[9])]
    (by decide +kernel) trivial

private theorem d1460 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79782434480447264656341201 :=
  GapBounds.node lb full 0x79782434480447264656341201 1 [(0x25,0,0x7978252434480447264656341201)] [] [(0x17,16,19,true,[4]),(0x27,16,19,true,[4]),(0x28,3,3,false,[]),(0x29,3,3,false,[2]),(0x47,16,19,true,[7]),(0x48,16,19,false,[7]),(0x49,16,19,false,[7]),(0x57,16,19,true,[4]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1658 lb,trivial⟩

private theorem d1459 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x78252434480447264656341201 :=
  GapBounds.node lb full 0x78252434480447264656341201 1 [(0x48,0,0x4837780779277846265624341201),(0x59,0x897868564915,0x6768377807792778265624341201),(0x79,0,0x7978252434480447264656341201)] [] [(0x45,5,5,false,[]),(0x47,16,19,true,[7]),(0x49,16,19,true,[9]),(0x57,5,5,false,[5]),(0x58,16,17,true,[8]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1638 lb,d1640 lb,d1658 lb,trivial⟩

private theorem d1458 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x57252434480447264656341201 :=
  GapBounds.node lb full 0x57252434480447264656341201 1 [(0x15,0,0x1557252434480447264656341201),(0x89,0x68564915,0x6768377807792778265624341201)] [] [(0x45,5,5,false,[]),(0x47,16,19,true,[7]),(0x48,16,19,true,[8]),(0x49,16,19,true,[9]),(0x58,5,5,false,[5]),(0x59,5,5,false,[5]),(0x78,19,21,true,[8]),(0x79,19,21,true,[9])]
    (by decide +kernel) ⟨d1657 lb,d1640 lb,trivial⟩

private theorem d1457 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79243428480447264656341201 :=
  GapBounds.node lb full 0x79243428480447264656341201 1 [] [] [(0x12,18,21,true,[8]),(0x25,18,21,true,[8]),(0x27,18,21,true,[8]),(0x29,18,21,true,[8]),(0x48,3,3,false,[]),(0x49,16,17,true,[8,9]),(0x89,18,21,false,[2])]
    (by decide +kernel) trivial

private theorem d1456 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x47243428480447264656341201 :=
  GapBounds.node lb full 0x47243428480447264656341201 1 [(0x14,0,0x1447243428480447264656341201)] [] [(0x12,18,21,true,[8]),(0x24,18,21,true,[8]),(0x25,18,21,true,[8]),(0x29,18,21,true,[8]),(0x48,3,3,false,[]),(0x49,3,3,false,[4]),(0x78,18,21,false,[2]),(0x79,16,17,true,[8,9]),(0x89,3,3,true,[9])]
    (by decide +kernel) ⟨d1656 lb,trivial⟩

private theorem d1455 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x47792928480447264656341201 :=
  GapBounds.node lb full 0x47792928480447264656341201 1 [] [] [(0x12,2,2,true,[9]),(0x23,19,21,true,[9]),(0x25,19,21,true,[9]),(0x27,19,21,true,[9]),(0x78,9,9,false,[2]),(0x79,0,0,false,[]),(0x89,2,2,false,[1])]
    (by decide +kernel) trivial

private theorem d1454 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x79342928480447264656341201 :=
  GapBounds.node lb full 0x79342928480447264656341201 1 [] [] [(0x12,2,2,true,[9]),(0x24,19,21,true,[9]),(0x25,19,21,true,[9]),(0x27,19,21,true,[9]),(0x47,3,3,false,[4]),(0x48,3,3,false,[]),(0x49,2,2,false,[1]),(0x78,3,3,true,[8]),(0x89,2,2,false,[1])]
    (by decide +kernel) trivial

private theorem d1453 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x29797848270447264656341201 :=
  GapBounds.node lb full 0x29797848270447264656341201 1 [(0x12,0x4712,0x4948780779277846265624341201),(0x17,0x472412,0x4948780779277846265624341201),(0x23,0x47,0x4948780779277846265624341201),(0x24,0x47,0x4948780779277846265624341201),(0x25,0x47,0x4948780779277846265624341201),(0x27,0x47,0x4948780779277846265624341201),(0x34,0x3424,0x7889492448270447264656341201),(0x37,0x57473424,0x4948780779277846265624341201),(0x45,0x24,0x7889492448270447264656341201),(0x47,0x24,0x4948780779277846265624341201),(0x57,0x574724,0x4948780779277846265624341201)] [] []
    (by decide +kernel) ⟨d1639 lb,d1639 lb,d1639 lb,d1639 lb,d1639 lb,d1639 lb,d1655 lb,d1639 lb,d1655 lb,d1639 lb,d1639 lb,trivial⟩

private theorem d1452 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89493448270447264656341201 :=
  GapBounds.node lb full 0x89493448270447264656341201 1 [(0x28,0x782313,0x4914482449044827264656341201)] [] [(0x14,16,21,true,[7]),(0x24,16,21,true,[7]),(0x29,16,17,true,[9]),(0x45,16,21,true,[7]),(0x78,16,21,false,[4]),(0x79,16,21,false,[4])]
    (by decide +kernel) ⟨d1653 lb,trivial⟩

private theorem d1451 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x29493448270447264656341201 :=
  GapBounds.node lb full 0x29493448270447264656341201 1 [(0x12,0x7823,0x4914482449044827264656341201),(0x25,0x782313,0x4914482449044827264656341201),(0x28,0x782313,0x4914482449044827264656341201)] [] [(0x14,16,21,true,[7]),(0x24,16,21,true,[7]),(0x45,16,21,true,[7]),(0x78,16,21,false,[4]),(0x79,16,21,false,[4]),(0x89,16,19,true,[7,9])]
    (by decide +kernel) ⟨d1653 lb,d1653 lb,d1653 lb,trivial⟩

private theorem d1450 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x89492448270447264656341201 :=
  GapBounds.node lb full 0x89492448270447264656341201 1 [(0x14,0,0x8914492448270447264656341201),(0x34,0x2313,0x8914492448270447264656341201),(0x45,0x342313,0x8914492448270447264656341201),(0x78,0,0x7889492448270447264656341201)] [(0x79,0x68574734241202,0x69454979482778265624341201)] []
    (by decide +kernel) ⟨d1654 lb,d1654 lb,d1654 lb,d1655 lb,trivial⟩

private theorem d1449 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x14492448270447264656341201 :=
  GapBounds.node lb full 0x14492448270447264656341201 3 [(0x48,0x8978,0x4914482449044827264656341201),(0x78,0x2312,0x4837780779277846265624341201),(0x79,0x892312,0x4837780779277846265624341201),(0x89,0,0x8914492448270447264656341201)] [] [(0x47,8,8,true,[7]),(0x49,2,2,false,[])]
    (by decide +kernel) ⟨d1653 lb,d1638 lb,d1638 lb,d1654 lb,trivial⟩

private theorem d1448 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x47798924270447264656341201 :=
  GapBounds.node lb full 0x47798924270447264656341201 1 [] [(0x12,0x685646341402,0x67694549482778265624341201),(0x14,0x685636261402,0x67694549482778265624341201),(0x23,0x68564634241202,0x67694549482778265624341201),(0x24,0x68564634241202,0x67694549482778265624341201),(0x25,0x68564634241202,0x67694549482778265624341201),(0x28,0x68564634241202,0x67694549482778265624341201),(0x34,0x68564634261202,0x67694549482778265624341201),(0x45,0x685636261202,0x67694549482778265624341201),(0x48,0x685636261202,0x67694549482778265624341201)] []
    (by decide +kernel) trivial

private theorem d1447 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x34498924270447264656341201 :=
  GapBounds.node lb full 0x34498924270447264656341201 1 [] [] [(0x12,16,24,true,[9]),(0x24,16,24,true,[9]),(0x25,16,24,true,[9]),(0x28,16,24,true,[9]),(0x47,23,23,true,[7,9]),(0x49,3,3,false,[]),(0x79,16,24,false,[2])]
    (by decide +kernel) trivial

private theorem d1446 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x49344824270447264656341201 :=
  GapBounds.node lb full 0x49344824270447264656341201 1 [(0x12,0x7823,0x4914482449044827264656341201),(0x25,0x782313,0x4914482449044827264656341201),(0x29,0x782313,0x4914482449044827264656341201)] [] [(0x14,16,21,true,[7]),(0x24,16,21,true,[7]),(0x45,16,21,true,[7]),(0x78,16,21,false,[4]),(0x79,16,21,false,[4]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1653 lb,d1653 lb,d1653 lb,trivial⟩

private theorem d1445 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48893449044827264656341201 :=
  GapBounds.node lb full 0x48893449044827264656341201 1 [] [] [(0x14,16,19,true,[7]),(0x24,16,19,true,[7]),(0x45,16,19,true,[7]),(0x47,16,19,true,[7]),(0x78,16,19,false,[4]),(0x79,16,19,false,[4]),(0x89,3,3,false,[])]
    (by decide +kernel) trivial

private theorem d1444 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x28893449044827264656341201 :=
  GapBounds.node lb full 0x28893449044827264656341201 1 [(0x48,0x89782313,0x4914482449044827264656341201),(0x79,0x89,0x4837780779277846265624341201)] [] [(0x47,16,19,true,[7]),(0x49,3,3,false,[]),(0x78,16,19,true,[8]),(0x89,7,7,false,[])]
    (by decide +kernel) ⟨d1653 lb,d1638 lb,trivial⟩

private theorem d1443 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x14482449044827264656341201 :=
  GapBounds.node lb full 0x14482449044827264656341201 3 [(0x49,0,0x4914482449044827264656341201),(0x78,0x2312,0x4837780779277846265624341201)] [] [(0x47,16,19,true,[7]),(0x48,2,2,false,[]),(0x79,16,19,true,[9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1653 lb,d1638 lb,trivial⟩

private theorem d1442 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x67698907792778244656341201 :=
  GapBounds.node lb full 0x67698907792778244656341201 1 [(0x16,0,0x1667698907792778244656341201),(0x36,0,0x3667698907792778244656341201),(0x48,0x89796747,0x4948780779277846265624341201),(0x56,0x35,0x3667698907792778244656341201)] [(0x47,0x78674534241202,0x69454979482778265624341201)] [(0x68,7,7,false,[6]),(0x78,2,2,false,[1])]
    (by decide +kernel) ⟨d1651 lb,d1652 lb,d1639 lb,d1652 lb,trivial⟩

private theorem d1441 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69687807792778244656341201 :=
  GapBounds.node lb full 0x69687807792778244656341201 1 [(0x16,0,0x1669687807792778244656341201),(0x37,0,0x6968377807792778265624341201),(0x46,0,0x4948780779277846265624341201),(0x49,0,0x4969687807792778244656341201),(0x57,0x35,0x6968377807792778265624341201)] [] [(0x67,7,7,false,[6]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1649 lb,d1641 lb,d1639 lb,d1650 lb,d1641 lb,trivial⟩

private theorem d1440 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x67698907792778265624341201 :=
  GapBounds.node lb full 0x67698907792778265624341201 1 [(0x16,0,0x1667698907792778265624341201),(0x36,0x2313,0x1667698907792778265624341201),(0x48,0,0x4867698907792778265624341201),(0x56,0,0x5667698907792778265624341201)] [(0x47,0x78674534241202,0x69454979482778265624341201)] [(0x68,7,7,false,[6]),(0x78,16,17,true,[4,8])]
    (by decide +kernel) ⟨d1646 lb,d1646 lb,d1647 lb,d1648 lb,trivial⟩

private theorem d1439 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69687807792778265624341201 :=
  GapBounds.node lb full 0x69687807792778265624341201 1 [(0x16,0,0x1669687807792778265624341201),(0x36,0,0x3669687807792778265624341201),(0x37,0,0x6968377807792778265624341201),(0x46,0,0x4948780779277846265624341201),(0x49,0,0x4969687807792778265624341201),(0x57,0x79,0x6768577807792778265624341201)] [] [(0x67,7,7,false,[6]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1643 lb,d1644 lb,d1641 lb,d1639 lb,d1645 lb,d1642 lb,trivial⟩

private theorem d1438 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x68577807792778265624341201 :=
  GapBounds.node lb full 0x68577807792778265624341201 1 [(0x46,0x4534,0x4837780779277846265624341201),(0x47,0x674534,0x4837780779277846265624341201),(0x49,0x8979674534,0x4837780779277846265624341201),(0x67,0,0x6768577807792778265624341201),(0x69,0x79,0x6768577807792778265624341201)] [] [(0x79,18,19,true,[4])]
    (by decide +kernel) ⟨d1638 lb,d1638 lb,d1638 lb,d1642 lb,d1642 lb,trivial⟩

private theorem d1437 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x68377807792778265624341201 :=
  GapBounds.node lb full 0x68377807792778265624341201 1 [(0x46,0,0x4837780779277846265624341201),(0x49,0x897967,0x4837780779277846265624341201),(0x67,0,0x6768377807792778265624341201),(0x69,0,0x6968377807792778265624341201)] [] [(0x79,18,21,true,[4])]
    (by decide +kernel) ⟨d1638 lb,d1638 lb,d1640 lb,d1641 lb,trivial⟩

private theorem d1436 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x69454979482778265624341201 :=
  GapBounds.node lb full 0x69454979482778265624341201 0 [(7,0x89796734,0x4837780779277846265624341201),(0x17,0x8979673401,0x4837780779277846265624341201),(0x37,0x89796734241401,0x4837780779277846265624341201)] [] [(0x56,16,19,false,[])]
    (by decide +kernel) ⟨d1638 lb,d1638 lb,d1638 lb,trivial⟩

private theorem d1435 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x34470779482778265624341201 :=
  GapBounds.node lb full 0x34470779482778265624341201 1 [(0x67,0x67,0x4837780779277846265624341201)] [] [(0x46,16,19,true,[6]),(0x47,3,3,false,[]),(0x49,18,21,true,[6]),(0x69,0,0,true,[9]),(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1638 lb,trivial⟩

private theorem d1434 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6676949482778265624341201 :=
  GapBounds.node lb full 0x6676949482778265624341201 1 [(0x45,0x89796734,0x4837780779277846265624341201)] [] [(0x67,0,0,false,[])]
    (by decide +kernel) ⟨d1638 lb,trivial⟩

private theorem d1433 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x67694549482778265624341201 :=
  GapBounds.node lb full 0x67694549482778265624341201 0 [(6,0x89796734,0x4837780779277846265624341201),(0x16,0x8979673401,0x4837780779277846265624341201),(0x36,0x89796734241401,0x4837780779277846265624341201),(0x56,0x89796735241401,0x4837780779277846265624341201)] [] [(0x57,16,19,false,[])]
    (by decide +kernel) ⟨d1638 lb,d1638 lb,d1638 lb,d1638 lb,trivial⟩

private theorem d1432 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x48780779277846265624341201 :=
  GapBounds.node lb full 0x48780779277846265624341201 1 [(0x37,0,0x4837780779277846265624341201),(0x49,0,0x4948780779277846265624341201),(0x57,0x4534,0x4837780779277846265624341201)] [] [(0x47,0,0,false,[4]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1638 lb,d1639 lb,d1638 lb,trivial⟩

private theorem d1431 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x37780779277846265624341201 :=
  GapBounds.node lb full 0x37780779277846265624341201 1 [(0x48,0,0x4837780779277846265624341201)] [] [(0x47,16,19,true,[7]),(0x49,0,0,true,[9]),(0x78,3,3,false,[]),(0x79,18,21,true,[4]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1638 lb,trivial⟩

private theorem d1430 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x55918138937576745132301 :=
  GapBounds.node lb full 0x55918138937576745132301 2 [] [(0x39,0x78341402,0x694549482778265624341201),(0x58,0x6757473712,0x482889044827264656341201)] [(0x35,16,18,true,[5]),(0x38,8,8,false,[]),(0x59,0,0,false,[]),(0x89,0,1,false,[])]
    (by decide +kernel) trivial

private theorem d1429 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x353915598917576745132301 :=
  GapBounds.node lb full 0x353915598917576745132301 0 [(3,0,0x13353905598917576745132301),(0x23,0x1202,0x13353905598917576745132301),(0x34,0x231202,0x13353905598917576745132301),(0x36,0x231202,0x13353905598917576745132301)] [] [(0x38,8,8,true,[7]),(0x57,8,8,false,[8])]
    (by decide +kernel) ⟨d1636 lb,d1636 lb,d1636 lb,d1636 lb,trivial⟩

private theorem d1428 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x353905598917576745132301 :=
  GapBounds.node lb full 0x353905598917576745132301 1 [(0x13,0,0x13353905598917576745132301),(0x23,0x685748382313,0x4477939891417673545132301),(0x34,0,0x34353905598917576745132301),(0x36,0x46,0x34353905598917576745132301)] [] [(0x15,0,17,true,[5,7]),(0x18,8,8,true,[7]),(0x57,8,8,false,[8])]
    (by decide +kernel) ⟨d1636 lb,d1633 lb,d1637 lb,d1637 lb,trivial⟩

private theorem d1427 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x593539893715576745132301 :=
  GapBounds.node lb full 0x593539893715576745132301 0 [] [(1,0x674523,0x798924270447264656341201),(3,0x674512,0x798924270447264656341201),(0x12,0x67452301,0x798924270447264656341201),(0x13,0x67452301,0x798924270447264656341201),(0x14,0x67452301,0x798924270447264656341201),(0x16,0x67452301,0x798924270447264656341201),(0x18,0x67452301,0x798924270447264656341201),(0x23,0x67451201,0x798924270447264656341201),(0x34,0x6745231201,0x798924270447264656341201),(0x36,0x6745231201,0x798924270447264656341201),(0x38,0x6745231201,0x798924270447264656341201)] []
    (by decide +kernel) trivial

private theorem d1426 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x355989370115576745132301 :=
  GapBounds.node lb full 0x355989370115576745132301 1 [(0x13,0,0x13355989370115576745132301),(0x23,0x12,0x13355989370115576745132301),(0x34,0x2312,0x13355989370115576745132301),(0x36,0x2312,0x13355989370115576745132301),(0x38,0x2312,0x13355989370115576745132301)] [(0x59,0x674523,0x798924270447264656341201)] [(0x15,0,0,false,[]),(0x19,0,0,false,[])]
    (by decide +kernel) ⟨d1635 lb,d1635 lb,d1635 lb,d1635 lb,d1635 lb,trivial⟩

private theorem d1425 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x353989370115576745132301 :=
  GapBounds.node lb full 0x353989370115576745132301 1 [(0x13,0,0x13353989370115576745132301),(0x23,0x12,0x13353989370115576745132301),(0x34,0x2312,0x13353989370115576745132301),(0x36,0x2312,0x13353989370115576745132301),(0x38,0x2312,0x13353989370115576745132301)] [(0x59,0x674523,0x798924270447264656341201)] [(0x15,0,0,false,[]),(0x19,0,0,false,[])]
    (by decide +kernel) ⟨d1634 lb,d1634 lb,d1634 lb,d1634 lb,d1634 lb,trivial⟩

private theorem d1424 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x893835370115576745132301 :=
  GapBounds.node lb full 0x893835370115576745132301 1 [] [] [(0x13,8,8,true,[5]),(0x15,0,0,false,[]),(0x19,0,0,false,[]),(0x23,8,8,true,[5]),(0x34,8,8,true,[5]),(0x36,8,8,true,[5]),(0x38,8,8,true,[5]),(0x59,8,8,false,[3])]
    (by decide +kernel) trivial

private theorem d1423 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x477939891417673545132301 :=
  GapBounds.node lb full 0x477939891417673545132301 0 [(4,0,0x4477939891417673545132301),(0x24,0x1202,0x4477939891417673545132301),(0x34,0x34241202,0x4477939891417673545132301)] [] [(0x36,6,6,true,[5]),(0x37,16,18,true,[5]),(0x46,6,6,true,[5]),(0x48,8,8,true,[5]),(0x57,6,6,false,[6])]
    (by decide +kernel) ⟨d1633 lb,d1633 lb,d1633 lb,trivial⟩

private theorem d1422 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x377989481417673545132301 :=
  GapBounds.node lb full 0x377989481417673545132301 0 [(3,0,0x3377989481417673545132301),(0x23,0x1202,0x3377989481417673545132301)] [] [(4,8,8,true,[5]),(0x24,8,8,true,[5]),(0x34,8,8,true,[5]),(0x36,6,6,true,[5]),(0x38,9,9,true,[5]),(0x46,6,6,true,[5]),(0x57,6,6,false,[6])]
    (by decide +kernel) ⟨d1632 lb,d1632 lb,trivial⟩

private theorem d1421 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797838481417673545132301 :=
  GapBounds.node lb full 0x797838481417673545132301 0 [] [] [(4,8,8,true,[5]),(7,9,9,true,[5]),(0x24,8,8,true,[5]),(0x27,9,9,true,[5]),(0x36,6,6,true,[5]),(0x37,9,9,true,[5]),(0x39,16,18,true,[5]),(0x46,6,6,true,[5]),(0x47,8,8,true,[5]),(0x59,6,6,false,[6])]
    (by decide +kernel) trivial

private theorem d1420 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x696849141878363545132301 :=
  GapBounds.node lb full 0x696849141878363545132301 0 [(6,0,0x6696849141878363545132301),(0x26,0x1202,0x6696849141878363545132301)] [] [(4,9,9,true,[5]),(0x24,9,9,true,[5]),(0x34,6,6,true,[5]),(0x36,6,6,true,[5]),(0x37,6,6,true,[5]),(0x46,9,9,true,[5]),(0x47,7,7,true,[5]),(0x56,6,6,false,[3]),(0x59,6,6,false,[3])]
    (by decide +kernel) ⟨d1631 lb,d1631 lb,trivial⟩

private theorem d1419 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x498957791778165634132301 :=
  GapBounds.node lb full 0x498957791778165634132301 0 [] [(0x46,0x78684512,0x694549482778265624341201)] [(0x47,16,18,true,[6]),(0x48,16,16,false,[]),(0x67,7,7,false,[]),(0x68,16,18,true,[8]),(0x78,5,6,false,[])]
    (by decide +kernel) trivial

private theorem d1418 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x687837791778165634132301 :=
  GapBounds.node lb full 0x687837791778165634132301 0 [(0x46,0x89786856462301,0x6676949482778265624341201),(0x49,0x6756462301,0x6676949482778265624341201),(0x57,0x2301,0x68577807792778265624341201),(0x69,0,0x69687837791778165634132301)] [] [(0x67,16,18,true,[4]),(0x79,4,4,false,[])]
    (by decide +kernel) ⟨d1434 lb,d1434 lb,d1438 lb,d1630 lb,trivial⟩

private theorem d1417 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x577837791778165634132301 :=
  GapBounds.node lb full 0x577837791778165634132301 0 [(0x46,0x685734271404,0x68255878044546155614132301),(0x47,0x7867574534271404,0x68255878044546155614132301),(0x48,0x574634271404,0x68255878044546155614132301),(0x49,0x897967574534271404,0x68255878044546155614132301),(0x68,0x2301,0x68577807792778265624341201),(0x79,0,0x79577837791778165634132301)] [] [(0x67,16,18,true,[4,7]),(0x69,4,4,true,[9]),(0x78,5,5,false,[]),(0x89,16,20,true,[4,9])]
    (by decide +kernel) ⟨d1529 lb,d1529 lb,d1529 lb,d1529 lb,d1438 lb,d1629 lb,trivial⟩

private theorem d1416 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x487837791778165634132301 :=
  GapBounds.node lb full 0x487837791778165634132301 0 [(0x46,0x89786856462301,0x6676949482778265624341201),(0x57,0x574634271404,0x68255878044546155614132301)] [] [(0x47,16,16,false,[]),(0x49,16,20,true,[9]),(0x67,16,18,true,[7]),(0x69,4,4,true,[9]),(0x79,4,4,false,[])]
    (by decide +kernel) ⟨d1434 lb,d1529 lb,trivial⟩

private theorem d1415 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x467837791778165634132301 :=
  GapBounds.node lb full 0x467837791778165634132301 0 [(0x48,0x89786856462301,0x6676949482778265624341201),(0x57,0x685734271404,0x68255878044546155614132301)] [] [(0x47,4,4,false,[4]),(0x49,4,4,true,[9]),(0x79,4,4,false,[]),(0x89,16,20,true,[9])]
    (by decide +kernel) ⟨d1434 lb,d1529 lb,trivial⟩

private theorem d1414 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x574979481778165634132301 :=
  GapBounds.node lb full 0x574979481778165634132301 0 [] [(0x69,0x4512,0x694549482778265624341201)] [(0x46,16,18,true,[6]),(0x47,7,7,false,[4]),(0x67,7,7,false,[]),(0x79,5,5,false,[])]
    (by decide +kernel) trivial

private theorem d1413 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x454979481778165634132301 :=
  GapBounds.node lb full 0x454979481778165634132301 0 [(7,0x69593524,0x68255878044546155614132301),(0x27,0x695935241404,0x68255878044546155614132301),(0x37,0x79674734271404,0x68255878044546155614132301),(0x69,0x12,0x69454979482778265624341201)] [] [(0x56,16,18,true,[6]),(0x59,5,5,false,[])]
    (by decide +kernel) ⟨d1529 lb,d1529 lb,d1529 lb,d1436 lb,trivial⟩

private theorem d1412 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x890779177846165634132301 :=
  GapBounds.node lb full 0x890779177846165634132301 2 [] [(0x49,0x7868341402,0x694549482778265624341201)] [(0x47,0,1,false,[4]),(0x48,16,18,true,[8]),(0x78,0,1,false,[]),(0x79,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1411 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x361639494868785614132301 :=
  GapBounds.node lb full 0x361639494868785614132301 0 [(3,0,0x3361639494868785614132301),(4,0,0x36163904494868785614132301),(0x23,0x1202,0x3361639494868785614132301),(0x24,0x1202,0x36163904494868785614132301),(0x34,0x231202,0x3361639494868785614132301)] [] [(0x35,5,5,true,[9]),(0x37,7,7,true,[9]),(0x69,5,5,false,[5])]
    (by decide +kernel) ⟨d1628 lb,d1627 lb,d1628 lb,d1627 lb,d1628 lb,trivial⟩

private theorem d1410 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x463904494868785614132301 :=
  GapBounds.node lb full 0x463904494868785614132301 1 [] [] [(0x14,18,18,true,[9]),(0x15,5,5,true,[9]),(0x17,7,7,true,[9]),(0x24,18,18,true,[9]),(0x34,18,18,true,[9]),(0x36,16,17,true,[6,9]),(0x45,18,18,true,[9]),(0x47,18,18,true,[9]),(0x69,18,18,false,[4])]
    (by decide +kernel) trivial

private theorem d1409 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x163904494868785614132301 :=
  GapBounds.node lb full 0x163904494868785614132301 2 [(0x36,0,0x36163904494868785614132301),(0x46,0x34,0x36163904494868785614132301)] [] [(0x34,0,18,true,[9]),(0x69,5,5,false,[5])]
    (by decide +kernel) ⟨d1627 lb,d1627 lb,trivial⟩

private theorem d1408 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x33449693868785614132301 :=
  GapBounds.node lb full 0x33449693868785614132301 1 [] [] [(0x15,21,23,true,[9]),(0x16,16,18,true,[9]),(0x17,21,23,true,[9]),(0x26,16,18,true,[9]),(0x34,0,0,false,[]),(0x36,16,18,true,[9]),(0x39,0,0,false,[]),(0x49,16,18,false,[6])]
    (by decide +kernel) trivial

private theorem d1407 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x483439691668785614132301 :=
  GapBounds.node lb full 0x483439691668785614132301 0 [(6,0x8969573712,0x48780779277846265624341201),(0x26,0x8969573701,0x48780779277846265624341201),(0x35,0x8979674535251303,0x48780779277846265624341201),(0x37,0x8979674535251303,0x48780779277846265624341201)] [] [(0x34,21,23,false,[])]
    (by decide +kernel) ⟨d1432 lb,d1432 lb,d1432 lb,d1432 lb,trivial⟩

private theorem d1406 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x363906691668785614132301 :=
  GapBounds.node lb full 0x363906691668785614132301 2 [(0x23,0x89796947362512,0x68577807792778265624341201),(0x35,0x896957462512,0x68377807792778265624341201),(0x37,0x8969462512,0x68377807792778265624341201),(0x46,0,0x46363906691668785614132301),(0x48,0x6756361402,0x67694549482778265624341201),(0x68,0x45371402,0x69454979482778265624341201)] [] [(0x34,0,1,false,[3]),(0x38,0,1,false,[])]
    (by decide +kernel) ⟨d1438 lb,d1437 lb,d1437 lb,d1626 lb,d1433 lb,d1436 lb,trivial⟩

private theorem d1405 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x360669381668785614132301 :=
  GapBounds.node lb full 0x360669381668785614132301 2 [(0x23,0x897967594934,0x14482449044827264656341201),(0x69,0x352412,0x6676949482778265624341201)] [] [(0x34,0,0,false,[3]),(0x39,0,0,false,[]),(0x46,16,21,true,[6]),(0x49,21,23,true,[9])]
    (by decide +kernel) ⟨d1443 lb,d1434 lb,trivial⟩

private theorem d1404 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x493936381668785614132301 :=
  GapBounds.node lb full 0x493936381668785614132301 0 [] [] [(3,16,18,true,[9]),(0x23,16,18,true,[9]),(0x34,16,18,true,[9]),(0x35,16,18,true,[9]),(0x37,16,18,true,[9]),(0x46,9,9,false,[3]),(0x69,16,18,false,[3])]
    (by decide +kernel) trivial

private theorem d1403 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x244906696878465614132301 :=
  GapBounds.node lb full 0x244906696878465614132301 1 [(0x46,0x69564736241301,0x79363878466816674514132301)] [] [(0x15,21,23,true,[9]),(0x17,21,23,true,[9]),(0x34,4,4,false,[1]),(0x36,9,9,false,[]),(0x39,21,23,false,[1]),(0x49,0,0,true,[9]),(0x69,0,0,false,[])]
    (by decide +kernel) ⟨d1503 lb,trivial⟩

private theorem d1402 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x373917798947465614132301 :=
  GapBounds.node lb full 0x373917798947465614132301 0 [(0x35,0,0x35373917798947465614132301)] [] [(4,16,24,true,[7]),(0x24,16,24,true,[7]),(0x34,16,24,true,[7]),(0x36,7,7,false,[4]),(0x48,16,24,true,[7]),(0x67,16,24,false,[4])]
    (by decide +kernel) ⟨d1625 lb,trivial⟩

private theorem d1401 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x397879488947465614132301 :=
  GapBounds.node lb full 0x397879488947465614132301 0 [(0x15,0x897969594939,0x67363938786816674514132301)] [(0x18,0x89786748382501,0x493448270447264656341201)] [(7,16,18,true,[6]),(0x17,16,18,true,[6]),(0x27,16,18,true,[6]),(0x36,16,18,false,[7]),(0x37,7,7,false,[3]),(0x38,16,18,false,[7]),(0x57,16,18,true,[6]),(0x67,7,7,false,[]),(0x68,16,18,false,[7])]
    (by decide +kernel) ⟨d1505 lb,trivial⟩

private theorem d1400 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387879488947465614132301 :=
  GapBounds.node lb full 0x387879488947465614132301 0 [(0x13,0x6857,0x36566945494878155614132301),(0x15,0x786748382501,0x89493448270447264656341201),(0x35,0x68573717,0x36566945494878155614132301)] [] [(7,16,18,true,[6]),(0x17,16,18,true,[6]),(0x27,16,18,true,[6]),(0x36,16,18,false,[7]),(0x37,7,7,false,[3]),(0x57,16,18,true,[6]),(0x67,7,7,false,[]),(0x69,16,18,false,[7])]
    (by decide +kernel) ⟨d1615 lb,d1452 lb,d1615 lb,trivial⟩

private theorem d1399 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x693539387847465614132301 :=
  GapBounds.node lb full 0x693539387847465614132301 0 [(4,0x896957372717,0x48780779277846265624341201),(0x15,0x8979674735251303,0x48780779277846265624341201),(0x17,0x8979674735251303,0x48780779277846265624341201),(0x24,0x89695737271701,0x48780779277846265624341201)] [(0x14,0x3412,0x694549482778265624341201)] [(0x56,16,18,false,[])]
    (by decide +kernel) ⟨d1432 lb,d1432 lb,d1432 lb,d1432 lb,trivial⟩

private theorem d1398 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x693938780447465614132301 :=
  GapBounds.node lb full 0x693938780447465614132301 1 [(0x13,0x3412,0x6676949482778265624341201),(0x15,0x3412,0x6676949482778265624341201),(0x17,0x3412,0x6676949482778265624341201),(0x35,0x896957372717,0x48780779277846265624341201)] [] [(0x46,18,23,false,[])]
    (by decide +kernel) ⟨d1434 lb,d1434 lb,d1434 lb,d1432 lb,trivial⟩

private theorem d1397 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x353938780447465614132301 :=
  GapBounds.node lb full 0x353938780447465614132301 1 [(0x15,0x786758452512,0x28893449044827264656341201),(0x17,0x7967473424,0x68255878044546155614132301),(0x45,0x59352715,0x49385878044546155614132301),(0x69,0x896957372717,0x48780779277846265624341201)] [] [(0x46,0,0,false,[]),(0x49,16,23,true,[9]),(0x56,7,7,true,[6]),(0x59,5,5,false,[])]
    (by decide +kernel) ⟨d1444 lb,d1529 lb,d1530 lb,d1432 lb,trivial⟩

private theorem d1396 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x133938780447465614132301 :=
  GapBounds.node lb full 0x133938780447465614132301 2 [(0x35,0x786758452512,0x28893449044827264656341201),(0x69,0x3412,0x6676949482778265624341201)] [] [(0x34,0,0,false,[3]),(0x36,7,7,true,[6]),(0x39,4,4,false,[]),(0x46,0,0,false,[]),(0x49,16,23,true,[9])]
    (by decide +kernel) ⟨d1444 lb,d1434 lb,trivial⟩

private theorem d1395 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x676989480447465614132301 :=
  GapBounds.node lb full 0x676989480447465614132301 1 [(0x24,0x7857483716,0x67698907792778244656341201),(0x26,0,0x26676989480447465614132301),(0x45,0x786858382314,0x17383979480447465614132301)] [] [(0x14,21,24,true,[7]),(0x15,21,24,true,[7]),(0x16,21,24,true,[7]),(0x18,21,24,true,[7]),(0x36,16,17,true,[6]),(0x37,21,24,false,[1])]
    (by decide +kernel) ⟨d1442 lb,d1624 lb,d1622 lb,trivial⟩

private theorem d1394 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x383979480447465614132301 :=
  GapBounds.node lb full 0x383979480447465614132301 1 [(0x13,0,0x13383979480447465614132301),(0x15,0x8968572313,0x78294934480447264656341201),(0x17,0,0x17383979480447465614132301),(0x35,0,0x35383979480447465614132301)] [] [(0x14,18,23,true,[8]),(0x24,18,23,true,[8]),(0x36,7,7,true,[6]),(0x45,18,23,true,[8]),(0x47,18,23,true,[8]),(0x68,18,23,false,[4])]
    (by decide +kernel) ⟨d1621 lb,d1464 lb,d1622 lb,d1623 lb,trivial⟩

private theorem d1393 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x397978480447465614132301 :=
  GapBounds.node lb full 0x397978480447465614132301 1 [(0x14,0x573627,0x69795847044546155614132301),(0x15,0x892313,0x28797849344804474656341201),(0x24,0x89,0x79387824480447465614132301),(0x45,0x5747362712,0x69795847044546155614132301)] [] [(0x17,16,18,true,[6]),(0x27,16,18,true,[6]),(0x36,16,18,false,[7]),(0x38,9,9,false,[7]),(0x47,16,18,true,[6]),(0x57,16,18,true,[6]),(0x68,16,18,false,[7])]
    (by decide +kernel) ⟨d1524 lb,d1479 lb,d1619 lb,d1524 lb,trivial⟩

private theorem d1392 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x793878480447465614132301 :=
  GapBounds.node lb full 0x793878480447465614132301 1 [(0x14,0x89573627,0x69795847044546155614132301),(0x15,0x892313,0x29797849344804474656341201),(0x24,0,0x79387824480447465614132301),(0x45,0x895747362712,0x69795847044546155614132301)] [] [(0x17,16,18,true,[6]),(0x27,16,18,true,[6]),(0x36,16,18,false,[7]),(0x39,16,17,true,[9]),(0x47,16,18,true,[6]),(0x57,16,18,true,[6]),(0x69,16,18,false,[7])]
    (by decide +kernel) ⟨d1524 lb,d1480 lb,d1619 lb,d1524 lb,trivial⟩

private theorem d1391 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x397945480447465614132301 :=
  GapBounds.node lb full 0x397945480447465614132301 1 [(0x15,0x89786758483823,0x14482449044827264656341201),(0x17,0x8968483812,0x37780779277846265624341201),(0x36,0x895747342717,0x48780779277846265624341201)] [] [(0x35,18,20,true,[6]),(0x38,18,23,true,[8]),(0x56,0,0,false,[]),(0x58,5,5,false,[]),(0x68,7,7,true,[8])]
    (by decide +kernel) ⟨d1443 lb,d1431 lb,d1432 lb,trivial⟩

private theorem d1390 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797845480447465614132301 :=
  GapBounds.node lb full 0x797845480447465614132301 1 [(0x15,0x56463625,0x79781449344804474656341201),(0x38,0x895747362712,0x69795847044546155614132301),(0x39,0x5747362712,0x69795847044546155614132301)] [] [(0x17,16,18,true,[3,6]),(0x27,16,18,true,[3,6]),(0x35,16,17,true,[5,8]),(0x36,7,8,false,[7]),(0x56,0,0,false,[]),(0x57,16,18,true,[3,6]),(0x58,5,5,false,[]),(0x59,18,25,true,[3,9]),(0x68,7,8,false,[7]),(0x69,7,8,false,[7]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1474 lb,d1524 lb,d1524 lb,trivial⟩

private theorem d1389 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x687845480447465614132301 :=
  GapBounds.node lb full 0x687845480447465614132301 1 [(0x15,0x6746362512,0x34470779482778265624341201),(0x17,0x6746362512,0x34470779482778265624341201),(0x36,0x5747342717,0x48780779277846265624341201),(0x59,0x68382714,0x59487804453646155614132301)] [] [(0x35,16,17,true,[5]),(0x37,5,5,true,[7]),(0x39,16,17,true,[9]),(0x56,16,18,true,[3]),(0x57,7,8,false,[5]),(0x67,7,7,false,[]),(0x69,20,21,true,[9]),(0x79,7,8,false,[7])]
    (by decide +kernel) ⟨d1435 lb,d1435 lb,d1432 lb,d1507 lb,trivial⟩

private theorem d1388 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x577845480447465614132301 :=
  GapBounds.node lb full 0x577845480447465614132301 1 [(0x17,0x6857473827,0x78452447044546155614132301),(0x79,0,0x79577845480447465614132301)] [] [(0x15,16,18,true,[3,6]),(0x25,16,18,true,[3,6]),(0x35,0,0,false,[3]),(0x36,0,18,false,[5]),(0x37,0,18,false,[5]),(0x38,0,18,false,[5]),(0x39,16,17,true,[8,9]),(0x56,0,0,false,[]),(0x59,16,18,true,[3,6]),(0x67,16,17,true,[3,7,8]),(0x68,7,8,false,[5]),(0x69,7,7,true,[9]),(0x78,5,5,false,[]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1515 lb,d1620 lb,trivial⟩

private theorem d1387 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387845480447465614132301 :=
  GapBounds.node lb full 0x387845480447465614132301 1 [(0x15,0x89786948382512,0x27297834480447264656341201),(0x17,0x573624,0x68255878044546155614132301),(0x36,0x5747342717,0x48780779277846265624341201),(0x59,0x452715,0x49385878044546155614132301),(0x79,0x895747362712,0x69795847044546155614132301)] [] [(0x35,16,17,true,[5]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x56,0,0,false,[]),(0x57,0,18,false,[5]),(0x67,7,7,false,[]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1466 lb,d1529 lb,d1432 lb,d1530 lb,d1524 lb,trivial⟩

private theorem d1386 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x395945480447465614132301 :=
  GapBounds.node lb full 0x395945480447465614132301 1 [(0x78,0x685747382712,0x89495878044546155614132301)] [] [(0x15,16,18,true,[6]),(0x25,16,18,true,[6]),(0x36,7,7,true,[6]),(0x37,18,25,true,[7]),(0x38,18,25,true,[8]),(0x67,7,7,false,[]),(0x68,7,7,true,[8])]
    (by decide +kernel) ⟨d1532 lb,trivial⟩

private theorem d1385 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797824480447465614132301 :=
  GapBounds.node lb full 0x797824480447465614132301 1 [(0x15,0x23,0x79781449344804474656341201),(0x38,0,0x79387824480447465614132301),(0x39,0x89,0x79387824480447465614132301)] [] [(0x17,16,18,true,[3,6]),(0x34,4,4,false,[1]),(0x36,7,8,false,[7]),(0x46,7,7,true,[6]),(0x47,16,18,true,[3,6]),(0x48,2,2,false,[]),(0x49,18,25,true,[3,9]),(0x57,16,18,true,[3,6]),(0x68,7,8,false,[7]),(0x69,7,8,false,[7]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1474 lb,d1619 lb,d1619 lb,trivial⟩

private theorem d1384 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x687824480447465614132301 :=
  GapBounds.node lb full 0x687824480447465614132301 1 [(0x15,0x89785645362413,0x29894549344804474656341201),(0x17,0x89785645362413,0x29894549344804474656341201),(0x36,0x573717,0x48780779277846265624341201),(0x49,0x89695747392314,0x79784934480447264656341201)] [] [(0x34,4,4,false,[1]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x46,20,21,true,[6]),(0x47,7,7,false,[4]),(0x67,7,7,false,[]),(0x69,20,21,true,[9]),(0x79,7,8,false,[7])]
    (by decide +kernel) ⟨d1477 lb,d1477 lb,d1432 lb,d1465 lb,trivial⟩

private theorem d1383 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387824480447465614132301 :=
  GapBounds.node lb full 0x387824480447465614132301 1 [(0x15,0x47372312,0x34470779482778265624341201),(0x17,0x47372312,0x34470779482778265624341201),(0x36,0x573717,0x48780779277846265624341201),(0x49,0x6857452414,0x59055878453646155614132301),(0x79,0,0x79387824480447465614132301)] [] [(0x34,16,17,true,[4]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x46,7,7,true,[6]),(0x47,7,7,false,[4]),(0x67,7,7,false,[]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1435 lb,d1435 lb,d1432 lb,d1509 lb,d1619 lb,trivial⟩

private theorem d1382 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x784924480447465614132301 :=
  GapBounds.node lb full 0x784924480447465614132301 1 [(0x15,0x89785645362413,0x89574549344804474656341201),(0x17,0x473823,0x79781449344804474656341201),(0x36,0x685747362515,0x79565878066816674514132301),(0x38,0x6857452414,0x59055878453646155614132301),(0x68,0x89695747392314,0x79784934480447264656341201),(0x69,0x89695747392314,0x28797849344804474656341201),(0x89,0,0x89784924480447465614132301)] [] [(0x14,20,21,true,[6,8]),(0x37,16,17,true,[7,8]),(0x39,16,17,true,[8,9]),(0x45,20,21,true,[6,8]),(0x47,20,21,true,[6,8]),(0x67,7,7,false,[]),(0x79,18,19,true,[3,9])]
    (by decide +kernel) ⟨d1476 lb,d1474 lb,d1496 lb,d1509 lb,d1465 lb,d1479 lb,d1618 lb,trivial⟩

private theorem d1381 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x454724480447465614132301 :=
  GapBounds.node lb full 0x454724480447465614132301 1 [(0x15,0x7823,0x45481447344804474656341201),(0x36,0x473715,0x57252434480447264656341201),(0x58,0,0x58454724480447465614132301),(0x59,0x89,0x58454724480447465614132301),(0x67,0x67473715,0x57252434480447264656341201),(0x89,0x8979685745362414,0x57590558784546155614132301)] [] [(0x35,16,18,true,[5,6]),(0x37,5,5,true,[7]),(0x38,5,5,true,[8]),(0x39,16,18,true,[6,9]),(0x56,7,7,false,[]),(0x57,5,5,false,[]),(0x68,2,2,true,[8]),(0x69,7,7,true,[9]),(0x78,18,19,true,[3,8]),(0x79,18,19,true,[3,9])]
    (by decide +kernel) ⟨d1472 lb,d1458 lb,d1617 lb,d1617 lb,d1458 lb,d1547 lb,trivial⟩

private theorem d1380 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x698914480447465614132301 :=
  GapBounds.node lb full 0x698914480447465614132301 2 [(0x36,0x786812,0x6676949482778265624341201),(0x45,0x896746362512,0x34470779482778265624341201)] [] [(0x34,4,4,false,[]),(0x37,8,8,true,[7]),(0x46,0,1,false,[]),(0x47,0,1,false,[]),(0x67,21,24,true,[7])]
    (by decide +kernel) ⟨d1434 lb,d1435 lb,trivial⟩

private theorem d1379 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797814480447465614132301 :=
  GapBounds.node lb full 0x797814480447465614132301 2 [(0x38,0x89573627,0x69795847044546155614132301),(0x39,0x573627,0x69795847044546155614132301),(0x45,0x56463625,0x79781449344804474656341201)] [] [(0x27,16,18,true,[3,6]),(0x34,4,4,false,[]),(0x36,7,8,false,[7]),(0x46,0,0,false,[]),(0x47,16,18,true,[3,6]),(0x48,4,4,false,[]),(0x49,0,1,false,[]),(0x57,16,18,true,[3,6]),(0x68,7,8,false,[7]),(0x69,7,8,false,[7]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1524 lb,d1524 lb,d1474 lb,trivial⟩

private theorem d1378 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x687814480447465614132301 :=
  GapBounds.node lb full 0x687814480447465614132301 2 [(0x36,0x89786812,0x6676949482778265624341201),(0x45,0x6746362512,0x34470779482778265624341201)] [] [(0x34,4,4,false,[]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x46,0,1,false,[]),(0x47,7,7,false,[4]),(0x49,0,1,false,[4]),(0x67,7,7,false,[]),(0x69,20,21,true,[9]),(0x79,7,8,false,[7])]
    (by decide +kernel) ⟨d1434 lb,d1435 lb,trivial⟩

private theorem d1377 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x477948044736465614132301 :=
  GapBounds.node lb full 0x477948044736465614132301 1 [(0x15,0x8978483823,0x14482449044827264656341201),(0x17,0x473712,0x28893449044827264656341201),(0x39,0x895747342717,0x48780779277846265624341201)] [] [(0x37,16,18,true,[7]),(0x38,9,9,true,[8]),(0x78,9,9,false,[]),(0x79,0,0,false,[]),(0x89,20,21,true,[9])]
    (by decide +kernel) ⟨d1443 lb,d1444 lb,d1432 lb,trivial⟩

private theorem d1376 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387848044736465614132301 :=
  GapBounds.node lb full 0x387848044736465614132301 1 [(0x14,0x89786812,0x6676949482778265624341201),(0x15,0x472312,0x48780779277846265624341201),(0x17,0x472312,0x48780779277846265624341201),(0x24,0x573717,0x48780779277846265624341201),(0x39,0,0x39387848044736465614132301),(0x45,0x5747342717,0x48780779277846265624341201)] [] [(0x37,16,18,false,[]),(0x79,16,18,false,[7])]
    (by decide +kernel) ⟨d1434 lb,d1432 lb,d1432 lb,d1432 lb,d1616 lb,d1432 lb,trivial⟩

private theorem d1375 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x781448044736465614132301 :=
  GapBounds.node lb full 0x781448044736465614132301 2 [(0x38,0x89786812,0x6676949482778265624341201),(0x45,0x3412,0x78252434480447264656341201)] [] [(0x34,8,8,false,[]),(0x37,16,18,true,[7]),(0x39,16,18,true,[9]),(0x47,7,7,false,[4]),(0x48,4,4,false,[]),(0x49,0,1,false,[4]),(0x79,7,8,false,[7]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1434 lb,d1459 lb,trivial⟩

private theorem d1374 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x255606696878155614132301 :=
  GapBounds.node lb full 0x255606696878155614132301 3 [(0x38,0x7869584836,0x37572445044746155614132301),(0x39,0x896957472312,0x34470779482778265624341201),(0x48,0x8969342312,0x37780779277846265624341201)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x45,16,18,true,[3,5]),(0x46,16,18,true,[3,6]),(0x49,16,18,true,[3,9]),(0x56,2,2,false,[]),(0x58,9,9,true,[8]),(0x59,21,23,true,[8,9]),(0x68,2,2,true,[8]),(0x69,21,23,true,[8,9]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1551 lb,d1435 lb,d1431 lb,trivial⟩

private theorem d1373 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x396949486878155614132301 :=
  GapBounds.node lb full 0x396949486878155614132301 0 [(4,0x56342412,0x6676949482778265624341201),(6,0x45342412,0x6676949482778265624341201),(0x24,0x56341404,0x6676949482778265624341201),(0x26,0x45341404,0x6676949482778265624341201)] [] [(0x35,23,25,false,[3]),(0x36,16,18,false,[]),(0x56,5,5,false,[5])]
    (by decide +kernel) ⟨d1434 lb,d1434 lb,d1434 lb,d1434 lb,trivial⟩

private theorem d1372 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x460449486878155614132301 :=
  GapBounds.node lb full 0x460449486878155614132301 2 [(0x24,0x685737,0x14482449044827264656341201),(0x36,0x89685747351402,0x69454979482778265624341201),(0x45,0x685748382712,0x78252434480447264656341201),(0x47,0x685748382712,0x78252434480447264656341201),(0x59,0x5745,0x79565878066816674514132301)] [] [(0x34,0,0,false,[3]),(0x35,5,5,false,[]),(0x39,5,5,true,[9]),(0x49,0,0,false,[]),(0x56,21,23,true,[6]),(0x69,21,23,true,[9])]
    (by decide +kernel) ⟨d1443 lb,d1436 lb,d1459 lb,d1459 lb,d1496 lb,trivial⟩

private theorem d1371 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x560669386878155614132301 :=
  GapBounds.node lb full 0x560669386878155614132301 2 [(0x25,0x7869584836,0x37572445044746155614132301),(0x57,0x7868463625,0x37572445044746155614132301)] [(0x36,0x896957472313,0x294934480447264656341201)] [(0x34,16,18,true,[4]),(0x35,0,0,false,[3]),(0x39,0,1,true,[9]),(0x45,0,0,false,[4]),(0x46,16,18,true,[6]),(0x49,16,18,true,[9]),(0x59,0,0,false,[]),(0x69,21,23,true,[9])]
    (by decide +kernel) ⟨d1551 lb,d1551 lb,trivial⟩

private theorem d1370 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x360669386878155614132301 :=
  GapBounds.node lb full 0x360669386878155614132301 2 [(0x23,0x89786947382413,0x48894734480447264656341201)] [] [(0x34,0,0,false,[3]),(0x35,0,0,false,[3]),(0x39,0,0,false,[]),(0x45,5,5,false,[]),(0x46,5,5,true,[6]),(0x49,16,18,true,[9]),(0x56,16,21,true,[6]),(0x59,21,23,true,[9]),(0x69,4,4,true,[9])]
    (by decide +kernel) ⟨d1462 lb,trivial⟩

private theorem d1369 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x44639386878155614132301 :=
  GapBounds.node lb full 0x44639386878155614132301 2 [] [(0x45,0x7968592313,0x493448270447264656341201),(0x69,0x341402,0x694549482778265624341201)] [(0x46,0,0,false,[]),(0x49,16,21,true,[9]),(0x56,5,5,false,[]),(0x59,16,21,true,[9])]
    (by decide +kernel) trivial

private theorem d1368 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x366935386878155614132301 :=
  GapBounds.node lb full 0x366935386878155614132301 0 [] [] [(0x45,9,9,true,[5]),(0x46,16,18,true,[6]),(0x49,16,18,true,[9]),(0x56,9,9,false,[]),(0x59,16,21,true,[9]),(0x69,4,5,false,[])]
    (by decide +kernel) trivial

private theorem d1367 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x66935386878155614132301 :=
  GapBounds.node lb full 0x66935386878155614132301 2 [(0x37,0x89786959342313,0x48894734480447264656341201)] [] [(0x34,5,5,false,[]),(0x36,0,0,false,[3]),(0x39,5,5,false,[3]),(0x45,9,9,true,[5]),(0x46,16,18,true,[6]),(0x49,16,18,true,[9]),(0x56,16,21,true,[6]),(0x59,0,0,true,[9]),(0x69,0,0,false,[])]
    (by decide +kernel) ⟨d1462 lb,trivial⟩

private theorem d1366 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x344635386878155614132301 :=
  GapBounds.node lb full 0x344635386878155614132301 0 [] [(0x56,0x8978683412,0x694549482778265624341201)] [(0x45,4,4,false,[]),(0x46,5,5,false,[]),(0x49,4,5,false,[4]),(0x59,16,21,true,[9]),(0x69,16,18,true,[9])]
    (by decide +kernel) trivial

private theorem d1365 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x44635386878155614132301 :=
  GapBounds.node lb full 0x44635386878155614132301 2 [(0x37,0x89786958452512,0x27297834480447264656341201),(0x49,0x8957453727,0x69795847044546155614132301),(0x56,0x897868563412,0x6676949482778265624341201)] [] [(0x34,0,0,false,[3]),(0x36,5,5,false,[]),(0x39,5,5,false,[3]),(0x45,16,21,true,[5]),(0x46,0,0,false,[]),(0x59,16,21,true,[9]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1466 lb,d1524 lb,d1434 lb,trivial⟩

private theorem d1364 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x566945494878155614132301 :=
  GapBounds.node lb full 0x566945494878155614132301 0 [(0x36,0,0x36566945494878155614132301)] [(0x39,0x78695848382501,0x493448270447264656341201)] [(5,16,18,true,[3,8]),(0x25,16,18,true,[3,8]),(0x35,5,5,false,[3]),(0x38,5,6,false,[5]),(0x57,16,18,true,[3,8]),(0x58,5,5,false,[]),(0x68,5,6,false,[5]),(0x69,4,4,false,[]),(0x89,5,6,false,[5])]
    (by decide +kernel) ⟨d1615 lb,trivial⟩

private theorem d1363 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x395904494878155614132301 :=
  GapBounds.node lb full 0x395904494878155614132301 2 [(0x25,0x8979695745362312,0x68377807792778265624341201),(0x34,0x78675848372313,0x29797849344804474656341201),(0x36,0x786945382313,0x89493448270447264656341201),(0x38,0x57351402,0x69454979482778265624341201),(0x45,0x89695746362512,0x68377807792778265624341201),(0x46,0x6857472313,0x29797849344804474656341201),(0x57,0x7869583823,0x14492448270447264656341201),(0x68,0x57351402,0x69454979482778265624341201)] [] [(0x35,5,5,false,[]),(0x48,0,0,false,[]),(0x56,4,4,false,[]),(0x58,5,5,false,[])]
    (by decide +kernel) ⟨d1437 lb,d1480 lb,d1452 lb,d1436 lb,d1437 lb,d1480 lb,d1449 lb,d1436 lb,trivial⟩

private theorem d1362 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x575936464878155614132301 :=
  GapBounds.node lb full 0x575936464878155614132301 0 [(4,0x78583823,0x14492448270447264656341201),(0x24,0x785838231303,0x14492448270447264656341201),(0x37,0x79684537,0x38795847784546155614132301),(0x38,0x47251303,0x48780779277846265624341201),(0x39,0,0x57395936464878155614132301),(0x89,0x8947251303,0x48780779277846265624341201)] [] [(0x34,4,4,false,[]),(0x47,4,4,false,[4]),(0x49,4,4,false,[4]),(0x78,5,5,false,[]),(0x79,7,7,false,[])]
    (by decide +kernel) ⟨d1449 lb,d1449 lb,d1535 lb,d1432 lb,d1613 lb,d1432 lb,trivial⟩

private theorem d1361 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x395936464878155614132301 :=
  GapBounds.node lb full 0x395936464878155614132301 0 [(4,0x7845382313,0x89493448270447264656341201),(5,0x89372313,0x78294934480447264656341201),(0x24,0x7845382301,0x89493448270447264656341201),(0x25,0x89372301,0x78294934480447264656341201),(0x34,0x7969564835251303,0x67698907792778244656341201),(0x37,0x68574534,0x38795847784546155614132301),(0x38,0x5735251303,0x29797848270447264656341201),(0x45,0x7868574536251303,0x69687807792778244656341201),(0x57,0,0x57395936464878155614132301),(0x89,0,0x89395936464878155614132301)] [] [(0x49,4,4,false,[])]
    (by decide +kernel) ⟨d1452 lb,d1464 lb,d1452 lb,d1464 lb,d1442 lb,d1535 lb,d1453 lb,d1441 lb,d1613 lb,d1614 lb,trivial⟩

private theorem d1360 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x373536464878155614132301 :=
  GapBounds.node lb full 0x373536464878155614132301 0 [(4,0x786856473424,0x68255878044546155614132301),(0x24,0x7868564734241404,0x68255878044546155614132301),(0x58,0x4735251303,0x48780779277846265624341201),(0x79,0x684534,0x38795847784546155614132301)] [] [(0x45,4,4,false,[]),(0x47,4,4,false,[4]),(0x49,4,4,false,[4]),(0x57,7,7,false,[]),(0x59,16,21,true,[9]),(0x78,5,5,false,[]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1529 lb,d1529 lb,d1432 lb,d1535 lb,trivial⟩

private theorem d1359 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x575904464878155614132301 :=
  GapBounds.node lb full 0x575904464878155614132301 2 [(0x36,0x78583823,0x14492448270447264656341201),(0x38,0x6845342512,0x37780779277846265624341201),(0x49,0x68563625,0x17797849344804474656341201),(0x68,0x675645362512,0x34470779482778265624341201),(0x89,0x89675645362512,0x34470779482778265624341201)] [] [(0x34,4,4,false,[]),(0x37,4,4,true,[7]),(0x39,4,4,true,[9]),(0x46,0,0,false,[]),(0x47,7,7,false,[4]),(0x48,0,0,false,[]),(0x67,20,23,true,[7,8]),(0x69,20,23,true,[8,9]),(0x78,5,5,false,[]),(0x79,7,7,false,[])]
    (by decide +kernel) ⟨d1449 lb,d1431 lb,d1478 lb,d1435 lb,d1435 lb,trivial⟩

private theorem d1358 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x255904464878155614132301 :=
  GapBounds.node lb full 0x255904464878155614132301 3 [(0x36,0x78685745362312,0x68377807792778265624341201),(0x38,0x68342312,0x37780779277846265624341201),(0x49,0x685723,0x17797849344804474656341201),(0x68,0x68342312,0x37780779277846265624341201),(0x89,0x8968342312,0x37780779277846265624341201)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x39,4,4,true,[9]),(0x45,0,0,false,[4]),(0x46,0,0,false,[]),(0x48,0,0,false,[]),(0x56,2,3,false,[]),(0x58,0,0,true,[8]),(0x59,2,2,false,[]),(0x69,20,23,true,[8,9])]
    (by decide +kernel) ⟨d1437 lb,d1431 lb,d1478 lb,d1431 lb,d1431 lb,trivial⟩

private theorem d1357 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x494504464878155614132301 :=
  GapBounds.node lb full 0x494504464878155614132301 2 [(0x36,0x6857473712,0x34470779482778265624341201),(0x38,0x24,0x68255878044546155614132301),(0x59,0x8956463625,0x48791449344804474656341201),(0x68,0x6746362512,0x34470779482778265624341201)] [] [(0x35,16,18,true,[5,8]),(0x39,16,18,true,[8,9]),(0x56,0,1,false,[]),(0x58,16,18,true,[3,8]),(0x69,18,21,true,[3,9]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1435 lb,d1529 lb,d1475 lb,d1435 lb,trivial⟩

private theorem d1356 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x244504464878155614132301 :=
  GapBounds.node lb full 0x244504464878155614132301 3 [(0x36,0x685747372312,0x34470779482778265624341201),(0x38,0,0x68255878044546155614132301),(0x59,0x68574723,0x17797849344804474656341201),(0x68,0x79685945342312,0x37780779277846265624341201)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5,8]),(0x39,16,18,true,[8,9]),(0x45,2,2,false,[]),(0x46,2,3,false,[]),(0x48,16,18,true,[3,8]),(0x49,2,2,false,[4]),(0x56,0,1,false,[]),(0x58,2,2,true,[8]),(0x69,18,21,true,[3,9]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1435 lb,d1529 lb,d1478 lb,d1431 lb,trivial⟩

private theorem d1355 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x694549384878155614132301 :=
  GapBounds.node lb full 0x694549384878155614132301 0 [] [(0x39,0x12,0x694549482778265624341201)] [(0x35,16,18,true,[5]),(0x36,16,18,true,[6]),(0x56,5,6,false,[5]),(0x59,4,4,false,[])]
    (by decide +kernel) trivial

private theorem d1354 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x590446384878155614132301 :=
  GapBounds.node lb full 0x590446384878155614132301 2 [(0x25,0x68342312,0x37780779277846265624341201),(0x36,0x89786856341402,0x67694549482778265624341201),(0x45,0x68342512,0x37780779277846265624341201),(0x49,0x8978,0x47044639698957155614132301),(0x57,0x6845342512,0x37780779277846265624341201)] [] [(0x34,16,18,true,[4]),(0x39,4,4,true,[9]),(0x46,0,0,false,[]),(0x69,21,23,true,[9])]
    (by decide +kernel) ⟨d1431 lb,d1433 lb,d1431 lb,d1607 lb,d1431 lb,trivial⟩

private theorem d1353 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x490446384878155614132301 :=
  GapBounds.node lb full 0x490446384878155614132301 2 [(0x24,0x89695747372312,0x28893449044827264656341201),(0x36,0x8978685646341402,0x67694549482778265624341201),(0x45,0x896957473712,0x28893449044827264656341201),(0x47,0x896957473712,0x28893449044827264656341201),(0x59,0x8978,0x47044639698957155614132301)] [] [(0x35,5,5,false,[]),(0x39,5,5,true,[9]),(0x56,4,4,false,[]),(0x69,21,23,true,[9])]
    (by decide +kernel) ⟨d1444 lb,d1433 lb,d1444 lb,d1444 lb,d1607 lb,trivial⟩

private theorem d1352 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x450446384878155614132301 :=
  GapBounds.node lb full 0x450446384878155614132301 2 [(0x24,0,0x68255878044546155614132301),(0x36,0x8978685746341402,0x67694549482778265624341201),(0x47,0x24,0x68255878044546155614132301),(0x49,0x24,0x68255878044546155614132301),(0x59,0x8978,0x47044639698957155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,18,true,[5]),(0x39,16,18,true,[9]),(0x46,0,0,false,[]),(0x56,0,1,false,[]),(0x69,21,23,true,[9])]
    (by decide +kernel) ⟨d1529 lb,d1433 lb,d1529 lb,d1529 lb,d1607 lb,trivial⟩

private theorem d1351 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x66749798957155614132301 :=
  GapBounds.node lb full 0x66749798957155614132301 2 [(0x25,0x89796945,0x68255878044546155614132301),(0x37,0x897969572312,0x48780779277846265624341201),(0x46,0x685747362513,0x29797849344804474656341201),(0x58,0x895645362512,0x34470779482778265624341201)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x47,21,22,true,[7]),(0x67,0,0,false,[])]
    (by decide +kernel) ⟨d1529 lb,d1432 lb,d1480 lb,d1435 lb,trivial⟩

private theorem d1350 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x460447798957155614132301 :=
  GapBounds.node lb full 0x460447798957155614132301 2 [(0x24,0,0x24460447798957155614132301),(0x25,0x78695723,0x17797849344804474656341201),(0x36,0,0x36460447798957155614132301),(0x37,0x89796945,0x59055878453646155614132301),(0x39,0x8979675635231301,0x47343938786816674514132301),(0x45,0x8979,0x45590558784546155614132301),(0x48,0,0x48460447798957155614132301),(0x58,0x7868563625,0x48791449344804474656341201),(0x69,0x79693928,0x37470446698957155614132301),(0x79,0x685747362513,0x29797849344804474656341201)] [] [(0x34,0,0,false,[3]),(0x47,0,0,false,[]),(0x49,0,0,false,[]),(0x67,16,18,true,[3,7])]
    (by decide +kernel) ⟨d1610 lb,d1478 lb,d1611 lb,d1509 lb,d1504 lb,d1546 lb,d1612 lb,d1475 lb,d1608 lb,d1480 lb,trivial⟩

private theorem d1349 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x370447798957155614132301 :=
  GapBounds.node lb full 0x370447798957155614132301 2 [(0x25,0x897969342312,0x78252434480447264656341201),(0x39,0x7857351402,0x69454979482778265624341201),(0x45,0x8979693412,0x78252434480447264656341201),(0x46,0x89796945,0x59055878453646155614132301),(0x58,0x897969453412,0x78252434480447264656341201)] [] [(0x34,16,18,true,[4]),(0x36,16,18,true,[6]),(0x49,0,0,false,[]),(0x69,0,0,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1436 lb,d1459 lb,d1509 lb,d1459 lb,trivial⟩

private theorem d1348 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x66739798957155614132301 :=
  GapBounds.node lb full 0x66739798957155614132301 2 [(0x25,0,0x39266989670557155614132301),(0x36,0x46,0x34044739798957155614132301),(0x58,0x695949392313,0x48894734480447264656341201)] [] [(0x34,16,18,true,[4]),(0x37,0,0,true,[7]),(0x46,16,18,true,[6]),(0x47,16,18,true,[7]),(0x67,0,0,false,[])]
    (by decide +kernel) ⟨d1584 lb,d1609 lb,d1462 lb,trivial⟩

private theorem d1347 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x44739798957155614132301 :=
  GapBounds.node lb full 0x44739798957155614132301 2 [(0x25,0x796748382312,0x27297834480447264656341201),(0x34,0,0x34044739798957155614132301),(0x36,0x67,0x4463739698957155614132301),(0x37,0x7857351402,0x69454979482778265624341201),(0x45,0x796748382512,0x27297834480447264656341201),(0x46,0x8979675635231301,0x47343938786816674514132301),(0x58,0x79675845382512,0x27297834480447264656341201)] [] [(0x47,0,0,false,[]),(0x67,16,18,true,[7])]
    (by decide +kernel) ⟨d1466 lb,d1609 lb,d1606 lb,d1436 lb,d1466 lb,d1504 lb,d1466 lb,trivial⟩

private theorem d1346 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x673439798957155614132301 :=
  GapBounds.node lb full 0x673439798957155614132301 0 [] [] [(5,16,24,true,[4]),(6,16,18,true,[4]),(0x25,16,24,true,[4]),(0x26,16,18,true,[4]),(0x36,16,18,true,[4]),(0x37,16,21,true,[4,7]),(0x46,16,18,false,[4]),(0x47,16,18,false,[6]),(0x58,16,24,true,[4])]
    (by decide +kernel) trivial

private theorem d1345 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x363439798957155614132301 :=
  GapBounds.node lb full 0x363439798957155614132301 0 [] [(3,0x7857483725,0x363906691668785614132301),(0x23,0x78574837251505,0x363906691668785614132301),(0x37,0x784835271505,0x363906691668785614132301),(0x38,0x784835271505,0x363906691668785614132301)] [(5,16,24,true,[4]),(0x25,16,24,true,[4]),(0x35,16,24,true,[4]),(0x46,16,24,false,[5]),(0x47,16,24,false,[5]),(0x58,16,24,true,[4]),(0x67,7,7,false,[5])]
    (by decide +kernel) trivial

private theorem d1344 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x470446698957155614132301 :=
  GapBounds.node lb full 0x470446698957155614132301 2 [(0x24,0x897968574723,0x17797849344804474656341201),(0x25,0x8979685723,0x17797849344804474656341201),(0x36,0x897968572313,0x28797849344804474656341201),(0x37,0,0x37470446698957155614132301),(0x39,0,0x47044639698957155614132301),(0x45,0x7856463625,0x48791449344804474656341201),(0x48,0x89796856463625,0x17797849344804474656341201),(0x58,0x897968563625,0x17797849344804474656341201),(0x69,0x89796757362513,0x28797849344804474656341201),(0x79,0x79693928,0x37470446698957155614132301)] [] [(0x34,0,0,false,[3]),(0x46,0,0,false,[]),(0x49,0,0,false,[]),(0x67,16,18,true,[3,7])]
    (by decide +kernel) ⟨d1478 lb,d1478 lb,d1479 lb,d1608 lb,d1607 lb,d1475 lb,d1478 lb,d1478 lb,d1479 lb,d1608 lb,trivial⟩

private theorem d1343 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x454639698957155614132301 :=
  GapBounds.node lb full 0x454639698957155614132301 0 [(5,0x6948382512,0x27297834480447264656341201),(0x25,0x6948381505,0x27297834480447264656341201),(0x36,0x895745251303,0x48780779277846265624341201)] [] [(0x35,4,5,false,[]),(0x37,16,24,true,[7]),(0x56,5,5,false,[]),(0x57,4,5,false,[5]),(0x67,16,18,true,[7])]
    (by decide +kernel) ⟨d1466 lb,d1466 lb,d1432 lb,trivial⟩

private theorem d1342 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x44639698957155614132301 :=
  GapBounds.node lb full 0x44639698957155614132301 2 [(0x25,0x6948382312,0x27297834480447264656341201),(0x34,0x783424,0x69795847044546155614132301),(0x36,0x6856341402,0x67694549482778265624341201),(0x37,0,0x4463739698957155614132301),(0x45,0x6948382512,0x27297834480447264656341201),(0x47,0,0x47044639698957155614132301),(0x58,0x695845382512,0x27297834480447264656341201)] [] [(0x46,0,0,false,[]),(0x67,16,18,true,[7])]
    (by decide +kernel) ⟨d1466 lb,d1524 lb,d1433 lb,d1606 lb,d1466 lb,d1607 lb,d1466 lb,trivial⟩

private theorem d1341 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x463739698957155614132301 :=
  GapBounds.node lb full 0x463739698957155614132301 0 [(4,0,0x4463739698957155614132301),(0x24,0x1202,0x4463739698957155614132301),(0x34,0x46231202,0x3343739698957155614132301)] [] [(5,16,24,true,[7]),(0x25,16,24,true,[7]),(0x36,16,18,true,[6]),(0x45,16,24,true,[7]),(0x47,4,4,false,[]),(0x58,16,24,true,[7]),(0x67,16,24,false,[5])]
    (by decide +kernel) ⟨d1606 lb,d1606 lb,d1605 lb,trivial⟩

private theorem d1340 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x363739698957155614132301 :=
  GapBounds.node lb full 0x363739698957155614132301 0 [(3,0,0x3343739698957155614132301),(0x23,0x1202,0x3343739698957155614132301),(0x34,0x231202,0x3343739698957155614132301),(0x38,0x231202,0x3343739698957155614132301)] [] [(5,16,24,true,[7]),(0x25,16,24,true,[7]),(0x35,16,24,true,[7]),(0x46,16,21,true,[6,7]),(0x47,16,24,false,[5]),(0x58,16,24,true,[7]),(0x67,4,4,false,[])]
    (by decide +kernel) ⟨d1605 lb,d1605 lb,d1605 lb,d1605 lb,trivial⟩

private theorem d1339 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x343739698957155614132301 :=
  GapBounds.node lb full 0x343739698957155614132301 0 [(3,0,0x3343739698957155614132301),(0x23,0x1202,0x3343739698957155614132301),(0x36,0x231202,0x3343739698957155614132301),(0x38,0x231202,0x3343739698957155614132301)] [] [(5,16,24,true,[7]),(0x25,16,24,true,[7]),(0x35,16,24,true,[7]),(0x46,16,18,true,[6]),(0x47,16,24,false,[5]),(0x58,16,24,true,[7]),(0x67,4,4,false,[])]
    (by decide +kernel) ⟨d1605 lb,d1605 lb,d1605 lb,d1605 lb,trivial⟩

private theorem d1338 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x77879588957155614132301 :=
  GapBounds.node lb full 0x77879588957155614132301 2 [(0x38,0x8969573712,0x78252434480447264656341201),(0x39,0x786845,0x46397969066816674514132301),(0x49,0x89795645362512,0x34470779482778265624341201),(0x67,0,0x67077879588957155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x46,16,18,true,[3,6]),(0x47,16,18,true,[3,7]),(0x48,16,18,true,[3,8]),(0x68,23,24,true,[8,9]),(0x69,0,0,true,[9]),(0x78,0,0,false,[]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1459 lb,d1495 lb,d1435 lb,d1604 lb,trivial⟩

private theorem d1337 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x476869588957155614132301 :=
  GapBounds.node lb full 0x476869588957155614132301 0 [(0x38,0x89784838251303,0x67698907792778244656341201),(0x39,0x89795939,0x67363938786816674514132301)] [] [(6,16,18,true,[3,7]),(0x26,16,18,true,[3,7]),(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,8,9,false,[6]),(0x46,16,18,true,[3,7]),(0x48,4,4,false,[4]),(0x49,21,22,true,[7,9]),(0x67,8,8,false,[]),(0x78,8,9,false,[6]),(0x79,8,9,false,[6]),(0x89,4,4,false,[])]
    (by decide +kernel) ⟨d1442 lb,d1505 lb,trivial⟩

private theorem d1336 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x66869588957155614132301 :=
  GapBounds.node lb full 0x66869588957155614132301 2 [(0x38,0x796858483423,0x14482449044827264656341201),(0x39,0x7845,0x46397969066816674514132301),(0x49,0x89795645362512,0x34470779482778265624341201),(0x67,0x8978695949,0x46674948580557155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x46,16,18,true,[3,6]),(0x47,16,18,true,[3,7]),(0x48,16,18,true,[3,8]),(0x68,0,0,false,[]),(0x69,0,0,false,[]),(0x78,21,24,true,[8,9]),(0x79,0,0,true,[9]),(0x89,4,4,false,[])]
    (by decide +kernel) ⟨d1443 lb,d1495 lb,d1435 lb,d1581 lb,trivial⟩

private theorem d1335 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387868588957155614132301 :=
  GapBounds.node lb full 0x387868588957155614132301 0 [(6,0x8945,0x46397969066816674514132301),(0x26,0x89451202,0x46397969066816674514132301)] [] [(0x34,16,21,true,[4]),(0x36,16,21,true,[6]),(0x37,16,21,true,[7]),(0x39,16,21,true,[9]),(0x46,4,4,false,[4]),(0x47,21,22,true,[7]),(0x49,21,24,true,[9]),(0x67,8,8,false,[]),(0x69,5,5,false,[]),(0x79,21,22,true,[9])]
    (by decide +kernel) ⟨d1495 lb,d1495 lb,trivial⟩

private theorem d1334 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x343969896757155614132301 :=
  GapBounds.node lb full 0x343969896757155614132301 0 [] [] [(5,16,24,true,[4]),(6,16,18,true,[4]),(0x25,16,24,true,[4]),(0x26,16,18,true,[4]),(0x35,16,24,true,[4]),(0x36,16,18,true,[4]),(0x37,16,21,true,[4,7]),(0x46,16,18,false,[4]),(0x47,16,18,false,[6]),(0x58,16,24,true,[4])]
    (by decide +kernel) trivial

private theorem d1333 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x390669896757155614132301 :=
  GapBounds.node lb full 0x390669896757155614132301 2 [(0x25,0,0x39266989670557155614132301),(0x36,0x78463424,0x69795847044546155614132301),(0x58,0x695949392313,0x48894734480447264656341201)] [] [(0x34,16,18,true,[4]),(0x37,0,0,true,[7]),(0x46,16,18,true,[6]),(0x47,16,18,true,[7]),(0x67,0,0,false,[])]
    (by decide +kernel) ⟨d1584 lb,d1524 lb,d1462 lb,trivial⟩

private theorem d1332 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x487958896757155614132301 :=
  GapBounds.node lb full 0x487958896757155614132301 0 [(0x38,0,0x38487958896757155614132301)] [] [(4,0,0,true,[9]),(0x24,2,2,true,[9]),(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x39,0,0,false,[0]),(0x46,4,4,false,[4]),(0x47,4,4,false,[4]),(0x67,21,22,true,[7,9]),(0x68,20,20,true,[8,9]),(0x78,20,20,true,[8,9]),(0x89,0,0,false,[0])]
    (by decide +kernel) ⟨d1603 lb,trivial⟩

private theorem d1331 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x486958896757155614132301 :=
  GapBounds.node lb full 0x486958896757155614132301 0 [(4,0x7867563625,0x79781449344804474656341201),(0x24,0x78675636251505,0x79781449344804474656341201),(0x37,0x786745,0x38795847784546155614132301),(0x38,0x89564635,0x37783969466816674514132301),(0x39,0x89796745,0x38795847784546155614132301),(0x78,0,0x78486958896757155614132301),(0x89,0x8979,0x78486958896757155614132301)] [] [(6,16,18,true,[3,8]),(0x26,16,18,true,[3,8]),(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x46,16,18,true,[3,8]),(0x47,4,4,false,[4]),(0x49,4,4,false,[]),(0x68,16,18,true,[3,8]),(0x79,21,22,true,[7,9])]
    (by decide +kernel) ⟨d1474 lb,d1474 lb,d1535 lb,d1497 lb,d1535 lb,d1602 lb,d1602 lb,trivial⟩

private theorem d1330 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x66958896757155614132301 :=
  GapBounds.node lb full 0x66958896757155614132301 2 [(0x37,0x796959483923,0x14482449044827264656341201),(0x39,0x695949392313,0x48894734480447264656341201),(0x49,0x895645362512,0x34470779482778265624341201),(0x68,0,0x68066958896757155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x38,4,4,true,[8]),(0x46,16,18,true,[3,6]),(0x47,8,8,true,[7]),(0x48,16,18,true,[3,8]),(0x67,0,0,false,[]),(0x69,0,0,false,[]),(0x78,8,8,false,[]),(0x79,0,0,true,[9]),(0x89,4,4,false,[])]
    (by decide +kernel) ⟨d1443 lb,d1462 lb,d1435 lb,d1601 lb,trivial⟩

private theorem d1329 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x66858896757155614132301 :=
  GapBounds.node lb full 0x66858896757155614132301 2 [(0x37,0,0x6685889376757155614132301),(0x38,0x78584838,0x48893767450557155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x39,4,4,true,[9]),(0x46,16,18,true,[3,6]),(0x47,8,8,true,[7]),(0x48,16,18,true,[3,8]),(0x49,16,18,true,[3,9]),(0x67,0,0,false,[]),(0x68,0,0,false,[]),(0x69,16,24,true,[3,9]),(0x78,8,8,false,[]),(0x79,0,0,true,[9]),(0x89,21,22,true,[7,9])]
    (by decide +kernel) ⟨d1599 lb,d1574 lb,trivial⟩

private theorem d1328 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x566906686757155614132301 :=
  GapBounds.node lb full 0x566906686757155614132301 2 [(0x26,0x67453623,0x45481447344804474656341201),(0x37,0x785646,0x45493848580557155614132301),(0x38,0x785848,0x37674669066816674514132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x39,4,4,true,[9]),(0x46,16,18,true,[3,6]),(0x47,8,8,true,[7]),(0x48,9,9,true,[8]),(0x49,16,17,true,[3,9]),(0x67,0,0,false,[]),(0x68,0,1,false,[]),(0x69,7,7,false,[]),(0x78,8,8,false,[]),(0x79,8,8,true,[9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1472 lb,d1576 lb,d1487 lb,trivial⟩

private theorem d1327 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x266906686757155614132301 :=
  GapBounds.node lb full 0x266906686757155614132301 3 [(0x37,0x786757473623,0x68481447344804474656341201),(0x38,0x6848342312,0x57252434480447264656341201),(0x56,0x67453623,0x45481447344804474656341201)] [] [(0x34,4,4,false,[]),(0x36,8,8,false,[]),(0x39,4,4,true,[9]),(0x46,16,18,true,[3,6]),(0x47,8,8,true,[7]),(0x48,9,9,true,[8]),(0x49,16,18,true,[3,9]),(0x67,8,8,true,[7]),(0x68,21,22,true,[7,8]),(0x69,2,2,false,[]),(0x78,8,8,false,[]),(0x79,2,2,true,[9]),(0x89,2,3,true,[9])]
    (by decide +kernel) ⟨d1473 lb,d1458 lb,d1472 lb,trivial⟩

private theorem d1326 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x590548476757155614132301 :=
  GapBounds.node lb full 0x590548476757155614132301 2 [] [] [(0x24,8,8,true,[7]),(0x25,9,9,true,[7]),(0x36,4,4,true,[6]),(0x37,8,8,false,[4]),(0x38,5,5,true,[8]),(0x39,4,4,true,[9]),(0x45,8,8,true,[7]),(0x68,16,18,true,[3,7]),(0x69,21,22,true,[7,9]),(0x78,8,8,false,[4]),(0x79,8,8,false,[4]),(0x89,16,18,true,[3,7,9])]
    (by decide +kernel) trivial

private theorem d1325 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x685889376757155614132301 :=
  GapBounds.node lb full 0x685889376757155614132301 0 [(6,0,0x6685889376757155614132301),(0x26,0x1202,0x6685889376757155614132301),(0x39,0,0x39685889376757155614132301)] [(0x34,0x896747352501,0x493448270447264656341201),(0x49,0x8978685845382501,0x493448270447264656341201)] [(0x36,5,5,false,[3]),(0x38,21,22,true,[8]),(0x46,4,4,false,[4]),(0x48,21,22,true,[8]),(0x69,5,5,false,[]),(0x89,21,22,true,[9])]
    (by decide +kernel) ⟨d1599 lb,d1599 lb,d1600 lb,trivial⟩

private theorem d1324 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x363989376757155614132301 :=
  GapBounds.node lb full 0x363989376757155614132301 0 [(3,0,0x3343989376757155614132301),(0x23,0x1202,0x3343989376757155614132301),(0x34,0x231202,0x3343989376757155614132301),(0x38,0x231202,0x3343989376757155614132301)] [] [(5,16,24,true,[9]),(0x25,16,24,true,[9]),(0x35,16,24,true,[9]),(0x46,16,21,true,[6,9]),(0x49,16,24,false,[5]),(0x58,16,24,true,[9]),(0x69,4,4,false,[])]
    (by decide +kernel) ⟨d1598 lb,d1598 lb,d1598 lb,d1598 lb,trivial⟩

private theorem d1323 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x353989376757155614132301 :=
  GapBounds.node lb full 0x353989376757155614132301 0 [(0x45,0x56,0x35893837574546155614132301),(0x46,0,0x35893837574546155614132301)] [(0x49,0x783412,0x694549482778265624341201)] [(0x56,16,24,true,[9]),(0x59,4,4,false,[]),(0x69,4,4,false,[])]
    (by decide +kernel) ⟨d1534 lb,d1534 lb,trivial⟩

private theorem d1322 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x343989376757155614132301 :=
  GapBounds.node lb full 0x343989376757155614132301 0 [(3,0,0x3343989376757155614132301),(5,0x675848372513,0x29797834480447264656341201),(0x23,0x1202,0x3343989376757155614132301),(0x25,0x7868584837231505,0x29797834480447264656341201),(0x35,0x231202,0x3343989376757155614132301),(0x36,0x231202,0x3343989376757155614132301),(0x38,0x231202,0x3343989376757155614132301),(0x58,0x674837251303,0x24297978480447264656341201)] [(0x49,0x8967594937231202,0x797848270447264656341201)] [(0x46,16,18,true,[6]),(0x69,4,4,false,[])]
    (by decide +kernel) ⟨d1598 lb,d1468 lb,d1598 lb,d1468 lb,d1598 lb,d1598 lb,d1598 lb,d1469 lb,trivial⟩

private theorem d1321 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x366938376757155614132301 :=
  GapBounds.node lb full 0x366938376757155614132301 0 [(5,0x897868342313,0x48894734480447264656341201),(0x25,0x897868342301,0x48894734480447264656341201)] [] [(0x46,16,18,true,[6]),(0x48,5,5,true,[8]),(0x49,8,8,true,[9]),(0x68,9,9,false,[]),(0x69,8,8,false,[]),(0x89,16,21,true,[9])]
    (by decide +kernel) ⟨d1462 lb,d1462 lb,trivial⟩

private theorem d1320 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x66938376757155614132301 :=
  GapBounds.node lb full 0x66938376757155614132301 2 [(0x25,0x89786858483823,0x89144734480447264656341201),(0x35,0x89786858342313,0x48894734480447264656341201)] [] [(0x46,16,18,true,[6]),(0x48,5,5,true,[8]),(0x49,16,18,true,[9]),(0x68,16,21,true,[8]),(0x69,0,0,false,[]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1461 lb,d1462 lb,trivial⟩

private theorem d1319 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x593538376757155614132301 :=
  GapBounds.node lb full 0x593538376757155614132301 0 [(5,0x897868342313,0x48894734480447264656341201),(0x25,0x897868342301,0x48894734480447264656341201),(0x45,0x78685845251303,0x14482449044827264656341201),(0x46,0x78574534,0x38795847784546155614132301),(0x49,0,0x49593538376757155614132301),(0x69,0,0x69593538376757155614132301)] [] [(0x48,5,5,true,[8]),(0x68,16,21,true,[8]),(0x89,16,21,true,[9])]
    (by decide +kernel) ⟨d1462 lb,d1462 lb,d1443 lb,d1535 lb,d1596 lb,d1597 lb,trivial⟩

private theorem d1318 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x563538376757155614132301 :=
  GapBounds.node lb full 0x563538376757155614132301 0 [(5,0x8946342512,0x67232747794804474656341201),(0x25,0x8946341505,0x67232747794804474656341201),(0x49,0x89786756,0x67363938786816674514132301)] [] [(0x45,4,4,false,[4]),(0x46,21,22,true,[6]),(0x48,5,5,true,[8]),(0x58,5,5,false,[]),(0x59,5,5,false,[5]),(0x68,16,21,true,[8]),(0x69,21,22,true,[9]),(0x89,16,21,true,[9])]
    (by decide +kernel) ⟨d1481 lb,d1481 lb,d1505 lb,trivial⟩

private theorem d1317 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x453538376757155614132301 :=
  GapBounds.node lb full 0x453538376757155614132301 0 [(4,0x896757452512,0x28893449044827264656341201),(0x24,0x896757451505,0x28893449044827264656341201),(0x49,0x78685845251303,0x14482449044827264656341201),(0x58,0x8978473412,0x69454979482778265624341201),(0x69,0x7867564534,0x38795847784546155614132301)] [] [(0x46,4,4,false,[4]),(0x48,4,4,false,[]),(0x56,16,18,true,[6]),(0x59,16,18,true,[9]),(0x68,16,18,true,[5]),(0x89,16,21,true,[9])]
    (by decide +kernel) ⟨d1444 lb,d1444 lb,d1443 lb,d1436 lb,d1535 lb,trivial⟩

private theorem d1316 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x588936376757155614132301 :=
  GapBounds.node lb full 0x588936376757155614132301 0 [] [] [(0x34,16,18,true,[4]),(0x38,5,5,false,[3]),(0x39,5,6,false,[3]),(0x46,8,8,true,[6]),(0x48,16,18,true,[8]),(0x49,16,18,true,[9]),(0x68,8,8,false,[]),(0x69,16,21,true,[9]),(0x89,7,7,false,[])]
    (by decide +kernel) trivial

private theorem d1315 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x388936376757155614132301 :=
  GapBounds.node lb full 0x388936376757155614132301 0 [(5,0x5634,0x48893767450557155614132301),(0x25,0x56341202,0x48893767450557155614132301)] [] [(0x46,8,8,true,[6]),(0x48,16,18,true,[8]),(0x49,16,18,true,[9]),(0x68,8,8,false,[]),(0x69,16,21,true,[9]),(0x89,5,6,false,[])]
    (by decide +kernel) ⟨d1574 lb,d1574 lb,trivial⟩

private theorem d1314 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x698934376757155614132301 :=
  GapBounds.node lb full 0x698934376757155614132301 0 [(5,0,0x5698934376757155614132301),(0x25,0x1202,0x5698934376757155614132301),(0x38,0x897967564534,0x39797869466816674514132301),(0x58,0x79251303,0x67698907792778244656341201)] [] [(6,16,18,true,[4]),(0x26,16,18,true,[4]),(0x36,16,18,true,[4]),(0x39,16,21,true,[4,9]),(0x46,16,18,false,[4]),(0x49,16,18,false,[6])]
    (by decide +kernel) ⟨d1595 lb,d1595 lb,d1500 lb,d1442 lb,trivial⟩

private theorem d1313 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x388934376757155614132301 :=
  GapBounds.node lb full 0x388934376757155614132301 0 [(5,0x89672512,0x37780779277846265624341201),(0x25,0x89671505,0x37780779277846265624341201),(0x49,0x7867573412,0x69454979482778265624341201),(0x69,0x897967564534,0x39797869466816674514132301),(0x89,0x231202,0x89033834376757155614132301)] [] [(0x46,8,8,true,[6]),(0x48,5,5,true,[8]),(0x68,16,18,true,[4])]
    (by decide +kernel) ⟨d1431 lb,d1431 lb,d1436 lb,d1500 lb,d1593 lb,trivial⟩

private theorem d1312 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x893834376757155614132301 :=
  GapBounds.node lb full 0x893834376757155614132301 0 [(3,0,0x89033834376757155614132301),(5,0x6747352513,0x34498924270447264656341201),(0x23,0x1202,0x89033834376757155614132301),(0x25,0x6747231505,0x34498924270447264656341201),(0x35,0x231202,0x89033834376757155614132301),(0x36,0x231202,0x89033834376757155614132301),(0x38,0x231202,0x89033834376757155614132301),(0x58,0x8967594935251303,0x47792928480447264656341201)] [(0x49,0x8967594937231202,0x797848270447264656341201)] [(0x46,16,18,true,[6]),(0x69,16,18,true,[4])]
    (by decide +kernel) ⟨d1593 lb,d1447 lb,d1593 lb,d1447 lb,d1593 lb,d1593 lb,d1593 lb,d1455 lb,trivial⟩

private theorem d1311 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x693834376757155614132301 :=
  GapBounds.node lb full 0x693834376757155614132301 0 [(5,0x56,0x59053834376757155614132301),(0x25,0x561202,0x59053834376757155614132301)] [] [(3,21,22,true,[9]),(6,16,18,true,[4]),(0x23,21,22,true,[9]),(0x26,16,18,true,[4]),(0x35,21,22,true,[9]),(0x36,16,18,true,[4]),(0x39,21,22,true,[9]),(0x48,5,5,true,[8]),(0x49,16,18,false,[6]),(0x89,16,21,true,[4,9])]
    (by decide +kernel) ⟨d1594 lb,d1594 lb,trivial⟩

private theorem d1310 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x53834376757155614132301 :=
  GapBounds.node lb full 0x53834376757155614132301 2 [(0x23,0,0x25033834376757155614132301),(0x35,0x23,0x25033834376757155614132301),(0x36,0x23,0x25033834376757155614132301),(0x39,0x23,0x25033834376757155614132301),(0x58,0x786858482313,0x47243428480447264656341201),(0x59,0,0x59053834376757155614132301),(0x69,0x56,0x59053834376757155614132301),(0x89,0x6747352513,0x34498924270447264656341201)] [] [(0x45,16,18,true,[5]),(0x46,16,18,true,[6]),(0x48,5,5,true,[8]),(0x49,5,5,true,[9]),(0x56,0,1,false,[]),(0x68,16,18,true,[4])]
    (by decide +kernel) ⟨d1592 lb,d1592 lb,d1592 lb,d1592 lb,d1456 lb,d1594 lb,d1594 lb,d1447 lb,trivial⟩

private theorem d1309 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x33834376757155614132301 :=
  GapBounds.node lb full 0x33834376757155614132301 2 [(0x25,0,0x25033834376757155614132301),(0x35,0x23,0x25033834376757155614132301),(0x89,0,0x89033834376757155614132301)] [] [(0x34,0,0,false,[]),(0x36,0,0,false,[3]),(0x38,0,0,false,[]),(0x39,0,0,false,[3]),(0x46,8,8,true,[6]),(0x48,5,5,true,[8]),(0x49,5,5,true,[9]),(0x68,16,18,true,[4]),(0x69,21,22,true,[9])]
    (by decide +kernel) ⟨d1592 lb,d1592 lb,d1593 lb,trivial⟩

private theorem d1308 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x56779894757155614132301 :=
  GapBounds.node lb full 0x56779894757155614132301 2 [(0x26,0x79675848382312,0x27297834480447264656341201),(0x37,0x7856342412,0x6676949482778265624341201),(0x45,0x89796959,0x68495878044546155614132301)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x46,4,4,false,[4]),(0x47,21,22,true,[7]),(0x56,5,5,false,[5]),(0x57,0,1,false,[])]
    (by decide +kernel) ⟨d1466 lb,d1434 lb,d1531 lb,trivial⟩

private theorem d1307 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x798904484757155614132301 :=
  GapBounds.node lb full 0x798904484757155614132301 2 [(0x25,0x7869342312,0x37780779277846265624341201),(0x37,0x7857351402,0x69454979482778265624341201),(0x45,0x8946362512,0x34470779482778265624341201),(0x46,0x685747362513,0x29797849344804474656341201),(0x58,0x895645362512,0x34470779482778265624341201)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x47,0,0,false,[]),(0x67,20,23,true,[7])]
    (by decide +kernel) ⟨d1431 lb,d1436 lb,d1435 lb,d1480 lb,d1435 lb,trivial⟩

private theorem d1306 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x398904484757155614132301 :=
  GapBounds.node lb full 0x398904484757155614132301 2 [(0x25,0x796748382312,0x27297834480447264656341201),(0x34,0x783424,0x69795847044546155614132301),(0x36,0x786957352513,0x29797834480447264656341201),(0x37,0x7857351402,0x69454979482778265624341201),(0x45,0x796748382512,0x27297834480447264656341201),(0x46,0x8979574535241401,0x79363878466816674514132301),(0x58,0x79675845382512,0x27297834480447264656341201)] [] [(0x47,0,0,false,[]),(0x67,8,8,true,[7])]
    (by decide +kernel) ⟨d1466 lb,d1524 lb,d1468 lb,d1436 lb,d1466 lb,d1503 lb,d1466 lb,trivial⟩

private theorem d1305 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x894904484757155614132301 :=
  GapBounds.node lb full 0x894904484757155614132301 2 [(0x24,0,0x89244904484757155614132301),(0x37,0,0x37894904484757155614132301),(0x39,0,0x39894904484757155614132301),(0x69,0x7868,0x89794958044746155614132301),(0x79,0,0x79894904484757155614132301)] [] [(0x25,16,17,true,[3,9]),(0x36,4,4,true,[6]),(0x38,5,5,true,[8]),(0x45,16,17,true,[3,9]),(0x58,16,17,true,[3,9]),(0x67,8,8,true,[7]),(0x68,21,25,true,[8,9]),(0x78,8,8,false,[])]
    (by decide +kernel) ⟨d1587 lb,d1589 lb,d1590 lb,d1571 lb,d1591 lb,trivial⟩

private theorem d1304 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x694904484757155614132301 :=
  GapBounds.node lb full 0x694904484757155614132301 2 [(0x37,0,0x37694904484757155614132301)] [] [(0x24,2,3,true,[9]),(0x25,16,17,true,[3,9]),(0x36,16,17,true,[6,9]),(0x38,5,5,true,[8]),(0x39,2,3,false,[2]),(0x45,16,17,true,[3,9]),(0x67,8,8,true,[7]),(0x68,21,25,true,[8,9]),(0x78,8,8,false,[]),(0x79,2,3,false,[2]),(0x89,2,3,false,[2])]
    (by decide +kernel) ⟨d1588 lb,trivial⟩

private theorem d1303 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x454904484757155614132301 :=
  GapBounds.node lb full 0x454904484757155614132301 2 [(0x25,0x35,0x46672669066816674514132301),(0x37,0x78,0x45493848580557155614132301)] [] [(0x35,7,7,false,[]),(0x36,4,4,true,[6]),(0x38,5,5,true,[8]),(0x39,5,5,true,[9]),(0x56,0,4,false,[]),(0x57,0,0,false,[]),(0x58,18,20,true,[3,7]),(0x59,7,7,false,[]),(0x67,8,8,true,[7]),(0x68,18,21,true,[3,8]),(0x69,16,17,true,[3,9]),(0x78,8,8,false,[]),(0x79,8,8,true,[9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1482 lb,d1576 lb,trivial⟩

private theorem d1302 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x244904484757155614132301 :=
  GapBounds.node lb full 0x244904484757155614132301 3 [(0x37,0x78453623,0x68481447344804474656341201),(0x45,0x35,0x46672669066816674514132301),(0x48,0,0x48244904484757155614132301),(0x89,0,0x89244904484757155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x38,5,5,true,[8]),(0x39,5,5,true,[9]),(0x46,18,21,true,[3,6]),(0x47,8,8,true,[7]),(0x49,2,2,false,[]),(0x67,8,8,true,[7]),(0x68,18,21,true,[3,8]),(0x69,2,3,true,[9]),(0x78,8,8,false,[]),(0x79,2,2,true,[9])]
    (by decide +kernel) ⟨d1473 lb,d1482 lb,d1586 lb,d1587 lb,trivial⟩

private theorem d1301 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x894604484757155614132301 :=
  GapBounds.node lb full 0x894604484757155614132301 2 [(0x24,0x897968574723,0x17797849344804474656341201),(0x25,0x78695723,0x17797849344804474656341201),(0x36,0x7869572313,0x29797849344804474656341201),(0x37,0x89796857472313,0x29797849344804474656341201),(0x39,0x8979574535241401,0x79363878466816674514132301),(0x45,0x8979,0x45590558784546155614132301),(0x48,0x89796856463625,0x17797849344804474656341201),(0x58,0x7869563625,0x17797849344804474656341201),(0x69,0x786757362513,0x29797849344804474656341201),(0x79,0x685747362513,0x29797849344804474656341201)] [] [(0x34,0,0,false,[3]),(0x47,0,0,false,[]),(0x49,0,0,false,[]),(0x67,8,8,true,[7])]
    (by decide +kernel) ⟨d1478 lb,d1478 lb,d1480 lb,d1480 lb,d1503 lb,d1546 lb,d1478 lb,d1478 lb,d1480 lb,d1480 lb,trivial⟩

private theorem d1300 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x454604484757155614132301 :=
  GapBounds.node lb full 0x454604484757155614132301 2 [(0x25,0x783623,0x45481447344804474656341201),(0x36,0x8979675635,0x37674669066816674514132301),(0x37,0x7856463625,0x68481447344804474656341201),(0x59,0x8967,0x49585745044746155614132301),(0x89,0x8979,0x45590558784546155614132301)] [] [(0x35,16,17,true,[5,6]),(0x38,5,5,true,[8]),(0x39,16,17,true,[6,9]),(0x56,4,4,false,[]),(0x57,0,0,false,[]),(0x58,18,20,true,[3,7]),(0x67,8,8,true,[7]),(0x68,16,17,true,[3,8]),(0x69,16,17,true,[3,9]),(0x78,8,8,false,[]),(0x79,8,8,true,[9])]
    (by decide +kernel) ⟨d1472 lb,d1487 lb,d1473 lb,d1557 lb,d1546 lb,trivial⟩

private theorem d1299 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x244604484757155614132301 :=
  GapBounds.node lb full 0x244604484757155614132301 3 [(0x36,0x342312,0x57252434480447264656341201),(0x37,0x78453623,0x68481447344804474656341201),(0x45,0x783623,0x45481447344804474656341201),(0x48,0,0x48244604484757155614132301),(0x49,0x894536,0x47244958044746155614132301),(0x89,0x897968574723,0x17797849344804474656341201)] [] [(0x34,4,4,false,[]),(0x38,5,5,true,[8]),(0x39,16,18,true,[7,9]),(0x46,2,2,false,[]),(0x47,8,8,true,[7]),(0x67,2,2,true,[7]),(0x68,2,2,true,[8]),(0x69,2,3,true,[9]),(0x78,8,8,false,[]),(0x79,8,8,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1473 lb,d1472 lb,d1585 lb,d1566 lb,d1478 lb,trivial⟩

private theorem d1298 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x460448374757155614132301 :=
  GapBounds.node lb full 0x460448374757155614132301 2 [(0x24,0x78453623,0x68481447344804474656341201),(0x25,0x6745342312,0x57252434480447264656341201),(0x45,0x7856463625,0x68481447344804474656341201),(0x89,0x89796857472313,0x29797849344804474656341201)] [] [(0x34,0,0,false,[3]),(0x36,8,8,true,[6]),(0x38,16,18,true,[8]),(0x39,16,18,true,[9]),(0x48,0,0,false,[]),(0x49,0,0,false,[4]),(0x68,16,21,true,[8]),(0x69,16,21,true,[9])]
    (by decide +kernel) ⟨d1473 lb,d1458 lb,d1473 lb,d1480 lb,trivial⟩

private theorem d1297 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x475669890557155614132301 :=
  GapBounds.node lb full 0x475669890557155614132301 2 [] [(0x39,0x786957472313,0x784934480447264656341201)] [(0x25,16,18,true,[3,7]),(0x34,4,4,false,[]),(0x35,0,0,false,[3]),(0x36,4,4,true,[6]),(0x37,8,9,false,[5,8]),(0x45,16,18,true,[3,7]),(0x46,21,24,true,[6,9]),(0x49,0,0,true,[9]),(0x57,0,0,false,[]),(0x58,16,18,true,[3,7]),(0x67,16,18,true,[3,7]),(0x69,0,1,false,[]),(0x79,8,9,false,[5,8])]
    (by decide +kernel) trivial

private theorem d1296 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x563969890557155614132301 :=
  GapBounds.node lb full 0x563969890557155614132301 2 [] [(0x47,0x786957472313,0x784934480447264656341201)] [(0x25,18,24,true,[3]),(0x34,16,24,true,[4]),(0x35,0,0,false,[3]),(0x36,16,24,true,[6]),(0x37,16,24,true,[7]),(0x45,18,24,true,[3]),(0x46,21,24,true,[6]),(0x57,0,0,false,[]),(0x58,18,24,true,[3]),(0x67,21,24,true,[7])]
    (by decide +kernel) trivial

private theorem d1295 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x396989670557155614132301 :=
  GapBounds.node lb full 0x396989670557155614132301 2 [(0x26,0,0x39266989670557155614132301)] [] [(0x34,16,24,true,[4]),(0x35,16,24,true,[5]),(0x36,5,6,false,[3]),(0x37,0,0,true,[7]),(0x45,18,24,true,[3]),(0x46,4,4,false,[4]),(0x47,21,22,true,[7]),(0x56,5,5,false,[5]),(0x57,0,0,false,[])]
    (by decide +kernel) ⟨d1584 lb,trivial⟩

private theorem d1294 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x266989670557155614132301 :=
  GapBounds.node lb full 0x266989670557155614132301 3 [(0x37,0x786957472312,0x34470779482778265624341201),(0x39,0,0x39266989670557155614132301),(0x49,0x89796945,0x68255878044546155614132301),(0x56,0x89796857473625,0x48588957044546155614132301)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x45,16,18,true,[3,5]),(0x46,16,18,true,[3,6]),(0x47,16,18,true,[3,7]),(0x57,0,0,false,[]),(0x59,2,2,true,[9]),(0x67,2,2,false,[]),(0x69,2,2,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1435 lb,d1584 lb,d1529 lb,d1527 lb,trivial⟩

private theorem d1293 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x562668670557155614132301 :=
  GapBounds.node lb full 0x562668670557155614132301 3 [(0x37,0x67584838,0x25574504473646155614132301),(0x38,0x7867584838,0x25574504473646155614132301),(0x59,0x67453623,0x45481447344804474656341201)] [] [(0x34,4,4,false,[]),(0x35,0,0,false,[3]),(0x36,4,4,true,[6]),(0x39,16,17,true,[6,9]),(0x45,0,0,false,[4]),(0x46,16,17,true,[3,6]),(0x47,8,8,true,[7]),(0x48,16,18,true,[3,8]),(0x49,16,18,true,[3,9]),(0x57,0,0,false,[]),(0x58,0,0,false,[]),(0x67,8,8,true,[7]),(0x68,16,17,true,[3,8]),(0x69,16,17,true,[3,9]),(0x78,8,8,false,[]),(0x79,21,22,true,[8,9]),(0x89,21,22,true,[7,9])]
    (by decide +kernel) ⟨d1510 lb,d1510 lb,d1472 lb,trivial⟩

private theorem d1292 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x674948580557155614132301 :=
  GapBounds.node lb full 0x674948580557155614132301 2 [(0x24,0,0x67244948580557155614132301),(0x25,0x89796745,0x79244958044746155614132301),(0x37,0,0x37674948580557155614132301),(0x38,0,0x67493848580557155614132301),(0x45,0x89796856,0x89674669066816674514132301),(0x46,0,0x46674948580557155614132301),(0x78,0,0x78674948580557155614132301),(0x79,0,0x79674948580557155614132301)] [] [(0x36,4,4,true,[6]),(0x39,5,5,true,[9]),(0x68,16,17,true,[3,8]),(0x69,20,24,true,[8,9]),(0x89,9,9,false,[4])]
    (by decide +kernel) ⟨d1579 lb,d1567 lb,d1580 lb,d1577 lb,d1488 lb,d1581 lb,d1582 lb,d1583 lb,trivial⟩

private theorem d1291 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x454948580557155614132301 :=
  GapBounds.node lb full 0x454948580557155614132301 2 [(0x25,0x7835,0x46672669066816674514132301),(0x38,0,0x45493848580557155614132301),(0x67,0x89796856,0x89674669066816674514132301)] [] [(0x35,8,8,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x39,5,5,true,[9]),(0x56,8,8,false,[5]),(0x57,7,7,false,[5]),(0x59,8,8,false,[]),(0x68,7,7,true,[8]),(0x69,20,24,true,[8,9]),(0x78,9,9,true,[8]),(0x79,20,24,true,[8,9]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1482 lb,d1576 lb,d1488 lb,trivial⟩

private theorem d1290 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x244948580557155614132301 :=
  GapBounds.node lb full 0x244948580557155614132301 3 [(0x38,0x4523,0x68481447344804474656341201),(0x45,0x7835,0x46672669066816674514132301),(0x46,0,0x46244948580557155614132301),(0x47,0x67,0x46244948580557155614132301),(0x67,0,0x67244948580557155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x39,5,5,true,[9]),(0x48,2,2,false,[]),(0x49,2,2,false,[]),(0x68,2,2,true,[8]),(0x69,20,24,true,[8,9]),(0x78,2,2,true,[8]),(0x79,20,24,true,[8,9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1473 lb,d1482 lb,d1578 lb,d1578 lb,d1579 lb,trivial⟩

private theorem d1289 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x493848580557155614132301 :=
  GapBounds.node lb full 0x493848580557155614132301 2 [(0x24,0x4523,0x68481447344804474656341201),(0x25,0x796845342312,0x57252434480447264656341201),(0x45,0,0x45493848580557155614132301),(0x67,0,0x67493848580557155614132301)] [] [(0x36,7,7,true,[6]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x69,20,24,true,[9]),(0x79,20,24,true,[9])]
    (by decide +kernel) ⟨d1473 lb,d1458 lb,d1576 lb,d1577 lb,trivial⟩

private theorem d1288 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x785625580557155614132301 :=
  GapBounds.node lb full 0x785625580557155614132301 3 [(0x38,0x2413,0x47347978284804474656341201),(0x47,0x89786757473524,0x46797869066816674514132301),(0x49,0x89786756,0x89672669066816674514132301),(0x68,0x785848,0x37255747044546155614132301),(0x79,0x56463524,0x46797869066816674514132301)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x39,16,17,true,[8,9]),(0x45,2,2,false,[4]),(0x46,7,7,true,[6]),(0x48,2,2,true,[8]),(0x57,5,5,false,[5]),(0x58,2,2,false,[]),(0x59,2,2,false,[5]),(0x67,18,19,true,[3,7]),(0x69,18,19,true,[3,9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1470 lb,d1493 lb,d1483 lb,d1517 lb,d1493 lb,trivial⟩

private theorem d1287 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x488967450557155614132301 :=
  GapBounds.node lb full 0x488967450557155614132301 2 [(0x37,0,0x48893767450557155614132301),(0x68,0,0x68488967450557155614132301)] [] [(0x35,8,8,true,[5]),(0x36,4,4,true,[6]),(0x38,16,18,true,[5,8]),(0x39,4,4,true,[9]),(0x56,16,18,true,[3,6]),(0x57,8,8,true,[7]),(0x58,8,8,false,[]),(0x59,16,18,true,[3,9]),(0x69,18,24,true,[3,9]),(0x78,21,24,true,[8,9]),(0x79,0,0,true,[9]),(0x89,0,4,false,[])]
    (by decide +kernel) ⟨d1574 lb,d1575 lb,trivial⟩

private theorem d1286 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x587867450557155614132301 :=
  GapBounds.node lb full 0x587867450557155614132301 2 [(0x47,0x56362513,0x47347978284804474656341201)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x36,4,4,true,[6]),(0x39,16,18,true,[9]),(0x45,0,0,false,[]),(0x46,4,4,false,[4]),(0x49,0,0,false,[4]),(0x56,16,18,true,[3]),(0x59,20,21,true,[9]),(0x69,21,22,true,[9])]
    (by decide +kernel) ⟨d1470 lb,trivial⟩

private theorem d1285 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x477867450557155614132301 :=
  GapBounds.node lb full 0x477867450557155614132301 2 [(0x38,0x7856453625,0x37572445044746155614132301),(0x58,0x56362513,0x47347978284804474656341201)] [] [(0x35,8,8,true,[5]),(0x36,4,4,true,[6]),(0x37,16,18,true,[5,7]),(0x39,16,18,true,[5,9]),(0x56,16,18,true,[3,6]),(0x57,8,8,false,[]),(0x59,16,18,true,[3,9]),(0x67,21,22,true,[7,8]),(0x69,21,22,true,[8,9]),(0x79,21,24,true,[8,9])]
    (by decide +kernel) ⟨d1551 lb,d1470 lb,trivial⟩

private theorem d1284 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387867450557155614132301 :=
  GapBounds.node lb full 0x387867450557155614132301 2 [(0x47,0x7856453625,0x37572445044746155614132301)] [] [(0x34,0,1,false,[3]),(0x35,16,18,true,[5]),(0x36,16,18,true,[5]),(0x39,16,21,true,[9]),(0x46,4,4,false,[4]),(0x49,0,0,false,[4]),(0x56,16,18,true,[6]),(0x59,16,18,true,[9]),(0x69,21,22,true,[9])]
    (by decide +kernel) ⟨d1551 lb,trivial⟩

private theorem d1283 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x893767450557155614132301 :=
  GapBounds.node lb full 0x893767450557155614132301 2 [(0x48,0,0x48893767450557155614132301)] [] [(0x34,0,1,false,[3]),(0x35,16,18,true,[5]),(0x36,16,18,true,[5]),(0x39,0,5,true,[9]),(0x46,4,4,false,[4]),(0x49,0,0,false,[4]),(0x56,16,18,true,[6]),(0x59,16,18,true,[9]),(0x69,18,24,true,[9])]
    (by decide +kernel) ⟨d1574 lb,trivial⟩

private theorem d1282 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x683767450557155614132301 :=
  GapBounds.node lb full 0x683767450557155614132301 2 [(0x39,0,0x39683767450557155614132301)] [] [(0x26,16,18,true,[5]),(0x34,0,1,false,[3]),(0x35,16,18,false,[6]),(0x38,21,22,true,[8]),(0x46,16,18,true,[5]),(0x48,0,1,false,[]),(0x49,0,0,false,[4]),(0x58,16,18,false,[6]),(0x59,16,18,false,[6]),(0x89,21,22,true,[9])]
    (by decide +kernel) ⟨d1573 lb,trivial⟩

private theorem d1281 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x353979894746155614132301 :=
  GapBounds.node lb full 0x353979894746155614132301 0 [(3,0x897959231301,0x35393858784546155614132301),(0x23,0x89795923,0x35393858784546155614132301),(0x37,0x897959,0x35393858784546155614132301),(0x38,0x897959,0x35393858784546155614132301)] [] [(4,16,24,true,[5]),(0x24,16,24,true,[5]),(0x34,16,24,true,[5]),(0x48,16,24,true,[5]),(0x56,16,24,false,[4]),(0x57,16,18,true,[6]),(0x67,7,7,false,[4])]
    (by decide +kernel) ⟨d1548 lb,d1548 lb,d1548 lb,d1548 lb,trivial⟩

private theorem d1280 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x787948894746155614132301 :=
  GapBounds.node lb full 0x787948894746155614132301 0 [(0x38,0x786748382501,0x89493448270447264656341201),(0x39,0x897969594939,0x67363938786816674514132301)] [] [(7,16,18,true,[3,6]),(0x27,16,18,true,[3,6]),(0x35,5,5,false,[]),(0x36,7,8,false,[7]),(0x37,5,5,true,[7]),(0x57,16,18,true,[3,6]),(0x58,5,5,false,[5]),(0x59,20,21,true,[6,9]),(0x67,7,7,false,[]),(0x68,7,8,false,[7]),(0x69,7,8,false,[7])]
    (by decide +kernel) ⟨d1452 lb,d1505 lb,trivial⟩

private theorem d1279 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x697978584746155614132301 :=
  GapBounds.node lb full 0x697978584746155614132301 0 [(4,0x895646362513,0x28797849344804474656341201),(5,0x8956362513,0x28797849344804474656341201),(0x24,0x894536231505,0x28797849344804474656341201),(0x25,0x8936231505,0x28797849344804474656341201),(0x45,0,0x69795847784546155614132301)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x36,16,18,false,[7]),(0x38,16,18,false,[7]),(0x47,16,18,true,[3]),(0x57,16,18,true,[3]),(0x68,9,9,false,[7])]
    (by decide +kernel) ⟨d1479 lb,d1479 lb,d1479 lb,d1479 lb,d1537 lb,trivial⟩

private theorem d1278 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x397978584746155614132301 :=
  GapBounds.node lb full 0x397978584746155614132301 0 [(4,0x8978675845382313,0x29493448270447264656341201),(5,0x89786748382313,0x29493448270447264656341201),(0x24,0x8978675845382301,0x29493448270447264656341201),(0x25,0x89786748382301,0x29493448270447264656341201),(0x34,0x897867482501,0x29493448270447264656341201),(0x35,0x89786758452501,0x29493448270447264656341201),(0x45,0x89786748382501,0x29493448270447264656341201)] [] [(7,16,18,true,[6]),(0x27,16,18,true,[6]),(0x36,16,18,false,[7]),(0x38,9,9,false,[7]),(0x47,16,18,true,[6]),(0x57,16,18,true,[6]),(0x68,16,18,false,[7])]
    (by decide +kernel) ⟨d1451 lb,d1451 lb,d1451 lb,d1451 lb,d1451 lb,d1451 lb,d1451 lb,trivial⟩

private theorem d1277 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x796878584746155614132301 :=
  GapBounds.node lb full 0x796878584746155614132301 0 [(4,0,0x79565878066816674514132301),(5,0x45,0x79565878066816674514132301),(0x24,0x1202,0x79565878066816674514132301),(0x25,0x451202,0x79565878066816674514132301),(0x45,0,0x68795847784546155614132301)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x36,16,18,false,[7]),(0x39,16,18,false,[7]),(0x47,16,18,true,[3]),(0x57,16,18,true,[3]),(0x69,20,21,true,[9])]
    (by decide +kernel) ⟨d1496 lb,d1496 lb,d1496 lb,d1496 lb,d1536 lb,trivial⟩

private theorem d1276 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x793878584746155614132301 :=
  GapBounds.node lb full 0x793878584746155614132301 0 [(4,0x241401,0x38795847784546155614132301),(5,0x45241401,0x38795847784546155614132301),(0x24,0x24,0x38795847784546155614132301),(0x25,0x4524,0x38795847784546155614132301),(0x45,0,0x38795847784546155614132301)] [] [(7,16,18,true,[6]),(0x27,16,18,true,[6]),(0x36,16,18,false,[7]),(0x39,20,21,true,[6,9]),(0x47,16,18,true,[6]),(0x57,16,18,true,[6]),(0x69,16,18,false,[7])]
    (by decide +kernel) ⟨d1535 lb,d1535 lb,d1535 lb,d1535 lb,d1535 lb,trivial⟩

private theorem d1275 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x393878584746155614132301 :=
  GapBounds.node lb full 0x393878584746155614132301 0 [] [] [(4,16,24,true,[9]),(5,16,23,true,[9]),(0x24,16,24,true,[9]),(0x25,16,23,true,[9]),(0x34,16,24,true,[9]),(0x35,16,23,true,[9]),(0x45,16,23,true,[9]),(0x67,7,7,false,[4]),(0x69,16,23,false,[5]),(0x79,16,18,true,[6])]
    (by decide +kernel) trivial

private theorem d1274 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x697989044746155614132301 :=
  GapBounds.node lb full 0x697989044746155614132301 2 [] [(0x36,0x7868341402,0x694549482778265624341201)] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x37,5,5,true,[7]),(0x45,4,24,false,[4]),(0x46,0,0,false,[]),(0x47,7,7,false,[4]),(0x56,0,2,false,[2]),(0x57,5,5,false,[5]),(0x67,7,7,false,[])]
    (by decide +kernel) trivial

private theorem d1273 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x397989044746155614132301 :=
  GapBounds.node lb full 0x397989044746155614132301 2 [] [(0x36,0x7868341402,0x694549482778265624341201)] [(0x34,16,24,true,[4]),(0x35,16,24,true,[5]),(0x37,16,18,true,[6]),(0x45,4,24,false,[4]),(0x46,0,0,false,[]),(0x47,7,7,false,[4]),(0x57,5,5,false,[5]),(0x67,7,7,false,[])]
    (by decide +kernel) trivial

private theorem d1272 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797858044746155614132301 :=
  GapBounds.node lb full 0x797858044746155614132301 2 [(0x25,0,0x79782558044746155614132301),(0x36,0x89452313,0x79784934480447264656341201),(0x38,0x241401,0x38795847784546155614132301),(0x39,0x8978675845382313,0x29493448270447264656341201),(0x45,0x56463625,0x79781449344804474656341201),(0x68,0,0x79565878066816674514132301),(0x69,0x895646362513,0x28797849344804474656341201)] [] [(0x27,16,18,true,[3,6]),(0x34,4,4,false,[]),(0x46,0,0,false,[]),(0x47,16,18,true,[3,6]),(0x48,0,0,false,[]),(0x49,23,24,true,[8,9]),(0x57,16,18,true,[3,6]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1565 lb,d1465 lb,d1535 lb,d1451 lb,d1474 lb,d1496 lb,d1479 lb,trivial⟩

private theorem d1271 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387858044746155614132301 :=
  GapBounds.node lb full 0x387858044746155614132301 2 [(0x25,0x5736,0x68255878044546155614132301),(0x36,0x57452312,0x48780779277846265624341201),(0x45,0x89786948382512,0x27297834480447264656341201),(0x49,0,0x49385878044546155614132301),(0x79,0x241401,0x38795847784546155614132301)] [] [(0x34,16,24,true,[4]),(0x37,16,18,true,[6]),(0x39,16,24,true,[9]),(0x46,0,0,false,[]),(0x47,7,7,false,[4]),(0x67,7,7,false,[]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1529 lb,d1432 lb,d1466 lb,d1530 lb,d1535 lb,trivial⟩

private theorem d1270 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x894958044746155614132301 :=
  GapBounds.node lb full 0x894958044746155614132301 2 [(0x36,0,0x36894958044746155614132301)] [] [(0x24,2,2,true,[9]),(0x25,2,2,true,[9]),(0x37,5,5,true,[7]),(0x38,16,17,true,[8,9]),(0x39,2,2,false,[2]),(0x45,16,17,true,[3,9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,2,2,false,[2]),(0x78,24,25,true,[8,9]),(0x79,2,2,false,[2])]
    (by decide +kernel) ⟨d1572 lb,trivial⟩

private theorem d1269 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x794958044746155614132301 :=
  GapBounds.node lb full 0x794958044746155614132301 2 [(0x24,0,0x79244958044746155614132301),(0x36,0x89,0x59487804453646155614132301),(0x39,0,0x39794958044746155614132301),(0x69,0,0x69794958044746155614132301),(0x89,0,0x89794958044746155614132301)] [] [(0x25,16,17,true,[3,9]),(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x45,16,17,true,[3,9]),(0x57,16,17,true,[3,9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x78,24,25,true,[8,9])]
    (by decide +kernel) ⟨d1567 lb,d1507 lb,d1569 lb,d1570 lb,d1571 lb,trivial⟩

private theorem d1268 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x454958044746155614132301 :=
  GapBounds.node lb full 0x454958044746155614132301 2 [(0x25,0x6735,0x46672669066816674514132301),(0x36,0x786756,0x37674669066816674514132301),(0x57,0,0x57454958044746155614132301)] [] [(0x35,16,17,true,[5,9]),(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x39,5,5,true,[9]),(0x56,0,0,false,[]),(0x58,8,8,false,[5]),(0x59,8,8,false,[]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,21,22,true,[6,8]),(0x79,16,17,true,[3,9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1482 lb,d1487 lb,d1568 lb,trivial⟩

private theorem d1267 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x244958044746155614132301 :=
  GapBounds.node lb full 0x244958044746155614132301 3 [(0x36,0x78342312,0x57252434480447264656341201),(0x45,0x6735,0x46672669066816674514132301),(0x47,0,0x47244958044746155614132301),(0x79,0,0x79244958044746155614132301)] [] [(0x34,4,4,false,[]),(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x39,5,5,true,[9]),(0x46,7,7,true,[6]),(0x48,21,22,true,[6,8]),(0x49,2,2,false,[]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,2,2,true,[9]),(0x78,21,22,true,[6,8]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1482 lb,d1566 lb,d1567 lb,trivial⟩

private theorem d1266 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x384858044746155614132301 :=
  GapBounds.node lb full 0x384858044746155614132301 2 [(0x24,0x7867342312,0x57252434480447264656341201),(0x25,0x23,0x68481447344804474656341201),(0x45,0x8979695635,0x37674669066816674514132301),(0x79,0x8968572313,0x29797849344804474656341201)] [] [(0x34,0,0,false,[3]),(0x36,7,7,true,[6]),(0x37,16,24,true,[7]),(0x39,16,24,true,[9]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,0,0,false,[4]),(0x67,7,7,false,[]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1473 lb,d1487 lb,d1480 lb,trivial⟩

private theorem d1265 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x364858044746155614132301 :=
  GapBounds.node lb full 0x364858044746155614132301 2 [(0x24,0x78342312,0x57252434480447264656341201),(0x25,0x7845342312,0x57252434480447264656341201),(0x45,0x783412,0x57252434480447264656341201),(0x79,0x8968572313,0x28797849344804474656341201)] [] [(0x34,0,0,false,[3]),(0x37,16,18,true,[7]),(0x38,7,7,true,[8]),(0x39,16,18,true,[9]),(0x47,0,0,false,[]),(0x49,0,0,false,[4]),(0x78,21,22,true,[8]),(0x89,21,22,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1458 lb,d1458 lb,d1479 lb,trivial⟩

private theorem d1264 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x782558044746155614132301 :=
  GapBounds.node lb full 0x782558044746155614132301 3 [(0x36,0x342312,0x78252434480447264656341201),(0x38,0x5736,0x68255878044546155614132301),(0x49,0,0x49255878044546155614132301),(0x59,0x45,0x49255878044546155614132301),(0x68,0x57,0x68255878044546155614132301),(0x79,0,0x79782558044746155614132301)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x37,16,18,true,[6,7]),(0x39,16,18,true,[6,9]),(0x45,0,0,false,[4]),(0x46,0,0,false,[]),(0x47,7,7,false,[4]),(0x48,0,0,false,[]),(0x56,2,2,false,[]),(0x57,8,8,false,[5]),(0x58,0,0,true,[8]),(0x67,7,7,false,[]),(0x69,7,7,true,[9]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1529 lb,d1528 lb,d1528 lb,d1529 lb,d1565 lb,trivial⟩

private theorem d1263 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x492558044746155614132301 :=
  GapBounds.node lb full 0x492558044746155614132301 3 [(0x36,0x897845342312,0x57252434480447264656341201),(0x45,0x6735,0x46672669066816674514132301),(0x57,0x7845,0x59482558044746155614132301),(0x78,0,0x49255878044546155614132301)] [] [(0x35,5,5,false,[]),(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x39,5,5,true,[9]),(0x56,2,2,false,[]),(0x58,2,2,false,[]),(0x59,16,17,true,[3,9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,2,2,true,[9]),(0x79,16,17,true,[3,9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1482 lb,d1564 lb,d1528 lb,trivial⟩

private theorem d1262 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x482558044746155614132301 :=
  GapBounds.node lb full 0x482558044746155614132301 3 [(0x36,0x7845342312,0x57252434480447264656341201),(0x38,0x23,0x68481447344804474656341201),(0x45,0x3623,0x45481447344804474656341201),(0x57,0,0x57482558044746155614132301),(0x59,0,0x59482558044746155614132301),(0x79,0x89685723,0x17797849344804474656341201)] [] [(0x34,0,0,false,[3]),(0x35,5,5,false,[]),(0x37,5,5,true,[7]),(0x39,16,17,true,[8,9]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,0,0,false,[4]),(0x56,2,2,false,[]),(0x58,2,2,false,[]),(0x67,7,7,false,[]),(0x68,2,2,true,[8]),(0x69,7,7,true,[9]),(0x78,2,2,true,[8]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1473 lb,d1472 lb,d1563 lb,d1564 lb,d1478 lb,trivial⟩

private theorem d1261 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x798945044746155614132301 :=
  GapBounds.node lb full 0x798945044746155614132301 2 [(0x36,0x68574639241501,0x67565958786816674514132301)] [(0x57,0x786957382712,0x784924480447465614132301)] [(0x24,16,24,true,[3,9]),(0x34,0,0,false,[3]),(0x35,16,18,true,[5,6]),(0x37,5,5,true,[7]),(0x39,4,24,false,[4]),(0x47,16,24,true,[3,9]),(0x48,16,24,true,[3,9]),(0x49,0,0,false,[]),(0x56,0,0,false,[]),(0x59,4,24,false,[4]),(0x67,7,7,false,[]),(0x69,4,24,false,[4])]
    (by decide +kernel) ⟨d1506 lb,trivial⟩

private theorem d1260 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x698945044746155614132301 :=
  GapBounds.node lb full 0x698945044746155614132301 2 [(0x24,0,0x69892445044746155614132301),(0x46,0x896746362512,0x34470779482778265624341201),(0x48,0x8956362513,0x47347978284804474656341201),(0x56,0,0x56698945044746155614132301),(0x57,0x8979675746,0x79587869066816674514132301),(0x67,0x89796959,0x68495878044546155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,18,true,[5]),(0x36,4,4,true,[6]),(0x37,5,5,true,[7]),(0x47,0,0,false,[])]
    (by decide +kernel) ⟨d1554 lb,d1435 lb,d1470 lb,d1562 lb,d1490 lb,d1531 lb,trivial⟩

private theorem d1259 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x598945044746155614132301 :=
  GapBounds.node lb full 0x598945044746155614132301 2 [(0x36,0,0x59894504473646155614132301),(0x57,0,0x57598945044746155614132301)] [] [(0x24,2,2,true,[9]),(0x25,2,2,true,[9]),(0x34,0,0,false,[3]),(0x35,16,17,true,[5,9]),(0x37,5,5,true,[7]),(0x39,2,2,false,[2]),(0x45,16,24,true,[3,9]),(0x47,0,0,false,[]),(0x48,16,24,true,[3,9]),(0x56,0,0,false,[]),(0x67,7,7,false,[]),(0x69,2,2,false,[2]),(0x79,2,2,false,[2])]
    (by decide +kernel) ⟨d1513 lb,d1561 lb,trivial⟩

private theorem d1258 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x488945044746155614132301 :=
  GapBounds.node lb full 0x488945044746155614132301 2 [(0x36,0,0x48894504473646155614132301),(0x57,0,0x48895745044746155614132301),(0x69,0x8956362513,0x47347978284804474656341201),(0x78,0x89,0x5597947784546155614132301)] [] [(0x35,8,8,true,[5]),(0x37,5,5,true,[7]),(0x38,16,18,true,[6,8]),(0x39,4,4,true,[9]),(0x56,0,0,false,[]),(0x58,8,8,false,[]),(0x59,16,24,true,[3,9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x79,16,24,true,[3,9]),(0x89,8,8,false,[8])]
    (by decide +kernel) ⟨d1512 lb,d1558 lb,d1470 lb,d1539 lb,trivial⟩

private theorem d1257 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x385845044746155614132301 :=
  GapBounds.node lb full 0x385845044746155614132301 2 [(0x24,0x897969563524,0x37674669066816674514132301),(0x25,0x786758,0x25574504473646155614132301),(0x45,0x8979695635,0x37674669066816674514132301),(0x49,0x8979695635,0x37674669066816674514132301),(0x79,0x896857472313,0x29797849344804474656341201)] [] [(0x34,0,0,false,[3]),(0x36,7,7,true,[6]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x47,0,0,false,[]),(0x67,7,7,false,[]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1487 lb,d1510 lb,d1487 lb,d1487 lb,d1480 lb,trivial⟩

private theorem d1256 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x895745044746155614132301 :=
  GapBounds.node lb full 0x895745044746155614132301 2 [(0x24,0,0x89572445044746155614132301),(0x25,0,0x89255745044746155614132301),(0x36,0,0x89574504473646155614132301),(0x37,0,0x89375745044746155614132301),(0x48,0,0x48895745044746155614132301),(0x49,0x7856463625,0x48791449344804474656341201),(0x58,0,0x58895745044746155614132301),(0x69,0x8979675746,0x79587869066816674514132301),(0x79,0,0x79895745044746155614132301)] [(0x59,0x786957382712,0x784924480447465614132301)] [(0x34,0,0,false,[3]),(0x35,16,17,true,[5,7]),(0x39,4,4,true,[9]),(0x45,0,0,false,[]),(0x56,0,0,false,[]),(0x67,16,17,true,[3,7])]
    (by decide +kernel) ⟨d1553 lb,d1555 lb,d1511 lb,d1556 lb,d1558 lb,d1475 lb,d1559 lb,d1490 lb,d1560 lb,trivial⟩

private theorem d1255 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x585745044746155614132301 :=
  GapBounds.node lb full 0x585745044746155614132301 2 [(0x24,0,0x58572445044746155614132301),(0x49,0,0x49585745044746155614132301)] [(0x89,0x786957382712,0x784924480447465614132301)] [(0x25,16,18,true,[3,6]),(0x34,0,0,false,[3]),(0x36,0,18,false,[4,5]),(0x37,0,18,false,[4,5]),(0x38,0,18,false,[4,5]),(0x39,16,17,true,[7,9]),(0x45,16,18,true,[3,6]),(0x48,0,0,false,[]),(0x59,16,18,true,[3,6]),(0x67,16,17,true,[3,7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,8,8,false,[5]),(0x79,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1552 lb,d1557 lb,trivial⟩

private theorem d1254 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x375745044746155614132301 :=
  GapBounds.node lb full 0x375745044746155614132301 2 [(0x24,0,0x37572445044746155614132301),(0x25,0x67,0x25574504473646155614132301),(0x48,0x89695635,0x37674669066816674514132301),(0x49,0x89695635,0x37674669066816674514132301),(0x89,0,0x89375745044746155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,17,true,[5]),(0x36,16,17,true,[6]),(0x38,16,17,true,[8]),(0x39,16,17,true,[9]),(0x45,0,0,false,[]),(0x56,0,0,false,[]),(0x58,0,18,false,[4,5]),(0x59,0,18,false,[4,5]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1551 lb,d1510 lb,d1487 lb,d1487 lb,d1556 lb,trivial⟩

private theorem d1253 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x255745044746155614132301 :=
  GapBounds.node lb full 0x255745044746155614132301 3 [(0x36,0,0x25574504473646155614132301),(0x37,0x67,0x25574504473646155614132301),(0x48,0x783623,0x45481447344804474656341201),(0x49,0x783623,0x45481447344804474656341201),(0x58,0x79684723,0x79781449344804474656341201),(0x59,0x8979684723,0x79781449344804474656341201),(0x89,0,0x89255745044746155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,17,true,[5,7]),(0x38,16,17,true,[7,8]),(0x39,16,17,true,[7,9]),(0x45,0,0,false,[]),(0x56,16,18,true,[3,6]),(0x57,2,2,false,[]),(0x67,2,2,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,2,2,true,[8]),(0x79,2,2,true,[9])]
    (by decide +kernel) ⟨d1510 lb,d1510 lb,d1472 lb,d1472 lb,d1474 lb,d1474 lb,d1555 lb,trivial⟩

private theorem d1252 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x892445044746155614132301 :=
  GapBounds.node lb full 0x892445044746155614132301 3 [(0x36,0x23,0x89144734480447264656341201),(0x47,0,0x89472445044746155614132301),(0x57,0,0x89572445044746155614132301),(0x69,0,0x69892445044746155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5,6]),(0x37,5,5,true,[7]),(0x39,4,4,true,[9]),(0x45,2,2,false,[]),(0x46,2,2,false,[]),(0x49,2,2,false,[4]),(0x56,0,0,false,[]),(0x59,2,2,true,[9]),(0x67,7,7,false,[]),(0x79,16,24,true,[3,9])]
    (by decide +kernel) ⟨d1461 lb,d1550 lb,d1553 lb,d1554 lb,trivial⟩

private theorem d1251 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x582445044746155614132301 :=
  GapBounds.node lb full 0x582445044746155614132301 3 [(0x36,0x78342312,0x57252434480447264656341201),(0x38,0x897969563524,0x37674669066816674514132301),(0x45,0x3623,0x45481447344804474656341201),(0x47,0,0x58472445044746155614132301),(0x79,0x8968574723,0x17797849344804474656341201)] [] [(0x34,4,4,false,[]),(0x37,5,5,true,[7]),(0x39,16,17,true,[8,9]),(0x46,2,2,false,[]),(0x48,2,2,false,[]),(0x49,2,2,false,[4]),(0x67,7,7,false,[]),(0x68,2,2,true,[8]),(0x69,7,7,true,[9]),(0x78,2,2,true,[8]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1487 lb,d1472 lb,d1549 lb,d1478 lb,trivial⟩

private theorem d1250 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x572445044746155614132301 :=
  GapBounds.node lb full 0x572445044746155614132301 3 [(0x36,0x78682413,0x47347978284804474656341201),(0x37,0,0x37572445044746155614132301),(0x58,0,0x58572445044746155614132301),(0x59,0x89,0x58572445044746155614132301),(0x89,0,0x89572445044746155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,17,true,[5,7]),(0x38,16,17,true,[7,8]),(0x39,16,17,true,[7,9]),(0x45,4,4,false,[4]),(0x46,2,2,false,[]),(0x47,2,2,false,[]),(0x48,2,2,false,[4]),(0x49,2,2,false,[4]),(0x56,0,0,false,[]),(0x67,2,2,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,2,2,true,[8]),(0x79,2,2,true,[9])]
    (by decide +kernel) ⟨d1470 lb,d1551 lb,d1552 lb,d1552 lb,d1553 lb,trivial⟩

private theorem d1249 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x472445044746155614132301 :=
  GapBounds.node lb full 0x472445044746155614132301 3 [(0x36,0x7868452413,0x47347978284804474656341201),(0x58,0,0x58472445044746155614132301),(0x59,0x89,0x58472445044746155614132301),(0x89,0,0x89472445044746155614132301)] [] [(0x34,2,2,false,[3]),(0x35,16,18,true,[5,6]),(0x37,5,5,true,[7]),(0x38,16,18,true,[6,8]),(0x39,16,18,true,[6,9]),(0x45,2,2,false,[]),(0x46,2,2,false,[]),(0x48,2,2,false,[4]),(0x49,2,2,false,[4]),(0x56,0,0,false,[]),(0x57,18,19,true,[3,7]),(0x67,0,0,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,18,19,true,[3,8]),(0x79,18,19,true,[3,9])]
    (by decide +kernel) ⟨d1470 lb,d1549 lb,d1549 lb,d1550 lb,trivial⟩

private theorem d1248 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x393858784546155614132301 :=
  GapBounds.node lb full 0x393858784546155614132301 0 [(5,0,0x39380558784546155614132301),(0x25,0x1202,0x39380558784546155614132301),(0x35,0,0x35393858784546155614132301)] [] [(4,16,23,true,[9]),(0x24,16,23,true,[9]),(0x34,16,23,true,[9]),(0x45,4,4,false,[4]),(0x47,16,23,true,[9]),(0x49,4,4,false,[]),(0x59,16,18,true,[6]),(0x69,16,23,false,[4])]
    (by decide +kernel) ⟨d1543 lb,d1543 lb,d1548 lb,trivial⟩

private theorem d1247 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x680558784546155614132301 :=
  GapBounds.node lb full 0x680558784546155614132301 2 [(0x24,0,0x68255878044546155614132301),(0x36,0x57472312,0x48780779277846265624341201),(0x47,0x6746362512,0x34470779482778265624341201),(0x59,0x5745,0x79565878066816674514132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x39,16,18,true,[9]),(0x45,4,4,false,[4]),(0x49,4,4,false,[4]),(0x56,0,0,false,[]),(0x69,20,21,true,[9])]
    (by decide +kernel) ⟨d1529 lb,d1432 lb,d1435 lb,d1496 lb,trivial⟩

private theorem d1246 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x590558784546155614132301 :=
  GapBounds.node lb full 0x590558784546155614132301 2 [(0x24,0x68574723,0x17797849344804474656341201),(0x25,0,0x25590558784546155614132301),(0x36,0,0x59055878453646155614132301),(0x38,0x574535241401,0x79363878466816674514132301),(0x39,0,0x39590558784546155614132301),(0x45,0,0x45590558784546155614132301),(0x47,0x8956463625,0x48791449344804474656341201),(0x57,0,0x57590558784546155614132301),(0x68,0x5745,0x79565878066816674514132301),(0x89,0x78685747362513,0x29797849344804474656341201)] [] [(0x34,4,4,false,[]),(0x49,4,4,false,[4]),(0x69,16,18,true,[3,9])]
    (by decide +kernel) ⟨d1478 lb,d1544 lb,d1509 lb,d1503 lb,d1545 lb,d1546 lb,d1475 lb,d1547 lb,d1496 lb,d1480 lb,trivial⟩

private theorem d1245 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x380558784546155614132301 :=
  GapBounds.node lb full 0x380558784546155614132301 2 [(0x24,0x8978695845382312,0x27297834480447264656341201),(0x35,0x8968453424,0x69795847044546155614132301),(0x36,0x57472312,0x48780779277846265624341201),(0x39,0,0x39380558784546155614132301),(0x47,0x89786948382512,0x27297834480447264656341201),(0x59,0x574535241401,0x79363878466816674514132301)] [] [(0x34,4,4,false,[]),(0x45,4,4,false,[4]),(0x49,4,4,false,[4]),(0x56,0,0,false,[]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1466 lb,d1524 lb,d1432 lb,d1543 lb,d1466 lb,d1503 lb,trivial⟩

private theorem d1244 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x897947784546155614132301 :=
  GapBounds.node lb full 0x897947784546155614132301 0 [(0x36,0,0x89794778453646155614132301),(0x39,0,0x39897947784546155614132301),(0x68,0,0x58797869466816674514132301),(0x69,0,0x69897947784546155614132301)] [] [(7,16,18,true,[3,6]),(0x27,16,18,true,[3,6]),(0x35,7,7,true,[5]),(0x38,4,4,true,[8]),(0x58,4,5,false,[5]),(0x59,16,23,true,[3,9])]
    (by decide +kernel) ⟨d1508 lb,d1541 lb,d1501 lb,d1542 lb,trivial⟩

private theorem d1243 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x697947784546155614132301 :=
  GapBounds.node lb full 0x697947784546155614132301 0 [(0x58,0,0x69795847784546155614132301),(0x68,0x89,0x58797869466816674514132301)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x35,7,7,true,[5]),(0x36,16,18,false,[7]),(0x38,4,4,true,[8]),(0x56,7,9,false,[7])]
    (by decide +kernel) ⟨d1537 lb,d1501 lb,trivial⟩

private theorem d1242 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x597947784546155614132301 :=
  GapBounds.node lb full 0x597947784546155614132301 0 [(5,0,0x5597947784546155614132301),(0x25,0x1202,0x5597947784546155614132301),(0x39,0,0x39597947784546155614132301)] [] [(7,16,18,true,[3,6]),(0x27,16,18,true,[3,6]),(0x35,7,7,true,[5]),(0x36,7,9,false,[7]),(0x38,4,4,true,[8]),(0x58,4,5,false,[5]),(0x68,7,9,false,[7]),(0x69,7,9,false,[7]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1539 lb,d1539 lb,d1540 lb,trivial⟩

private theorem d1241 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x397947784546155614132301 :=
  GapBounds.node lb full 0x397947784546155614132301 0 [(0x35,0,0x35397947784546155614132301),(0x38,0x89564536251303,0x69687807792778244656341201),(0x58,0x89786748382501,0x29493448270447264656341201)] [] [(7,16,18,true,[6]),(0x27,16,18,true,[6]),(0x36,16,18,false,[7]),(0x68,16,18,false,[7])]
    (by decide +kernel) ⟨d1538 lb,d1441 lb,d1451 lb,trivial⟩

private theorem d1240 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x795847784546155614132301 :=
  GapBounds.node lb full 0x795847784546155614132301 0 [(5,0x56463625,0x79781449344804474656341201),(0x25,0x564636251505,0x79781449344804474656341201),(0x36,0x8945352501,0x79784934480447264656341201),(0x38,0,0x38795847784546155614132301),(0x39,0x89786748382501,0x29493448270447264656341201),(0x68,0,0x68795847784546155614132301),(0x69,0,0x69795847784546155614132301)] [] [(7,16,18,true,[3,6]),(0x27,16,18,true,[3,6]),(0x35,16,18,true,[5,6]),(0x57,16,18,true,[3,6]),(0x59,4,5,false,[5]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1474 lb,d1474 lb,d1465 lb,d1535 lb,d1451 lb,d1536 lb,d1537 lb,trivial⟩

private theorem d1239 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x893837574546155614132301 :=
  GapBounds.node lb full 0x893837574546155614132301 0 [(5,0x79675846352512,0x67698907792778265624341201),(0x25,0x79675846351505,0x67698907792778265624341201),(0x35,0,0x35893837574546155614132301),(0x58,0x5838,0x35893837574546155614132301)] [] [(4,16,23,true,[9]),(0x24,16,23,true,[9]),(0x34,16,23,true,[9]),(0x48,16,23,true,[9]),(0x49,4,4,false,[]),(0x69,16,23,false,[4])]
    (by decide +kernel) ⟨d1440 lb,d1440 lb,d1534 lb,d1534 lb,trivial⟩

private theorem d1238 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x683837574546155614132301 :=
  GapBounds.node lb full 0x683837574546155614132301 0 [(4,0x675745352312,0x48780779277846265624341201),(5,0x6747352312,0x48780779277846265624341201),(0x24,0x675745351303,0x48780779277846265624341201),(0x25,0x6747351303,0x48780779277846265624341201),(0x34,0x67574535251303,0x48780779277846265624341201),(0x35,0x674735251303,0x48780779277846265624341201),(0x69,0,0x69683837574546155614132301)] [] [(0x46,4,4,false,[]),(0x49,4,4,false,[4])]
    (by decide +kernel) ⟨d1432 lb,d1432 lb,d1432 lb,d1432 lb,d1432 lb,d1432 lb,d1533 lb,trivial⟩

private theorem d1237 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x685878044546155614132301 :=
  GapBounds.node lb full 0x685878044546155614132301 2 [(0x25,0,0x68255878044546155614132301),(0x36,0x897868342412,0x6676949482778265624341201),(0x49,0,0x68495878044546155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x39,16,18,true,[9]),(0x45,4,4,false,[4]),(0x46,0,0,false,[]),(0x59,4,5,false,[5]),(0x69,20,21,true,[9])]
    (by decide +kernel) ⟨d1529 lb,d1434 lb,d1531 lb,trivial⟩

private theorem d1236 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x495878044546155614132301 :=
  GapBounds.node lb full 0x495878044546155614132301 2 [(0x25,0,0x49255878044546155614132301),(0x36,0x45,0x59487804453646155614132301),(0x38,0,0x49385878044546155614132301),(0x68,0,0x68495878044546155614132301),(0x89,0,0x89495878044546155614132301)] [] [(0x24,18,23,true,[3,8]),(0x35,16,18,true,[5,6]),(0x39,16,18,true,[6,9]),(0x45,18,23,true,[3,8]),(0x47,18,23,true,[3,8]),(0x59,4,5,false,[5]),(0x69,16,18,true,[3,9])]
    (by decide +kernel) ⟨d1528 lb,d1507 lb,d1530 lb,d1531 lb,d1532 lb,trivial⟩

private theorem d1235 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x385878044546155614132301 :=
  GapBounds.node lb full 0x385878044546155614132301 2 [(0x25,0x8978695845382312,0x27297834480447264656341201),(0x36,0x897868342412,0x6676949482778265624341201),(0x49,0,0x49385878044546155614132301)] [] [(0x34,16,23,true,[4]),(0x35,16,18,true,[6]),(0x39,16,23,true,[9]),(0x45,4,4,false,[4]),(0x46,0,0,false,[]),(0x59,4,5,false,[5]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1466 lb,d1434 lb,d1530 lb,trivial⟩

private theorem d1234 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x255878044546155614132301 :=
  GapBounds.node lb full 0x255878044546155614132301 3 [(0x36,0x685747372312,0x34470779482778265624341201),(0x38,0x8978695845382312,0x27297834480447264656341201),(0x45,0,0x78452447044546155614132301),(0x49,0,0x49255878044546155614132301),(0x59,0x68574723,0x17797849344804474656341201),(0x68,0,0x68255878044546155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5,6]),(0x39,16,18,true,[6,9]),(0x46,0,0,false,[]),(0x48,0,0,false,[]),(0x56,2,2,false,[]),(0x58,0,0,true,[8]),(0x69,16,18,true,[3,9]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1435 lb,d1466 lb,d1515 lb,d1528 lb,d1478 lb,d1529 lb,trivial⟩

private theorem d1233 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x588957044546155614132301 :=
  GapBounds.node lb full 0x588957044546155614132301 2 [(0x36,0x452313,0x48894734480447264656341201),(0x37,0x675845382512,0x28893449044827264656341201),(0x48,0,0x48588957044546155614132301),(0x69,0x895645362512,0x34470779482778265624341201)] [] [(0x34,4,4,false,[]),(0x38,4,4,true,[8]),(0x39,4,4,true,[9]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,16,24,true,[3,9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x78,8,8,false,[]),(0x79,0,0,true,[9]),(0x89,7,7,false,[])]
    (by decide +kernel) ⟨d1462 lb,d1444 lb,d1527 lb,d1435 lb,trivial⟩

private theorem d1232 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x892557044546155614132301 :=
  GapBounds.node lb full 0x892557044546155614132301 3 [(0x36,0x23,0x89144734480447264656341201),(0x37,0x89796949392312,0x78252434480447264656341201),(0x45,0,0x89452557044546155614132301),(0x69,0x786957342312,0x37780779277846265624341201)] [] [(0x34,4,4,false,[]),(0x35,7,7,false,[]),(0x39,4,4,true,[9]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,16,24,true,[3,9]),(0x56,2,2,false,[]),(0x57,2,2,false,[]),(0x59,16,24,true,[3,9]),(0x67,7,7,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1461 lb,d1459 lb,d1526 lb,d1431 lb,trivial⟩

private theorem d1231 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x452557044546155614132301 :=
  GapBounds.node lb full 0x452557044546155614132301 3 [(0x36,0x57,0x25574504473646155614132301),(0x37,0,0x37452557044546155614132301),(0x48,0x783623,0x45481447344804474656341201),(0x49,0x783623,0x45481447344804474656341201),(0x89,0,0x89452557044546155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,17,true,[3,5]),(0x38,16,17,true,[5,8]),(0x39,16,17,true,[5,9]),(0x47,0,0,false,[]),(0x56,7,7,true,[6]),(0x57,16,17,true,[3,7]),(0x58,16,17,true,[3,8]),(0x59,16,17,true,[3,9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,20,21,true,[6,8]),(0x79,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1510 lb,d1525 lb,d1472 lb,d1472 lb,d1526 lb,trivial⟩

private theorem d1230 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x687847044546155614132301 :=
  GapBounds.node lb full 0x687847044546155614132301 2 [(0x24,0x8978685845362413,0x29894549344804474656341201),(0x36,0x89786845342412,0x6676949482778265624341201),(0x59,0x89,0x69795847044546155614132301)] [] [(0x35,16,17,true,[5]),(0x39,16,17,true,[9]),(0x56,16,17,true,[3]),(0x69,21,23,true,[9])]
    (by decide +kernel) ⟨d1477 lb,d1434 lb,d1524 lb,trivial⟩

private theorem d1229 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387847044546155614132301 :=
  GapBounds.node lb full 0x387847044546155614132301 2 [(0x24,0x6857342312,0x78252434480447264656341201),(0x36,0x89786845342412,0x6676949482778265624341201),(0x59,0x89,0x39795847044546155614132301)] [] [(0x35,16,17,true,[5]),(0x39,16,17,true,[9]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1434 lb,d1523 lb,trivial⟩

private theorem d1228 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x795847044546155614132301 :=
  GapBounds.node lb full 0x795847044546155614132301 2 [(0x24,0x89685723,0x79781449344804474656341201),(0x36,0x89,0x59487804453646155614132301),(0x38,0x8969,0x59487804453646155614132301),(0x39,0,0x39795847044546155614132301),(0x69,0,0x69795847044546155614132301),(0x89,0x68,0x69795847044546155614132301)] [] [(0x25,16,17,true,[3,9]),(0x45,16,17,true,[3,9]),(0x57,16,17,true,[3,9]),(0x68,8,8,false,[5])]
    (by decide +kernel) ⟨d1474 lb,d1507 lb,d1507 lb,d1523 lb,d1524 lb,d1524 lb,trivial⟩

private theorem d1227 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x455847044546155614132301 :=
  GapBounds.node lb full 0x455847044546155614132301 2 [(0x25,0x3623,0x45481447344804474656341201),(0x36,0x896756,0x37674669066816674514132301),(0x38,0x897956,0x37674669066816674514132301),(0x59,0,0x59455847044546155614132301)] [] [(0x35,16,17,true,[5,7]),(0x37,8,8,true,[7]),(0x39,16,17,true,[7,9]),(0x56,0,0,false,[]),(0x57,8,8,false,[]),(0x58,0,0,false,[]),(0x67,8,8,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,16,17,true,[3,8]),(0x79,16,17,true,[3,9]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1472 lb,d1487 lb,d1487 lb,d1522 lb,trivial⟩

private theorem d1226 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x385847044546155614132301 :=
  GapBounds.node lb full 0x385847044546155614132301 2 [(0x24,0x7867342312,0x57252434480447264656341201),(0x25,0x6845342312,0x57252434480447264656341201),(0x37,0x89786937,0x59487804453646155614132301),(0x39,0,0x39385847044546155614132301),(0x45,0x897956,0x37674669066816674514132301),(0x79,0x8969,0x59487804453646155614132301)] [] [(0x36,8,8,false,[5]),(0x67,16,18,true,[7]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1458 lb,d1507 lb,d1521 lb,d1487 lb,d1507 lb,trivial⟩

private theorem d1225 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x365847044546155614132301 :=
  GapBounds.node lb full 0x365847044546155614132301 2 [(0x24,0x78342312,0x57252434480447264656341201),(0x25,0x45342312,0x57252434480447264656341201),(0x45,0x896756,0x37674669066816674514132301),(0x79,0x89,0x59487804453646155614132301)] [] [(0x37,16,18,true,[7]),(0x38,16,18,true,[8]),(0x39,16,18,true,[9]),(0x78,20,21,true,[8]),(0x89,20,21,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1458 lb,d1487 lb,d1507 lb,trivial⟩

private theorem d1224 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x255847044546155614132301 :=
  GapBounds.node lb full 0x255847044546155614132301 3 [(0x36,0x45342312,0x57252434480447264656341201),(0x38,0x6845342312,0x57252434480447264656341201),(0x45,0x3623,0x45481447344804474656341201),(0x59,0,0x59255847044546155614132301)] [] [(0x35,8,8,false,[]),(0x37,8,8,true,[7]),(0x39,16,17,true,[7,9]),(0x56,2,2,false,[]),(0x57,16,17,true,[3,7]),(0x58,2,2,false,[]),(0x67,2,2,true,[7]),(0x68,8,8,false,[]),(0x69,8,8,true,[9]),(0x78,2,2,true,[8]),(0x79,16,17,true,[3,9]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1458 lb,d1458 lb,d1472 lb,d1520 lb,trivial⟩

private theorem d1223 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x375747044546155614132301 :=
  GapBounds.node lb full 0x375747044546155614132301 2 [(0x24,0x782413,0x47347978284804474656341201),(0x25,0,0x37255747044546155614132301),(0x89,0x79685746,0x39797869066816674514132301)] [] [(0x35,16,17,true,[5]),(0x36,16,17,true,[6]),(0x38,16,17,true,[8]),(0x39,16,17,true,[9]),(0x58,0,18,false,[4,5]),(0x59,0,18,false,[4,5]),(0x68,16,18,true,[8]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1470 lb,d1517 lb,d1492 lb,trivial⟩

private theorem d1222 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x365747044546155614132301 :=
  GapBounds.node lb full 0x365747044546155614132301 2 [(0x24,0x78682413,0x47347978284804474656341201),(0x25,0x7868452413,0x47347978284804474656341201),(0x89,0x79685746,0x38797869066816674514132301)] [] [(0x35,16,17,true,[7]),(0x37,16,17,true,[7]),(0x38,16,18,true,[8]),(0x39,16,18,true,[9]),(0x58,0,18,false,[4,5]),(0x59,0,18,false,[4,5]),(0x78,16,17,true,[8]),(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1470 lb,d1470 lb,d1491 lb,trivial⟩

private theorem d1221 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x255747044546155614132301 :=
  GapBounds.node lb full 0x255747044546155614132301 3 [(0x36,0x7868452413,0x47347978284804474656341201),(0x37,0,0x37255747044546155614132301),(0x58,0,0x58255747044546155614132301),(0x59,0x89,0x58255747044546155614132301),(0x89,0,0x89255747044546155614132301)] [] [(0x35,16,17,true,[5,7]),(0x38,16,17,true,[7,8]),(0x39,16,17,true,[7,9]),(0x56,2,2,false,[]),(0x57,2,2,false,[]),(0x67,2,2,true,[7]),(0x68,16,18,true,[3,8]),(0x69,16,18,true,[3,9]),(0x78,2,2,true,[8]),(0x79,2,2,true,[9])]
    (by decide +kernel) ⟨d1470 lb,d1517 lb,d1518 lb,d1518 lb,d1519 lb,trivial⟩

private theorem d1220 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x582447044546155614132301 :=
  GapBounds.node lb full 0x582447044546155614132301 3 [(0x36,0x78342312,0x57252434480447264656341201),(0x38,0x7867342312,0x57252434480447264656341201),(0x45,0x3623,0x45481447344804474656341201),(0x49,0x8979,0x48572447044546155614132301),(0x79,0x89685723,0x79781449344804474656341201)] [] [(0x34,4,4,false,[]),(0x37,16,18,true,[6,7]),(0x39,16,18,true,[6,9]),(0x46,16,18,true,[3,6]),(0x47,2,2,false,[]),(0x48,20,21,true,[6,8]),(0x67,2,2,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,2,2,true,[8]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1458 lb,d1458 lb,d1472 lb,d1516 lb,d1474 lb,trivial⟩

private theorem d1219 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x572447044546155614132301 :=
  GapBounds.node lb full 0x572447044546155614132301 3 [(0x36,0x78682413,0x47347978284804474656341201),(0x37,0x782413,0x47347978284804474656341201),(0x48,0,0x48572447044546155614132301),(0x49,0x89,0x48572447044546155614132301),(0x89,0x79685746,0x79782669066816674514132301)] [] [(0x34,4,4,false,[]),(0x35,16,17,true,[5,7]),(0x38,16,17,true,[7,8]),(0x39,16,17,true,[7,9]),(0x45,4,4,false,[4]),(0x46,16,18,true,[3,6]),(0x47,2,2,false,[]),(0x58,4,5,false,[5]),(0x59,4,5,false,[5]),(0x67,2,2,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,2,2,true,[8]),(0x79,2,2,true,[9])]
    (by decide +kernel) ⟨d1470 lb,d1470 lb,d1516 lb,d1516 lb,d1486 lb,trivial⟩

private theorem d1218 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x452447044546155614132301 :=
  GapBounds.node lb full 0x452447044546155614132301 3 [(0x36,0x57,0x25574504473646155614132301),(0x48,0x6735,0x46672669066816674514132301),(0x49,0x6735,0x46672669066816674514132301),(0x78,0,0x78452447044546155614132301),(0x79,0x89,0x78452447044546155614132301),(0x89,0x79685746,0x67782669066816674514132301)] [] [(0x34,2,2,false,[3]),(0x35,7,7,true,[5]),(0x37,16,18,true,[6,7]),(0x38,16,18,true,[6,8]),(0x39,16,18,true,[6,9]),(0x47,2,2,false,[]),(0x56,16,18,true,[3,6]),(0x57,18,19,true,[3,7]),(0x58,18,19,true,[3,8]),(0x59,18,19,true,[3,9]),(0x67,2,2,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1510 lb,d1482 lb,d1482 lb,d1515 lb,d1515 lb,d1485 lb,trivial⟩

private theorem d1217 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x794889473646155614132301 :=
  GapBounds.node lb full 0x794889473646155614132301 0 [] [(0x39,0x786812,0x694549482778265624341201)] [(0x35,5,5,false,[]),(0x37,16,18,true,[7]),(0x38,16,18,true,[8]),(0x57,5,5,false,[5]),(0x58,5,5,false,[5]),(0x59,20,21,true,[9]),(0x78,7,8,false,[7])]
    (by decide +kernel) trivial

private theorem d1216 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797858473646155614132301 :=
  GapBounds.node lb full 0x797858473646155614132301 0 [(4,0x89452313,0x79784934480447264656341201),(5,0x892313,0x79784934480447264656341201),(0x24,0x89452301,0x79784934480447264656341201),(0x25,0x892301,0x79784934480447264656341201),(0x45,0x8945352501,0x79784934480447264656341201)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x37,16,18,true,[7]),(0x38,16,18,false,[7]),(0x39,16,18,false,[7]),(0x47,16,18,true,[3]),(0x57,16,18,true,[3]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1465 lb,d1465 lb,d1465 lb,d1465 lb,d1465 lb,trivial⟩

private theorem d1215 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387858473646155614132301 :=
  GapBounds.node lb full 0x387858473646155614132301 0 [(4,0x57452312,0x48780779277846265624341201),(5,0x472312,0x48780779277846265624341201),(0x24,0x57451303,0x48780779277846265624341201),(0x25,0x471303,0x48780779277846265624341201),(0x39,0,0x39387858473646155614132301),(0x45,0x5745251303,0x48780779277846265624341201)] [] [(0x37,16,18,false,[]),(0x79,16,18,false,[7])]
    (by decide +kernel) ⟨d1432 lb,d1432 lb,d1432 lb,d1432 lb,d1514 lb,d1432 lb,trivial⟩

private theorem d1214 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x894504473646155614132301 :=
  GapBounds.node lb full 0x894504473646155614132301 2 [(0x24,0x23,0x89144734480447264656341201),(0x48,0,0x48894504473646155614132301),(0x49,0x89793412,0x78252434480447264656341201),(0x57,0,0x89574504473646155614132301),(0x59,0,0x59894504473646155614132301),(0x79,0x68574639241501,0x67565958786816674514132301)] [] [(0x34,0,0,false,[3]),(0x35,16,18,true,[5]),(0x37,16,18,true,[7]),(0x39,4,4,true,[9]),(0x47,0,0,false,[])]
    (by decide +kernel) ⟨d1461 lb,d1512 lb,d1459 lb,d1511 lb,d1513 lb,d1506 lb,trivial⟩

private theorem d1213 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x584504473646155614132301 :=
  GapBounds.node lb full 0x584504473646155614132301 2 [(0x24,0x78342312,0x57252434480447264656341201),(0x25,0x7858,0x25574504473646155614132301),(0x45,0x783412,0x57252434480447264656341201),(0x49,0x783412,0x57252434480447264656341201),(0x79,0x8968572313,0x28797849344804474656341201)] [] [(0x34,0,0,false,[3]),(0x37,16,18,true,[7]),(0x38,7,7,true,[8]),(0x39,16,18,true,[9]),(0x47,0,0,false,[]),(0x78,16,17,true,[8]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1510 lb,d1458 lb,d1458 lb,d1479 lb,trivial⟩

private theorem d1212 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x574504473646155614132301 :=
  GapBounds.node lb full 0x574504473646155614132301 2 [(0x24,0x78682413,0x47347978284804474656341201),(0x25,0,0x25574504473646155614132301),(0x48,0x3412,0x57252434480447264656341201),(0x49,0x3412,0x57252434480447264656341201),(0x89,0,0x89574504473646155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,18,true,[5]),(0x37,16,17,true,[7]),(0x38,16,18,true,[8]),(0x39,16,18,true,[9]),(0x45,0,0,false,[]),(0x58,0,18,false,[4,5]),(0x59,0,18,false,[4,5]),(0x78,16,17,true,[8]),(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1470 lb,d1510 lb,d1458 lb,d1458 lb,d1511 lb,trivial⟩

private theorem d1211 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x55878453646155614132301 :=
  GapBounds.node lb full 0x55878453646155614132301 2 [(0x24,0x685747372312,0x34470779482778265624341201),(0x38,0x57472312,0x48780779277846265624341201),(0x47,0x3412,0x78252434480447264656341201),(0x59,0,0x59055878453646155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x39,16,18,true,[9]),(0x45,4,4,false,[4]),(0x49,4,4,false,[4]),(0x58,0,0,false,[]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1435 lb,d1432 lb,d1459 lb,d1509 lb,trivial⟩

private theorem d1210 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x794778453646155614132301 :=
  GapBounds.node lb full 0x794778453646155614132301 0 [(0x58,0x8945352501,0x79784934480447264656341201),(0x89,0,0x89794778453646155614132301)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x35,16,18,false,[7]),(0x37,16,18,true,[7]),(0x38,4,4,true,[8]),(0x39,16,18,false,[7]),(0x59,7,9,false,[7])]
    (by decide +kernel) ⟨d1465 lb,d1508 lb,trivial⟩

private theorem d1209 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x487804453646155614132301 :=
  GapBounds.node lb full 0x487804453646155614132301 2 [(0x24,0x685747372312,0x34470779482778265624341201),(0x38,0x89786845342412,0x6676949482778265624341201),(0x59,0,0x59487804453646155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,18,true,[5]),(0x39,16,18,true,[9]),(0x45,0,0,false,[]),(0x49,0,0,false,[4]),(0x58,16,23,true,[8]),(0x89,16,23,true,[9])]
    (by decide +kernel) ⟨d1435 lb,d1434 lb,d1507 lb,trivial⟩

private theorem d1208 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x55759177989674514132301 :=
  GapBounds.node lb full 0x55759177989674514132301 2 [] [(0x37,0x78341402,0x694549482778265624341201)] [(0x35,16,18,true,[5]),(0x57,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1207 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x343739177989674514132301 :=
  GapBounds.node lb full 0x343739177989674514132301 0 [] [(0x57,0x783412,0x694549482778265624341201)] [(0x45,16,18,true,[5]),(0x47,5,5,false,[])]
    (by decide +kernel) trivial

private theorem d1206 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x343639798916674514132301 :=
  GapBounds.node lb full 0x343639798916674514132301 0 [] [(0x56,0x78683412,0x694549482778265624341201)] [(0x45,6,6,false,[]),(0x46,5,5,false,[]),(0x47,4,6,false,[4]),(0x57,16,18,true,[7]),(0x67,16,18,true,[5])]
    (by decide +kernel) trivial

private theorem d1205 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x565958786816674514132301 :=
  GapBounds.node lb full 0x565958786816674514132301 0 [(6,0x8978695847382712,0x78252434480447264656341201),(0x26,0x8978695847381707,0x78252434480447264656341201),(0x39,0x897967251303,0x48780779277846265624341201),(0x67,0,0x67565958786816674514132301)] [] [(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x69,6,6,false,[]),(0x79,16,18,true,[3])]
    (by decide +kernel) ⟨d1459 lb,d1459 lb,d1432 lb,d1506 lb,trivial⟩

private theorem d1204 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x395958786816674514132301 :=
  GapBounds.node lb full 0x395958786816674514132301 0 [(5,0x67351402,0x69454979482778265624341201),(6,0x897967572312,0x48780779277846265624341201),(0x25,0x67352412,0x69454979482778265624341201),(0x26,0x897967571303,0x48780779277846265624341201),(0x46,0x8979675745251303,0x48780779277846265624341201),(0x56,0x897967251303,0x48780779277846265624341201)] [] [(0x37,16,18,false,[])]
    (by decide +kernel) ⟨d1436 lb,d1432 lb,d1436 lb,d1432 lb,d1432 lb,d1432 lb,trivial⟩

private theorem d1203 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x55958786816674514132301 :=
  GapBounds.node lb full 0x55958786816674514132301 2 [(0x26,0x8978675746362413,0x29894549344804474656341201),(0x39,0x67351402,0x69454979482778265624341201),(0x46,0x7946362512,0x34470779482778265624341201),(0x56,0x8978695847382712,0x78252434480447264656341201),(0x57,0x89785746362513,0x29797849344804474656341201)] [] [(0x35,9,9,false,[]),(0x37,4,4,true,[7]),(0x59,0,0,false,[]),(0x79,16,18,true,[3])]
    (by decide +kernel) ⟨d1477 lb,d1436 lb,d1435 lb,d1459 lb,d1480 lb,trivial⟩

private theorem d1202 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x593938786816674514132301 :=
  GapBounds.node lb full 0x593938786816674514132301 0 [(6,0x453412,0x6676949482778265624341201),(0x26,0x453401,0x6676949482778265624341201),(0x34,0x673412,0x69454979482778265624341201),(0x36,0x562301,0x6676949482778265624341201),(0x46,0x56342301,0x6676949482778265624341201)] [] [(0x57,16,18,false,[])]
    (by decide +kernel) ⟨d1434 lb,d1434 lb,d1436 lb,d1434 lb,d1434 lb,trivial⟩

private theorem d1201 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x363938786816674514132301 :=
  GapBounds.node lb full 0x363938786816674514132301 0 [(0x46,0x8978695845251303,0x14482449044827264656341201),(0x59,0x562301,0x6676949482778265624341201),(0x67,0,0x67363938786816674514132301)] [] [(0x56,16,18,true,[6]),(0x57,9,9,true,[7]),(0x69,6,6,false,[]),(0x79,16,18,true,[5])]
    (by decide +kernel) ⟨d1443 lb,d1434 lb,d1505 lb,trivial⟩

private theorem d1200 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x343938786816674514132301 :=
  GapBounds.node lb full 0x343938786816674514132301 0 [(6,0x786757482512,0x28893449044827264656341201),(0x26,0x786757481505,0x28893449044827264656341201),(0x46,0x8978695845251303,0x14482449044827264656341201),(0x47,0,0x47343938786816674514132301),(0x59,0x673412,0x69454979482778265624341201)] [] [(0x45,9,9,false,[]),(0x49,5,5,false,[]),(0x57,9,9,true,[7]),(0x79,16,18,true,[5])]
    (by decide +kernel) ⟨d1444 lb,d1444 lb,d1443 lb,d1504 lb,d1436 lb,trivial⟩

private theorem d1199 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x393878466816674514132301 :=
  GapBounds.node lb full 0x393878466816674514132301 0 [(0x36,0x8978695845251303,0x14482449044827264656341201),(0x59,0x56342301,0x6676949482778265624341201)] [] [(0x56,6,6,false,[]),(0x57,16,18,true,[7]),(0x67,4,6,false,[6]),(0x69,16,22,true,[9]),(0x79,16,18,true,[5])]
    (by decide +kernel) ⟨d1443 lb,d1434 lb,trivial⟩

private theorem d1198 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x363878466816674514132301 :=
  GapBounds.node lb full 0x363878466816674514132301 0 [(3,0x786758453523,0x14482449044827264656341201),(0x23,0x7867584535231303,0x14482449044827264656341201),(0x39,0x78675845251303,0x14482449044827264656341201),(0x56,0x8978683712,0x69454979482778265624341201),(0x79,0,0x79363878466816674514132301)] [] [(0x35,6,6,false,[]),(0x37,6,6,false,[3]),(0x57,16,18,true,[7]),(0x59,16,18,true,[9]),(0x67,16,18,true,[5]),(0x69,16,22,true,[9])]
    (by decide +kernel) ⟨d1443 lb,d1443 lb,d1443 lb,d1436 lb,d1503 lb,trivial⟩

private theorem d1197 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x597969466816674514132301 :=
  GapBounds.node lb full 0x597969466816674514132301 0 [(6,0x8956362513,0x47347978284804474656341201),(0x26,0x8936231505,0x47347978284804474656341201),(0x78,0,0x59797869466816674514132301)] [] [(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x57,16,18,true,[3]),(0x58,20,21,true,[8])]
    (by decide +kernel) ⟨d1470 lb,d1470 lb,d1502 lb,trivial⟩

private theorem d1196 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x397969466816674514132301 :=
  GapBounds.node lb full 0x397969466816674514132301 0 [(6,0,0x46397969066816674514132301),(0x26,0x1202,0x46397969066816674514132301),(0x78,0,0x39797869466816674514132301)] [] [(0x35,6,6,true,[5]),(0x37,16,18,true,[5]),(0x38,16,25,true,[8]),(0x57,16,18,true,[7]),(0x58,16,18,true,[8])]
    (by decide +kernel) ⟨d1495 lb,d1495 lb,d1500 lb,trivial⟩

private theorem d1195 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x897869466816674514132301 :=
  GapBounds.node lb full 0x897869466816674514132301 0 [(0x38,0x89,0x38783969466816674514132301)] [] [(6,0,0,true,[9]),(0x26,2,2,true,[9]),(0x35,20,20,true,[5,9]),(0x37,4,4,true,[7]),(0x39,0,0,false,[0]),(0x57,20,20,true,[7,9]),(0x58,20,20,true,[8,9]),(0x59,0,0,false,[0]),(0x78,20,21,true,[5,9])]
    (by decide +kernel) ⟨d1498 lb,trivial⟩

private theorem d1194 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797869466816674514132301 :=
  GapBounds.node lb full 0x797869466816674514132301 0 [(6,0,0x46797869066816674514132301),(0x26,0x1202,0x46797869066816674514132301),(0x38,0,0x79387869466816674514132301),(0x39,0,0x39797869466816674514132301),(0x58,0,0x58797869466816674514132301),(0x59,0,0x59797869466816674514132301)] [] [(7,16,18,true,[3,5]),(0x27,16,18,true,[3,5]),(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x57,16,18,true,[3,7]),(0x89,20,21,true,[5,9])]
    (by decide +kernel) ⟨d1493 lb,d1493 lb,d1499 lb,d1500 lb,d1501 lb,d1502 lb,trivial⟩

private theorem d1193 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387869466816674514132301 :=
  GapBounds.node lb full 0x387869466816674514132301 0 [(6,0x89786959392313,0x48894734480447264656341201),(0x26,0x89786959392301,0x48894734480447264656341201),(0x36,0x78675845251303,0x14482449044827264656341201),(0x39,0x89,0x38783969466816674514132301),(0x79,0,0x79387869466816674514132301)] [] [(0x35,6,6,true,[5]),(0x37,16,18,true,[5]),(0x57,16,18,true,[7]),(0x59,16,18,true,[9])]
    (by decide +kernel) ⟨d1462 lb,d1462 lb,d1443 lb,d1498 lb,d1499 lb,trivial⟩

private theorem d1192 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x783969466816674514132301 :=
  GapBounds.node lb full 0x783969466816674514132301 0 [(6,0x6959493912,0x78252434480447264656341201),(0x26,0x6959493901,0x78252434480447264656341201),(0x37,0,0x37783969466816674514132301),(0x38,0,0x38783969466816674514132301),(0x58,0x89796745251303,0x48780779277846265624341201)] [] [(0x35,16,18,true,[5]),(0x57,16,18,true,[7])]
    (by decide +kernel) ⟨d1459 lb,d1459 lb,d1497 lb,d1498 lb,d1432 lb,trivial⟩

private theorem d1191 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x398967466816674514132301 :=
  GapBounds.node lb full 0x398967466816674514132301 0 [(6,0x6959392313,0x48894734480447264656341201),(0x26,0x6959392301,0x48894734480447264656341201)] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[3]),(0x37,22,23,true,[7]),(0x56,6,6,false,[]),(0x57,8,8,true,[7])]
    (by decide +kernel) ⟨d1462 lb,d1462 lb,trivial⟩

private theorem d1190 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x387867466816674514132301 :=
  GapBounds.node lb full 0x387867466816674514132301 0 [(6,0x89,0x46397969066816674514132301),(0x26,0x891202,0x46397969066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,16,18,true,[5]),(0x37,16,18,true,[5]),(0x39,16,22,true,[9]),(0x56,6,6,false,[]),(0x57,16,18,true,[7]),(0x59,16,18,true,[9]),(0x67,5,5,false,[]),(0x69,4,6,false,[6]),(0x79,22,23,true,[9])]
    (by decide +kernel) ⟨d1495 lb,d1495 lb,trivial⟩

private theorem d1189 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x393767466816674514132301 :=
  GapBounds.node lb full 0x393767466816674514132301 0 [(6,0x896757473712,0x78252434480447264656341201),(0x26,0x896757473701,0x78252434480447264656341201),(0x36,0x8978685845251303,0x14482449044827264656341201),(0x59,0x786712,0x69454979482778265624341201)] [] [(0x56,6,6,false,[]),(0x58,16,18,true,[8]),(0x68,5,5,false,[]),(0x69,16,18,true,[5]),(0x89,16,22,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1459 lb,d1443 lb,d1436 lb,trivial⟩

private theorem d1188 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x890667466816674514132301 :=
  GapBounds.node lb full 0x890667466816674514132301 2 [(0x37,0x89796959493912,0x78252434480447264656341201),(0x39,0x6959392313,0x48894734480447264656341201),(0x59,0x8946362512,0x34470779482778265624341201)] [] [(0x35,6,6,true,[5]),(0x36,16,18,true,[5,6]),(0x56,16,18,true,[3,6]),(0x57,8,8,true,[7]),(0x67,0,0,false,[]),(0x69,22,23,true,[7,9]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1462 lb,d1435 lb,trivial⟩

private theorem d1187 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x680667466816674514132301 :=
  GapBounds.node lb full 0x680667466816674514132301 2 [(0x26,0x673623,0x45481447344804474656341201),(0x37,0x7868583412,0x57252434480447264656341201),(0x38,0x897935,0x37674669066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,16,17,true,[6,8]),(0x39,16,17,true,[8,9]),(0x56,16,18,true,[3,6]),(0x57,8,8,true,[7]),(0x58,16,17,true,[3,8]),(0x59,16,18,true,[3,9]),(0x67,0,0,false,[]),(0x69,8,8,false,[6]),(0x78,16,17,true,[3,8]),(0x79,22,23,true,[8,9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1472 lb,d1458 lb,d1487 lb,trivial⟩

private theorem d1186 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x595878066816674514132301 :=
  GapBounds.node lb full 0x595878066816674514132301 2 [(0x25,0x8978675746362413,0x29894549344804474656341201),(0x39,0x897967572312,0x48780779277846265624341201),(0x56,0x8978695847382712,0x78252434480447264656341201)] [] [(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x67,0,1,false,[]),(0x69,20,22,true,[9]),(0x79,16,18,true,[3])]
    (by decide +kernel) ⟨d1477 lb,d1432 lb,d1459 lb,trivial⟩

private theorem d1185 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x565878066816674514132301 :=
  GapBounds.node lb full 0x565878066816674514132301 2 [(0x25,0x897846362413,0x29894549344804474656341201),(0x36,0x89786857351402,0x69454979482778265624341201),(0x45,0x685748382712,0x78252434480447264656341201),(0x59,0x78675847382712,0x78252434480447264656341201),(0x79,0,0x79565878066816674514132301)] [] [(0x35,6,6,false,[]),(0x37,4,4,true,[7]),(0x39,16,18,true,[9]),(0x57,6,6,false,[5]),(0x67,16,18,true,[3]),(0x69,20,22,true,[9])]
    (by decide +kernel) ⟨d1477 lb,d1436 lb,d1459 lb,d1459 lb,d1496 lb,trivial⟩

private theorem d1184 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x393878066816674514132301 :=
  GapBounds.node lb full 0x393878066816674514132301 2 [(0x34,0x786757482512,0x28893449044827264656341201),(0x59,0x453412,0x6676949482778265624341201)] [] [(0x56,16,18,true,[6]),(0x57,16,18,true,[7]),(0x67,0,1,false,[]),(0x69,16,22,true,[9]),(0x79,16,18,true,[5])]
    (by decide +kernel) ⟨d1444 lb,d1434 lb,trivial⟩

private theorem d1183 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x597969066816674514132301 :=
  GapBounds.node lb full 0x597969066816674514132301 2 [(0x26,0x89,0x58782669066816674514132301),(0x46,0x8956362513,0x47347978284804474656341201),(0x78,0,0x59797869066816674514132301)] [] [(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x57,16,18,true,[3]),(0x58,20,25,true,[8])]
    (by decide +kernel) ⟨d1484 lb,d1470 lb,d1494 lb,trivial⟩

private theorem d1182 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x397969066816674514132301 :=
  GapBounds.node lb full 0x397969066816674514132301 2 [(0x26,0x897968594823,0x89144734480447264656341201),(0x46,0,0x46397969066816674514132301),(0x78,0,0x39797869066816674514132301)] [] [(0x35,6,6,true,[5]),(0x37,16,17,true,[7]),(0x38,16,17,true,[8]),(0x57,16,18,true,[7]),(0x58,16,18,true,[8])]
    (by decide +kernel) ⟨d1461 lb,d1495 lb,d1492 lb,trivial⟩

private theorem d1181 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x897869066816674514132301 :=
  GapBounds.node lb full 0x897869066816674514132301 2 [] [] [(0x26,2,2,true,[9]),(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x39,2,2,false,[2]),(0x46,5,5,true,[9]),(0x57,16,18,true,[3,7]),(0x58,2,2,true,[8,9]),(0x59,2,2,false,[2]),(0x78,16,17,true,[3,9])]
    (by decide +kernel) trivial

private theorem d1180 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797869066816674514132301 :=
  GapBounds.node lb full 0x797869066816674514132301 2 [(0x26,0,0x79782669066816674514132301),(0x38,0,0x38797869066816674514132301),(0x39,0,0x39797869066816674514132301),(0x46,0,0x46797869066816674514132301),(0x58,0,0x79587869066816674514132301),(0x59,0,0x59797869066816674514132301)] [] [(0x27,16,18,true,[3,5]),(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x47,16,18,true,[3,5]),(0x57,16,18,true,[3,7]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1486 lb,d1491 lb,d1492 lb,d1493 lb,d1490 lb,d1494 lb,trivial⟩

private theorem d1179 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x587869066816674514132301 :=
  GapBounds.node lb full 0x587869066816674514132301 2 [(0x26,0,0x58782669066816674514132301),(0x46,0x89786958493928,0x89144734480447264656341201),(0x56,0x78675847382712,0x78252434480447264656341201),(0x59,0,0x59587869066816674514132301),(0x79,0,0x79587869066816674514132301)] [] [(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x39,4,4,true,[9]),(0x57,16,18,true,[3])]
    (by decide +kernel) ⟨d1484 lb,d1461 lb,d1459 lb,d1489 lb,d1490 lb,trivial⟩

private theorem d1178 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x674669066816674514132301 :=
  GapBounds.node lb full 0x674669066816674514132301 2 [(0x26,0x35,0x46672669066816674514132301),(0x37,0,0x37674669066816674514132301),(0x89,0,0x89674669066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,16,18,true,[5,6]),(0x38,4,4,true,[8]),(0x39,4,4,true,[9]),(0x56,5,5,false,[5]),(0x57,8,8,true,[7]),(0x58,9,9,true,[8]),(0x59,16,18,true,[3,9]),(0x68,0,5,false,[]),(0x69,5,5,false,[]),(0x78,20,21,true,[5,8]),(0x79,20,21,true,[5,9])]
    (by decide +kernel) ⟨d1482 lb,d1487 lb,d1488 lb,trivial⟩

private theorem d1177 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x782669066816674514132301 :=
  GapBounds.node lb full 0x782669066816674514132301 3 [(0x38,0x7968594823,0x89144734480447264656341201),(0x58,0,0x58782669066816674514132301),(0x67,0,0x67782669066816674514132301),(0x79,0,0x79782669066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x39,4,4,true,[9]),(0x56,16,18,true,[3,6]),(0x57,9,9,true,[7]),(0x59,2,2,true,[9]),(0x68,18,22,true,[3,8]),(0x69,2,2,false,[]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1461 lb,d1484 lb,d1485 lb,d1486 lb,trivial⟩

private theorem d1176 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x672669066816674514132301 :=
  GapBounds.node lb full 0x672669066816674514132301 3 [(0x46,0,0x46672669066816674514132301),(0x57,0x897869594523,0x68481447344804474656341201),(0x89,0,0x89672669066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x39,4,4,true,[9]),(0x56,2,2,false,[5]),(0x58,9,9,true,[8]),(0x59,2,2,true,[9]),(0x68,0,2,false,[]),(0x69,2,2,false,[]),(0x78,18,19,true,[3,8]),(0x79,18,19,true,[3,9])]
    (by decide +kernel) ⟨d1482 lb,d1473 lb,d1483 lb,trivial⟩

private theorem d1175 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x377869794889474656341201 :=
  GapBounds.node lb full 0x377869794889474656341201 0 [] [(0x26,0x786823,0x694549482778265624341201)] [(0x27,16,19,true,[7]),(0x28,3,3,true,[8]),(0x67,16,21,true,[2]),(0x68,16,19,true,[2]),(0x78,3,3,false,[])]
    (by decide +kernel) trivial

private theorem d1174 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x276769894804474656341201 :=
  GapBounds.node lb full 0x276769894804474656341201 1 [(0x16,0x89674712,0x48780779277846265624341201),(0x34,0x7856342414,0x6676949482778265624341201),(0x45,0x78562414,0x6676949482778265624341201)] [] [(0x26,16,17,false,[])]
    (by decide +kernel) ⟨d1432 lb,d1434 lb,d1434 lb,trivial⟩

private theorem d1173 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x672747794804474656341201 :=
  GapBounds.node lb full 0x672747794804474656341201 1 [(0x23,0,0x67232747794804474656341201),(0x25,0x35,0x67232747794804474656341201)] [] [(0x26,16,19,true,[6]),(0x28,9,9,false,[]),(0x29,0,0,false,[]),(0x68,16,17,true,[8]),(0x69,0,0,true,[9]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1481 lb,d1481 lb,trivial⟩

private theorem d1172 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x232747794804474656341201 :=
  GapBounds.node lb full 0x232747794804474656341201 1 [(0x67,0,0x67232747794804474656341201),(0x79,0x8923,0x47347978284804474656341201)] [] [(0x36,16,19,true,[6,7]),(0x38,16,17,true,[7,8]),(0x39,18,21,true,[6,7]),(0x68,7,7,true,[8]),(0x69,0,0,true,[9]),(0x89,16,17,true,[7,9])]
    (by decide +kernel) ⟨d1481 lb,d1470 lb,trivial⟩

private theorem d1171 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x682829794804474656341201 :=
  GapBounds.node lb full 0x682829794804474656341201 1 [(0x23,0x8969574734,0x48780779277846265624341201),(0x25,0x89695747,0x48780779277846265624341201),(0x34,0x3424,0x6676949482778265624341201),(0x45,0x3524,0x6676949482778265624341201),(0x47,0x8979674727,0x48780779277846265624341201)] [] [(0x26,19,21,false,[])]
    (by decide +kernel) ⟨d1432 lb,d1432 lb,d1434 lb,d1434 lb,d1432 lb,trivial⟩

private theorem d1170 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x472829794804474656341201 :=
  GapBounds.node lb full 0x472829794804474656341201 1 [(0x23,0x8968574939,0x78252434480447264656341201),(0x25,0x897968594737,0x78252434480447264656341201),(0x68,0x8979674727,0x48780779277846265624341201)] [] [(0x26,19,21,true,[6]),(0x27,0,7,false,[2]),(0x67,19,21,true,[7]),(0x78,9,9,false,[])]
    (by decide +kernel) ⟨d1459 lb,d1459 lb,d1432 lb,trivial⟩

private theorem d1169 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x377968784804474656341201 :=
  GapBounds.node lb full 0x377968784804474656341201 1 [(0x26,0x57473424,0x48780779277846265624341201),(0x45,0x685748382817,0x78252434480447264656341201),(0x47,0x685748382817,0x78252434480447264656341201)] [] [(0x27,16,17,true,[7]),(0x29,3,3,true,[9]),(0x67,16,21,true,[2]),(0x69,19,21,true,[9]),(0x79,3,3,false,[])]
    (by decide +kernel) ⟨d1432 lb,d1459 lb,d1459 lb,trivial⟩

private theorem d1168 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x177968784804474656341201 :=
  GapBounds.node lb full 0x177968784804474656341201 2 [(0x26,0x4712,0x48780779277846265624341201),(0x34,0x68473727,0x14482449044827264656341201),(0x45,0x684727,0x14482449044827264656341201)] [] [(0x27,9,9,false,[]),(0x29,16,17,true,[9]),(0x67,19,21,true,[7]),(0x69,2,2,true,[9]),(0x79,2,2,false,[])]
    (by decide +kernel) ⟨d1432 lb,d1443 lb,d1443 lb,trivial⟩

private theorem d1167 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x577978344804474656341201 :=
  GapBounds.node lb full 0x577978344804474656341201 1 [(0x26,0x89573727,0x28893449044827264656341201),(0x28,0x786758473828,0x37780779277846265624341201),(0x49,0x352615,0x17797849344804474656341201),(0x68,0x78675847382817,0x78252434480447264656341201)] [] [(0x24,16,17,true,[4,8]),(0x27,16,17,true,[7,8]),(0x29,3,3,true,[9]),(0x46,0,0,false,[]),(0x47,3,3,false,[4]),(0x48,3,3,false,[]),(0x67,7,7,false,[]),(0x69,0,0,true,[9]),(0x78,5,5,false,[]),(0x79,5,5,false,[]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1444 lb,d1431 lb,d1478 lb,d1459 lb,trivial⟩

private theorem d1166 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x177978344804474656341201 :=
  GapBounds.node lb full 0x177978344804474656341201 2 [(0x26,0x8978482812,0x27297834480447264656341201),(0x28,0x472712,0x34470779482778265624341201),(0x49,0,0x17797849344804474656341201),(0x68,0x68473727,0x14482449044827264656341201)] [] [(0x24,16,17,true,[4,8]),(0x27,9,9,false,[]),(0x29,3,3,true,[9]),(0x46,0,0,false,[]),(0x47,2,2,false,[4]),(0x48,3,3,false,[]),(0x67,0,0,true,[7]),(0x69,0,0,true,[9]),(0x78,2,2,false,[]),(0x79,2,2,false,[]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1466 lb,d1435 lb,d1478 lb,d1443 lb,trivial⟩

private theorem d1165 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x684778344804474656341201 :=
  GapBounds.node lb full 0x684778344804474656341201 1 [(0x14,0x897845342613,0x29894549344804474656341201),(0x26,0x89685646341202,0x67694549482778265624341201),(0x45,0x6746362615,0x34470779482778265624341201),(0x49,0x685748382817,0x78252434480447264656341201),(0x79,0x2615,0x28797849344804474656341201)] [] [(0x24,0,0,false,[2]),(0x27,16,17,true,[7]),(0x29,16,17,true,[9]),(0x46,0,0,false,[]),(0x67,19,21,true,[7]),(0x69,19,21,true,[9])]
    (by decide +kernel) ⟨d1477 lb,d1433 lb,d1435 lb,d1459 lb,d1479 lb,trivial⟩

private theorem d1164 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x454778344804474656341201 :=
  GapBounds.node lb full 0x454778344804474656341201 1 [(0x26,0x89473727,0x28893449044827264656341201),(0x28,0x7968483828,0x37780779277846265624341201),(0x68,0x6746362615,0x34470779482778265624341201),(0x79,0x5745352615,0x17797849344804474656341201)] [] [(0x25,16,17,true,[5,8]),(0x27,5,5,true,[7]),(0x29,16,17,true,[8,9]),(0x56,0,0,false,[]),(0x57,5,5,false,[]),(0x58,5,5,false,[]),(0x59,5,5,false,[5]),(0x67,16,19,true,[2,7]),(0x69,16,19,true,[2,9]),(0x78,3,3,false,[]),(0x89,16,17,true,[2,9])]
    (by decide +kernel) ⟨d1444 lb,d1431 lb,d1435 lb,d1478 lb,trivial⟩

private theorem d1163 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x144778344804474656341201 :=
  GapBounds.node lb full 0x144778344804474656341201 2 [(0x26,0x89472712,0x28893449044827264656341201),(0x28,0x472712,0x34470779482778265624341201),(0x68,0x897845342613,0x29894549344804474656341201),(0x79,0x47,0x17797849344804474656341201)] [] [(0x24,16,17,true,[4,8]),(0x27,16,17,true,[7,8]),(0x29,16,17,true,[8,9]),(0x46,16,19,true,[2,6]),(0x47,2,2,false,[]),(0x48,2,2,false,[]),(0x49,2,2,false,[4]),(0x67,2,2,true,[7]),(0x69,16,19,true,[2,9]),(0x78,3,3,false,[]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1444 lb,d1435 lb,d1477 lb,d1478 lb,trivial⟩

private theorem d1162 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x698949344804474656341201 :=
  GapBounds.node lb full 0x698949344804474656341201 1 [(0x14,0x7869472712,0x28893449044827264656341201),(0x26,0x89472313,0x48780779277846265624341201),(0x45,0x896746362615,0x34470779482778265624341201),(0x78,0x2615,0x29797849344804474656341201)] [] [(0x27,8,8,true,[7]),(0x28,16,17,true,[8]),(0x67,19,20,true,[7]),(0x68,19,20,true,[8])]
    (by decide +kernel) ⟨d1444 lb,d1432 lb,d1435 lb,d1480 lb,trivial⟩

private theorem d1161 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x298949344804474656341201 :=
  GapBounds.node lb full 0x298949344804474656341201 1 [(0x14,0x89472712,0x34470779482778265624341201),(0x26,0x89472313,0x48780779277846265624341201),(0x45,0,0x29894549344804474656341201),(0x78,0,0x29797849344804474656341201)] [] [(0x27,16,17,true,[7]),(0x28,16,17,true,[8]),(0x67,7,7,false,[]),(0x68,7,7,true,[8])]
    (by decide +kernel) ⟨d1435 lb,d1432 lb,d1477 lb,d1480 lb,trivial⟩

private theorem d1160 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x697949344804474656341201 :=
  GapBounds.node lb full 0x697949344804474656341201 1 [(0x14,0x69472712,0x28893449044827264656341201),(0x26,0x89472313,0x48780779277846265624341201),(0x45,0x89685748382817,0x78252434480447264656341201),(0x78,0x2615,0x29797849344804474656341201)] [] [(0x27,16,25,true,[7]),(0x28,16,25,true,[8]),(0x67,7,7,false,[]),(0x68,19,20,true,[8])]
    (by decide +kernel) ⟨d1444 lb,d1432 lb,d1459 lb,d1480 lb,trivial⟩

private theorem d1159 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x297949344804474656341201 :=
  GapBounds.node lb full 0x297949344804474656341201 1 [(0x14,0x89472712,0x34470779482778265624341201),(0x26,0x89472313,0x48780779277846265624341201),(0x45,0x89786758482813,0x14482449044827264656341201),(0x78,0,0x29797849344804474656341201)] [] [(0x27,16,25,true,[7]),(0x28,16,25,true,[8]),(0x67,7,7,false,[]),(0x68,7,7,true,[8])]
    (by decide +kernel) ⟨d1435 lb,d1432 lb,d1443 lb,d1480 lb,trivial⟩

private theorem d1158 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797849344804474656341201 :=
  GapBounds.node lb full 0x797849344804474656341201 1 [(0x14,0,0x79781449344804474656341201),(0x17,0,0x17797849344804474656341201),(0x26,0,0x79784934480447264656341201),(0x28,0,0x28797849344804474656341201),(0x29,0,0x29797849344804474656341201),(0x45,0x45352615,0x79781449344804474656341201),(0x47,0x89695745352615,0x48791449344804474656341201),(0x57,0x352615,0x17797849344804474656341201),(0x68,0x2615,0x28797849344804474656341201),(0x69,0x2615,0x29797849344804474656341201)] [] [(0x27,7,7,false,[2]),(0x67,7,7,false,[]),(0x89,16,17,true,[2,9])]
    (by decide +kernel) ⟨d1474 lb,d1478 lb,d1465 lb,d1479 lb,d1480 lb,d1474 lb,d1475 lb,d1478 lb,d1479 lb,d1480 lb,trivial⟩

private theorem d1157 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x894549344804474656341201 :=
  GapBounds.node lb full 0x894549344804474656341201 1 [(0x26,0x89793424,0x78252434480447264656341201),(0x29,0,0x29894549344804474656341201),(0x57,0,0x89574549344804474656341201),(0x69,0x896746362615,0x34470779482778265624341201),(0x78,0x45352615,0x79781449344804474656341201)] [] [(0x25,16,17,true,[5,9]),(0x27,8,8,true,[7]),(0x28,16,17,true,[8,9]),(0x56,0,0,false,[]),(0x58,8,8,false,[5]),(0x59,5,5,false,[]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x79,5,5,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1477 lb,d1476 lb,d1435 lb,d1474 lb,trivial⟩

private theorem d1156 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x574549344804474656341201 :=
  GapBounds.node lb full 0x574549344804474656341201 1 [(0x15,0x7826,0x45481447344804474656341201),(0x26,0x3424,0x57252434480447264656341201),(0x27,0x673424,0x57252434480447264656341201),(0x89,0,0x89574549344804474656341201)] [] [(0x25,5,5,false,[2]),(0x28,16,21,true,[6,8]),(0x29,5,5,true,[9]),(0x58,5,5,false,[5]),(0x59,5,5,false,[]),(0x67,3,20,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,19,21,true,[6,8]),(0x79,19,21,true,[6,9])]
    (by decide +kernel) ⟨d1472 lb,d1458 lb,d1458 lb,d1476 lb,trivial⟩

private theorem d1155 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x791449344804474656341201 :=
  GapBounds.node lb full 0x791449344804474656341201 2 [(0x26,0x892412,0x78252434480447264656341201),(0x29,0x89472712,0x34470779482778265624341201),(0x48,0,0x48791449344804474656341201),(0x69,0x69472712,0x28893449044827264656341201),(0x78,0,0x79781449344804474656341201)] [] [(0x24,3,3,false,[]),(0x27,16,21,true,[6,7]),(0x28,16,21,true,[6,8]),(0x46,7,7,true,[6]),(0x47,9,9,false,[4]),(0x49,2,2,false,[]),(0x67,7,7,false,[]),(0x68,2,2,true,[8]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1435 lb,d1475 lb,d1444 lb,d1474 lb,trivial⟩

private theorem d1154 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x781449344804474656341201 :=
  GapBounds.node lb full 0x781449344804474656341201 2 [(0x26,0x2412,0x78252434480447264656341201),(0x28,0x68572412,0x78252434480447264656341201),(0x68,0x68573727,0x14482449044827264656341201),(0x79,0,0x79781449344804474656341201)] [] [(0x24,3,3,false,[]),(0x27,16,17,true,[7,8]),(0x29,16,17,true,[8,9]),(0x46,7,7,true,[6]),(0x47,2,2,false,[4]),(0x48,9,9,true,[8]),(0x49,2,2,false,[]),(0x67,7,7,false,[]),(0x69,2,2,true,[9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1459 lb,d1443 lb,d1474 lb,trivial⟩

private theorem d1153 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x891447344804474656341201 :=
  GapBounds.node lb full 0x891447344804474656341201 2 [(0x26,0,0x89144734480447264656341201),(0x69,0x6948342913,0x48894734480447264656341201)] [] [(0x24,16,17,true,[4,9]),(0x27,8,8,true,[7]),(0x29,3,3,true,[9]),(0x46,0,21,true,[6]),(0x47,2,2,false,[]),(0x49,16,17,true,[2,9]),(0x67,2,2,true,[7]),(0x79,2,2,true,[9])]
    (by decide +kernel) ⟨d1461 lb,d1462 lb,trivial⟩

private theorem d1152 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x481447344804474656341201 :=
  GapBounds.node lb full 0x481447344804474656341201 2 [(0x26,0x78452412,0x57252434480447264656341201),(0x45,0,0x45481447344804474656341201),(0x68,0,0x68481447344804474656341201)] [] [(0x24,16,17,true,[4,8]),(0x27,8,8,true,[7]),(0x28,16,17,true,[2,8]),(0x29,16,17,true,[8,9]),(0x46,0,21,true,[6]),(0x47,2,2,false,[]),(0x49,2,2,false,[4]),(0x67,2,2,true,[7]),(0x69,0,21,true,[9]),(0x78,16,17,true,[2,8]),(0x79,19,21,true,[6,9]),(0x89,16,17,true,[2,9])]
    (by decide +kernel) ⟨d1458 lb,d1472 lb,d1473 lb,trivial⟩

private theorem d1151 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x477978284804474656341201 :=
  GapBounds.node lb full 0x477978284804474656341201 1 [(0x37,0,0x47347978284804474656341201),(0x57,0x4535,0x47347978284804474656341201)] [] [(0x26,7,7,true,[6]),(0x27,16,17,true,[7]),(0x29,16,17,true,[9]),(0x67,16,19,true,[7]),(0x69,0,0,true,[9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1470 lb,d1470 lb,trivial⟩

private theorem d1150 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x377978284804474656341201 :=
  GapBounds.node lb full 0x377978284804474656341201 1 [(0x45,0x45,0x57347978284804474656341201),(0x47,0,0x47347978284804474656341201)] [] [(0x26,7,7,true,[6]),(0x27,16,17,true,[7]),(0x29,16,17,true,[9]),(0x67,7,7,false,[]),(0x69,0,0,true,[9]),(0x79,3,3,false,[])]
    (by decide +kernel) ⟨d1471 lb,d1470 lb,trivial⟩

private theorem d1149 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x347978284804474656341201 :=
  GapBounds.node lb full 0x347978284804474656341201 1 [(0x47,0,0x47347978284804474656341201),(0x57,0,0x57347978284804474656341201)] [] [(0x24,16,17,true,[4]),(0x26,7,7,true,[6]),(0x29,16,17,true,[9]),(0x46,0,0,false,[]),(0x49,18,21,true,[6]),(0x69,0,0,true,[9])]
    (by decide +kernel) ⟨d1470 lb,d1471 lb,trivial⟩

private theorem d1148 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x477968284804474656341201 :=
  GapBounds.node lb full 0x477968284804474656341201 1 [] [] [(0x26,16,17,true,[6]),(0x27,16,17,true,[7]),(0x29,16,17,true,[9]),(0x67,16,19,true,[7]),(0x69,0,0,true,[9]),(0x79,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1147 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x897934284804474656341201 :=
  GapBounds.node lb full 0x897934284804474656341201 1 [] [] [(0x24,16,17,true,[4]),(0x26,7,7,true,[6]),(0x28,16,17,true,[8]),(0x46,0,0,false,[]),(0x48,18,21,true,[6]),(0x68,0,0,true,[8])]
    (by decide +kernel) trivial

private theorem d1146 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x796834284804474656341201 :=
  GapBounds.node lb full 0x796834284804474656341201 1 [] [] [(0x24,16,17,true,[4]),(0x26,16,17,true,[6]),(0x29,16,17,true,[9]),(0x46,0,17,false,[]),(0x49,18,21,true,[6]),(0x69,0,0,true,[9])]
    (by decide +kernel) trivial

private theorem d1145 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x496834284804474656341201 :=
  GapBounds.node lb full 0x496834284804474656341201 1 [] [] [(0x14,16,21,true,[6]),(0x26,16,17,true,[6]),(0x27,16,17,true,[7]),(0x29,16,17,true,[9]),(0x45,16,21,true,[6]),(0x67,16,19,true,[7]),(0x69,7,7,true,[9]),(0x79,16,25,true,[9])]
    (by decide +kernel) trivial

private theorem d1144 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x287879488947264656341201 :=
  GapBounds.node lb full 0x287879488947264656341201 0 [(2,0x8924,0x24297978480447264656341201),(0x12,0x892401,0x24297978480447264656341201),(0x23,0x89241401,0x24297978480447264656341201),(0x25,0x89241401,0x24297978480447264656341201)] [] [(7,16,19,true,[8]),(0x17,16,19,true,[8]),(0x27,16,19,true,[8]),(0x37,16,19,true,[8]),(0x57,16,19,true,[8]),(0x89,16,19,false,[7])]
    (by decide +kernel) ⟨d1469 lb,d1469 lb,d1469 lb,d1469 lb,trivial⟩

private theorem d1143 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x484724298947264656341201 :=
  GapBounds.node lb full 0x484724298947264656341201 0 [] [(0x79,0x7868,0x694549482778265624341201)] [(0x78,8,8,false,[]),(0x89,7,7,false,[])]
    (by decide +kernel) trivial

private theorem d1142 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x488902282747264656341201 :=
  GapBounds.node lb full 0x488902282747264656341201 1 [] [(0x79,0x78681202,0x694549482778265624341201)] [(0x27,0,0,false,[]),(0x28,0,0,false,[2]),(0x29,0,0,false,[]),(0x78,0,0,true,[8]),(0x89,7,7,false,[])]
    (by decide +kernel) trivial

private theorem d1141 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x274779480447264656341201 :=
  GapBounds.node lb full 0x274779480447264656341201 1 [(0x12,0x8924,0x14482449044827264656341201),(0x23,0x892414,0x14482449044827264656341201),(0x25,0x892414,0x14482449044827264656341201),(0x79,0x685737271202,0x69454979482778265624341201)] [] [(0x28,0,0,false,[2]),(0x29,0,0,false,[]),(0x78,16,19,true,[8]),(0x89,19,21,true,[9])]
    (by decide +kernel) ⟨d1443 lb,d1443 lb,d1443 lb,d1436 lb,trivial⟩

private theorem d1140 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x297978480447264656341201 :=
  GapBounds.node lb full 0x297978480447264656341201 1 [(0x24,0,0x24297978480447264656341201),(0x34,0,0x29797834480447264656341201),(0x45,0x4535,0x29797834480447264656341201)] [] [(0x17,16,19,true,[9]),(0x27,16,19,true,[9]),(0x28,23,23,true,[8,9]),(0x37,16,19,true,[9]),(0x47,16,19,true,[9]),(0x57,16,19,true,[9]),(0x89,16,19,false,[7])]
    (by decide +kernel) ⟨d1469 lb,d1468 lb,d1468 lb,trivial⟩

private theorem d1139 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797834480447264656341201 :=
  GapBounds.node lb full 0x797834480447264656341201 1 [(0x17,0x8978482812,0x27297834480447264656341201),(0x24,0,0x79782434480447264656341201),(0x27,0x89,0x28893449044827264656341201),(0x28,0x897868341202,0x67694549482778265624341201),(0x29,0,0x29797834480447264656341201),(0x47,0x89473727,0x28893449044827264656341201),(0x49,0,0x79784934480447264656341201),(0x57,0x89573727,0x28893449044827264656341201)] [] [(0x48,3,3,false,[]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1466 lb,d1460 lb,d1444 lb,d1433 lb,d1468 lb,d1444 lb,d1465 lb,d1444 lb,trivial⟩

private theorem d1138 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x477834480447264656341201 :=
  GapBounds.node lb full 0x477834480447264656341201 1 [(0x14,0x89472712,0x28893449044827264656341201),(0x24,0x8947,0x28893449044827264656341201),(0x27,0,0x27477834480447264656341201),(0x28,0x89685646341202,0x67694549482778265624341201),(0x29,0x8978,0x48893449044827264656341201),(0x45,0x89473727,0x28893449044827264656341201),(0x49,0x89473727,0x28893449044827264656341201),(0x79,0x47,0x79784934480447264656341201)] [] [(0x78,3,3,false,[]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1444 lb,d1444 lb,d1467 lb,d1433 lb,d1445 lb,d1444 lb,d1444 lb,d1465 lb,trivial⟩

private theorem d1137 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x297834480447264656341201 :=
  GapBounds.node lb full 0x297834480447264656341201 1 [(0x27,0,0x27297834480447264656341201),(0x47,0x8978,0x48893449044827264656341201),(0x89,0x7868563424,0x6676949482778265624341201)] [] [(0x48,3,3,false,[]),(0x49,16,19,true,[9]),(0x79,16,19,true,[9])]
    (by decide +kernel) ⟨d1466 lb,d1445 lb,d1434 lb,trivial⟩

private theorem d1136 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x277834480447264656341201 :=
  GapBounds.node lb full 0x277834480447264656341201 1 [(0x12,0x8912,0x28893449044827264656341201),(0x24,0x89,0x28893449044827264656341201),(0x25,0x89,0x28893449044827264656341201),(0x29,0x89,0x28893449044827264656341201),(0x49,0,0x49344824270447264656341201),(0x78,0x8968564634261202,0x67694549482778265624341201)] [] [(0x47,16,19,true,[7]),(0x48,3,3,false,[]),(0x79,16,19,true,[9]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1444 lb,d1444 lb,d1444 lb,d1444 lb,d1446 lb,d1433 lb,trivial⟩

private theorem d1135 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x794934480447264656341201 :=
  GapBounds.node lb full 0x794934480447264656341201 1 [(0x14,0x892412,0x78252434480447264656341201),(0x27,0,0x29493448270447264656341201),(0x28,0x78,0x89493448270447264656341201),(0x29,0x89472313,0x48780779277846265624341201),(0x45,0x893424,0x78252434480447264656341201),(0x78,0,0x79784934480447264656341201)] [] [(0x89,19,20,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1451 lb,d1452 lb,d1432 lb,d1459 lb,d1465 lb,trivial⟩

private theorem d1134 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x784934480447264656341201 :=
  GapBounds.node lb full 0x784934480447264656341201 1 [(0x14,0x2412,0x78252434480447264656341201),(0x27,0,0x49344824270447264656341201),(0x28,0x8978685646341202,0x67694549482778265624341201),(0x29,0,0x78294934480447264656341201),(0x45,0x3424,0x78252434480447264656341201),(0x47,0x78482813,0x14482449044827264656341201),(0x79,0,0x79784934480447264656341201)] [] [(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1446 lb,d1433 lb,d1464 lb,d1459 lb,d1443 lb,d1465 lb,trivial⟩

private theorem d1133 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x294934480447264656341201 :=
  GapBounds.node lb full 0x294934480447264656341201 1 [(0x27,0,0x27294934480447264656341201),(0x28,0x78,0x27294934480447264656341201),(0x78,0,0x78294934480447264656341201)] [] [(0x14,16,21,true,[9]),(0x45,16,21,true,[9]),(0x79,16,21,false,[4]),(0x89,16,21,false,[4])]
    (by decide +kernel) ⟨d1463 lb,d1463 lb,d1464 lb,trivial⟩

private theorem d1132 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x894734480447264656341201 :=
  GapBounds.node lb full 0x894734480447264656341201 1 [(0x14,0,0x89144734480447264656341201),(0x48,0,0x48894734480447264656341201)] [] [(0x24,3,3,false,[2]),(0x27,18,21,true,[7]),(0x29,3,3,true,[9]),(0x49,3,3,false,[]),(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1461 lb,d1462 lb,trivial⟩

private theorem d1131 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x144734480447264656341201 :=
  GapBounds.node lb full 0x144734480447264656341201 2 [(0x48,0x78452412,0x57252434480447264656341201),(0x49,0x8978452412,0x57252434480447264656341201),(0x89,0,0x89144734480447264656341201)] [] [(0x24,18,21,true,[4]),(0x27,18,21,true,[7]),(0x28,18,21,true,[8]),(0x29,18,21,true,[9]),(0x47,2,2,false,[]),(0x78,19,21,true,[8]),(0x79,19,21,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1458 lb,d1461 lb,trivial⟩

private theorem d1130 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x782434480447264656341201 :=
  GapBounds.node lb full 0x782434480447264656341201 1 [(0x25,0,0x78252434480447264656341201),(0x27,0x8947,0x28893449044827264656341201),(0x48,0x573727,0x48780779277846265624341201),(0x79,0,0x79782434480447264656341201)] [] [(0x28,3,3,false,[]),(0x29,3,3,false,[2]),(0x47,16,19,true,[7]),(0x49,16,19,true,[9]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1459 lb,d1444 lb,d1432 lb,d1460 lb,trivial⟩

private theorem d1129 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x252434480447264656341201 :=
  GapBounds.node lb full 0x252434480447264656341201 1 [(0x57,0,0x57252434480447264656341201),(0x58,0x78,0x57252434480447264656341201),(0x59,0x8978,0x57252434480447264656341201),(0x78,0,0x78252434480447264656341201),(0x79,0x89,0x78252434480447264656341201),(0x89,0x8979,0x78252434480447264656341201)] [] [(0x45,5,5,false,[]),(0x47,16,19,true,[7]),(0x48,16,19,true,[8]),(0x49,16,19,true,[9])]
    (by decide +kernel) ⟨d1458 lb,d1458 lb,d1458 lb,d1459 lb,d1459 lb,d1459 lb,trivial⟩

private theorem d1128 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x477928480447264656341201 :=
  GapBounds.node lb full 0x477928480447264656341201 1 [] [(0x89,0x78681202,0x694549482778265624341201)] [(0x27,0,0,false,[2]),(0x29,19,21,true,[9]),(0x78,9,9,false,[]),(0x79,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1127 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x793428480447264656341201 :=
  GapBounds.node lb full 0x793428480447264656341201 1 [(0x24,0,0x79243428480447264656341201),(0x27,0x8979342414,0x14482449044827264656341201),(0x89,0x7868563424,0x6676949482778265624341201)] [] [(0x29,19,21,true,[9]),(0x48,3,3,false,[]),(0x49,18,21,true,[8])]
    (by decide +kernel) ⟨d1457 lb,d1443 lb,d1434 lb,trivial⟩

private theorem d1126 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x243428480447264656341201 :=
  GapBounds.node lb full 0x243428480447264656341201 1 [(0x47,0,0x47243428480447264656341201),(0x49,0x78,0x29493448270447264656341201),(0x79,0,0x79243428480447264656341201)] [] [(0x12,18,21,true,[8]),(0x25,18,21,true,[8]),(0x27,18,21,true,[8]),(0x29,18,21,true,[8]),(0x48,3,3,false,[]),(0x78,18,21,false,[2]),(0x89,3,3,true,[9])]
    (by decide +kernel) ⟨d1456 lb,d1451 lb,d1457 lb,trivial⟩

private theorem d1125 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x792928480447264656341201 :=
  GapBounds.node lb full 0x792928480447264656341201 1 [(0x34,0,0x79342928480447264656341201),(0x45,0x34,0x79342928480447264656341201),(0x47,0,0x47792928480447264656341201)] [] [(0x12,2,2,true,[9]),(0x23,19,21,true,[9]),(0x24,19,21,true,[9]),(0x25,19,21,true,[9]),(0x27,19,21,true,[9]),(0x78,9,9,false,[2]),(0x89,2,2,false,[1])]
    (by decide +kernel) ⟨d1454 lb,d1454 lb,d1455 lb,trivial⟩

private theorem d1124 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x342928480447264656341201 :=
  GapBounds.node lb full 0x342928480447264656341201 1 [(0x12,0x783424,0x14482449044827264656341201),(0x24,0x78342414,0x14482449044827264656341201),(0x25,0x78342414,0x14482449044827264656341201),(0x27,0x78342414,0x14482449044827264656341201),(0x49,0x78,0x29493448270447264656341201),(0x78,0x897868564634261202,0x67694549482778265624341201),(0x79,0,0x79342928480447264656341201)] [] [(0x47,18,21,true,[8]),(0x48,3,3,false,[]),(0x89,3,3,true,[9])]
    (by decide +kernel) ⟨d1443 lb,d1443 lb,d1443 lb,d1443 lb,d1451 lb,d1433 lb,d1454 lb,trivial⟩

private theorem d1123 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x342728480447264656341201 :=
  GapBounds.node lb full 0x342728480447264656341201 1 [(0x12,0x783424,0x14482449044827264656341201),(0x24,0x78342414,0x14482449044827264656341201),(0x25,0x78342414,0x14482449044827264656341201),(0x29,0x78342414,0x14482449044827264656341201),(0x49,0x78,0x49344824270447264656341201),(0x78,0x8968564634261202,0x67694549482778265624341201)] [] [(0x47,16,21,true,[8]),(0x48,3,3,false,[]),(0x79,19,21,true,[9]),(0x89,3,3,true,[9])]
    (by decide +kernel) ⟨d1443 lb,d1443 lb,d1443 lb,d1443 lb,d1446 lb,d1433 lb,trivial⟩

private theorem d1122 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x122728480447264656341201 :=
  GapBounds.node lb full 0x122728480447264656341201 2 [(0x34,0x783424,0x14482449044827264656341201),(0x45,0x7824,0x14482449044827264656341201),(0x78,0x4712,0x48780779277846265624341201)] [] [(0x27,2,2,false,[]),(0x28,2,2,false,[]),(0x29,2,2,false,[2]),(0x79,2,2,true,[9]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1443 lb,d1443 lb,d1432 lb,trivial⟩

private theorem d1121 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x797848270447264656341201 :=
  GapBounds.node lb full 0x797848270447264656341201 1 [(0x17,0x89685747341402,0x69454979482778265624341201),(0x24,0x89786834241202,0x67694549482778265624341201),(0x27,0x89684734241502,0x69454979482778265624341201),(0x29,0,0x29797848270447264656341201),(0x34,0x897868341202,0x67694549482778265624341201),(0x37,0x896847341502,0x69454979482778265624341201),(0x45,0x8978681202,0x67694549482778265624341201),(0x47,0x8968351502,0x69454979482778265624341201),(0x57,0x89685747351502,0x69454979482778265624341201)] [] []
    (by decide +kernel) ⟨d1436 lb,d1433 lb,d1436 lb,d1453 lb,d1433 lb,d1436 lb,d1433 lb,d1436 lb,d1436 lb,trivial⟩

private theorem d1120 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x493448270447264656341201 :=
  GapBounds.node lb full 0x493448270447264656341201 1 [(0x28,0,0x49344824270447264656341201),(0x29,0,0x29493448270447264656341201),(0x89,0,0x89493448270447264656341201)] [] [(0x14,16,21,true,[7]),(0x24,16,21,true,[7]),(0x45,16,21,true,[7]),(0x78,16,21,false,[4]),(0x79,16,21,false,[4])]
    (by decide +kernel) ⟨d1446 lb,d1451 lb,d1452 lb,trivial⟩

private theorem d1119 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x492448270447264656341201 :=
  GapBounds.node lb full 0x492448270447264656341201 1 [(0x14,0,0x14492448270447264656341201),(0x34,0x2313,0x14492448270447264656341201),(0x45,0x342313,0x14492448270447264656341201),(0x78,0x897868564634241202,0x67694549482778265624341201),(0x79,0x68574734241202,0x69454979482778265624341201),(0x89,0,0x89492448270447264656341201)] [] []
    (by decide +kernel) ⟨d1449 lb,d1449 lb,d1449 lb,d1433 lb,d1436 lb,d1450 lb,trivial⟩

private theorem d1118 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x344928270447264656341201 :=
  GapBounds.node lb full 0x344928270447264656341201 1 [(0x12,0x894712,0x37780779277846265624341201),(0x24,0x8947,0x37780779277846265624341201),(0x25,0x8947,0x37780779277846265624341201),(0x29,0x8947,0x37780779277846265624341201),(0x79,0x7868564634261202,0x67694549482778265624341201),(0x89,0,0x34498924270447264656341201)] [] [(0x47,9,9,false,[]),(0x48,18,21,true,[7]),(0x49,3,3,false,[]),(0x78,0,0,true,[8])]
    (by decide +kernel) ⟨d1431 lb,d1431 lb,d1431 lb,d1431 lb,d1433 lb,d1447 lb,trivial⟩

private theorem d1117 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x244928270447264656341201 :=
  GapBounds.node lb full 0x244928270447264656341201 1 [(0x34,0x8947,0x37780779277846265624341201),(0x45,0x89574535,0x37780779277846265624341201),(0x79,0x8947,0x48780779277846265624341201)] [] [(0x47,0,0,false,[]),(0x48,8,8,false,[4]),(0x49,8,8,false,[]),(0x78,0,0,true,[8]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1431 lb,d1431 lb,d1432 lb,trivial⟩

private theorem d1116 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x798924270447264656341201 :=
  GapBounds.node lb full 0x798924270447264656341201 1 [(0x47,0,0x47798924270447264656341201)] [(0x12,0x7868341402,0x694549482778265624341201),(0x23,0x786834241202,0x694549482778265624341201),(0x25,0x786834241202,0x694549482778265624341201),(0x27,0x786834241202,0x694549482778265624341201),(0x28,0x786834241202,0x694549482778265624341201)] []
    (by decide +kernel) ⟨d1448 lb,trivial⟩

private theorem d1115 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x498924270447264656341201 :=
  GapBounds.node lb full 0x498924270447264656341201 1 [(0x34,0,0x34498924270447264656341201),(0x45,0x4535,0x34498924270447264656341201)] [] [(0x12,16,24,true,[9]),(0x23,16,24,true,[9]),(0x24,16,24,true,[9]),(0x25,16,24,true,[9]),(0x28,16,24,true,[9]),(0x47,0,0,false,[]),(0x79,16,24,false,[2])]
    (by decide +kernel) ⟨d1447 lb,d1447 lb,trivial⟩

private theorem d1114 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x288924270447264656341201 :=
  GapBounds.node lb full 0x288924270447264656341201 1 [] [(0x79,0x786834241202,0x694549482778265624341201)] [(0x47,0,0,false,[]),(0x48,8,8,false,[]),(0x49,16,24,true,[9]),(0x78,0,0,true,[8]),(0x89,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1113 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x344824270447264656341201 :=
  GapBounds.node lb full 0x344824270447264656341201 1 [(0x12,0x4712,0x37780779277846265624341201),(0x24,0x47,0x37780779277846265624341201),(0x25,0x47,0x37780779277846265624341201),(0x29,0x47,0x37780779277846265624341201),(0x49,0,0x49344824270447264656341201),(0x78,0x8968564634261202,0x67694549482778265624341201)] [] [(0x47,8,8,false,[]),(0x48,3,3,false,[]),(0x79,0,0,true,[9]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1431 lb,d1431 lb,d1431 lb,d1431 lb,d1446 lb,d1433 lb,trivial⟩

private theorem d1112 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x482889044827264656341201 :=
  GapBounds.node lb full 0x482889044827264656341201 1 [(0x14,0x89,0x14482449044827264656341201),(0x34,0x89342414,0x14482449044827264656341201),(0x45,0x892414,0x14482449044827264656341201),(0x79,0x7868564634241202,0x67694549482778265624341201)] [] [(0x47,0,0,false,[4]),(0x49,0,0,false,[]),(0x78,16,19,true,[8]),(0x89,19,21,true,[9])]
    (by decide +kernel) ⟨d1443 lb,d1443 lb,d1443 lb,d1433 lb,trivial⟩

private theorem d1111 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x798949044827264656341201 :=
  GapBounds.node lb full 0x798949044827264656341201 1 [(0x28,0x8947,0x48780779277846265624341201),(0x34,0x68563424,0x6676949482778265624341201),(0x45,0x685624,0x6676949482778265624341201)] [(0x24,0x786834241202,0x694549482778265624341201)] [(0x78,16,19,false,[])]
    (by decide +kernel) ⟨d1432 lb,d1434 lb,d1434 lb,trivial⟩

private theorem d1110 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x288949044827264656341201 :=
  GapBounds.node lb full 0x288949044827264656341201 1 [(0x34,0,0x28893449044827264656341201),(0x45,0x4535,0x28893449044827264656341201),(0x79,0x8947,0x48780779277846265624341201)] [] [(0x78,16,19,true,[8]),(0x89,7,7,false,[])]
    (by decide +kernel) ⟨d1444 lb,d1444 lb,d1432 lb,trivial⟩

private theorem d1109 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x893449044827264656341201 :=
  GapBounds.node lb full 0x893449044827264656341201 1 [(0x28,0,0x28893449044827264656341201),(0x48,0,0x48893449044827264656341201),(0x79,0x68563424,0x6676949482778265624341201)] [] [(0x47,16,19,true,[7]),(0x49,3,3,false,[]),(0x78,16,19,true,[8])]
    (by decide +kernel) ⟨d1444 lb,d1445 lb,d1434 lb,trivial⟩

private theorem d1108 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x892449044827264656341201 :=
  GapBounds.node lb full 0x892449044827264656341201 1 [] [(0x79,0x786834241202,0x694549482778265624341201)] [(0x47,9,9,false,[]),(0x48,8,8,false,[4]),(0x49,7,7,false,[]),(0x78,16,19,true,[8])]
    (by decide +kernel) trivial

private theorem d1107 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x482449044827264656341201 :=
  GapBounds.node lb full 0x482449044827264656341201 1 [(0x14,0,0x14482449044827264656341201),(0x34,0x342414,0x14482449044827264656341201),(0x45,0x2414,0x14482449044827264656341201),(0x78,0x8968574734241202,0x69454979482778265624341201)] [] [(0x47,7,7,false,[4]),(0x49,7,7,false,[]),(0x79,16,19,true,[9]),(0x89,19,21,true,[9])]
    (by decide +kernel) ⟨d1443 lb,d1443 lb,d1443 lb,d1436 lb,trivial⟩

private theorem d1106 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x698907792778244656341201 :=
  GapBounds.node lb full 0x698907792778244656341201 1 [(0x48,0x89796747,0x48780779277846265624341201),(0x67,0,0x67698907792778244656341201)] [(0x46,0x786834241202,0x694549482778265624341201),(0x78,0x8968472312,0x493448270447264656341201)] [(0x68,16,19,true,[4])]
    (by decide +kernel) ⟨d1432 lb,d1442 lb,trivial⟩

private theorem d1105 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x687807792778244656341201 :=
  GapBounds.node lb full 0x687807792778244656341201 1 [(0x37,0,0x68377807792778265624341201),(0x46,0,0x48780779277846265624341201),(0x49,0x8969,0x48780779277846265624341201),(0x57,0x35,0x68377807792778265624341201),(0x69,0,0x69687807792778244656341201)] [] [(0x67,16,19,true,[4]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1437 lb,d1432 lb,d1432 lb,d1437 lb,d1441 lb,trivial⟩

private theorem d1104 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x487807792778244656341201 :=
  GapBounds.node lb full 0x487807792778244656341201 1 [(0x37,0x47,0x34470779482778265624341201),(0x46,0,0x48780779277846265624341201),(0x57,0x4735,0x34470779482778265624341201)] [] [(0x47,16,16,false,[]),(0x49,16,17,true,[9]),(0x67,16,19,true,[7]),(0x69,0,0,true,[9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1435 lb,d1432 lb,d1435 lb,trivial⟩

private theorem d1103 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x694979482778244656341201 :=
  GapBounds.node lb full 0x694979482778244656341201 0 [(7,0x89796747,0x48780779277846265624341201),(0x17,0x8979674701,0x48780779277846265624341201),(0x34,0x4534,0x69454979482778265624341201),(0x37,0x231301,0x6676949482778265624341201),(0x45,0,0x69454979482778265624341201),(0x57,0x4534231301,0x6676949482778265624341201)] [] [(0x46,16,19,false,[])]
    (by decide +kernel) ⟨d1432 lb,d1432 lb,d1436 lb,d1434 lb,d1436 lb,d1434 lb,trivial⟩

private theorem d1102 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x344979482778244656341201 :=
  GapBounds.node lb full 0x344979482778244656341201 0 [(7,0x79,0x34470779482778265624341201),(0x17,0x7901,0x34470779482778265624341201),(0x57,0x8969574937271701,0x37780779277846265624341201),(0x69,0x4534,0x69454979482778265624341201)] [] [(0x46,16,19,true,[6]),(0x49,3,3,false,[])]
    (by decide +kernel) ⟨d1435 lb,d1435 lb,d1431 lb,d1436 lb,trivial⟩

private theorem d1101 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x470779482778244656341201 :=
  GapBounds.node lb full 0x470779482778244656341201 1 [(0x34,0,0x34470779482778265624341201),(0x45,0x4535,0x34470779482778265624341201),(0x67,0x6747,0x48780779277846265624341201)] [] [(0x46,0,0,false,[4]),(0x49,0,0,false,[]),(0x69,0,0,true,[9]),(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1435 lb,d1435 lb,d1432 lb,trivial⟩

private theorem d1100 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x676949482778244656341201 :=
  GapBounds.node lb full 0x676949482778244656341201 0 [(6,0x89796747,0x48780779277846265624341201),(0x16,0x8979674701,0x48780779277846265624341201),(0x34,0x34,0x67694549482778265624341201),(0x36,0x897967574734241401,0x48780779277846265624341201),(0x45,0,0x67694549482778265624341201),(0x46,0x897967241401,0x48780779277846265624341201),(0x56,0x8979675747241401,0x48780779277846265624341201)] [] []
    (by decide +kernel) ⟨d1432 lb,d1432 lb,d1433 lb,d1432 lb,d1433 lb,d1432 lb,d1432 lb,trivial⟩

private theorem d1099 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x473449482778244656341201 :=
  GapBounds.node lb full 0x473449482778244656341201 0 [(4,0x79,0x34470779482778265624341201),(0x14,0x7901,0x34470779482778265624341201),(0x45,0x8979674737271701,0x37780779277846265624341201),(0x69,0x564634,0x67694549482778265624341201)] [] [(0x46,3,3,false,[4]),(0x49,3,3,false,[]),(0x67,16,19,true,[7]),(0x79,16,23,true,[9])]
    (by decide +kernel) ⟨d1435 lb,d1435 lb,d1431 lb,d1433 lb,trivial⟩

private theorem d1098 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x33559232779896745341201 :=
  GapBounds.node lb full 0x33559232779896745341201 1 [] [(0x57,0x7834241202,0x694549482778265624341201)] [(0x35,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1097 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x698957792778265624341201 :=
  GapBounds.node lb full 0x698957792778265624341201 0 [] [(0x46,0x786845,0x694549482778265624341201),(0x47,0x7845,0x694549482778265624341201),(0x48,0x45,0x694549482778265624341201)] [(0x67,16,19,true,[4]),(0x68,16,19,true,[4]),(0x78,5,6,true,[4])]
    (by decide +kernel) trivial

private theorem d1096 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x498957792778265624341201 :=
  GapBounds.node lb full 0x498957792778265624341201 0 [] [(0x46,0x786845,0x694549482778265624341201)] [(0x47,16,19,true,[6]),(0x48,16,16,false,[]),(0x67,7,7,false,[]),(0x68,16,19,true,[8]),(0x78,5,6,false,[])]
    (by decide +kernel) trivial

private theorem d1095 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x498937792778265624341201 :=
  GapBounds.node lb full 0x498937792778265624341201 0 [] [(0x46,0x786834,0x694549482778265624341201)] [(0x47,16,3,false,[]),(0x48,16,16,false,[]),(0x67,16,19,true,[7]),(0x68,16,19,true,[8]),(0x78,3,4,false,[])]
    (by decide +kernel) trivial

private theorem d1094 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x788907792778265624341201 :=
  GapBounds.node lb full 0x788907792778265624341201 1 [] [(0x68,0x896848372515,0x363906691668785614132301),(0x69,0x6848372515,0x363906691668785614132301)] [(0x17,16,19,true,[4,6]),(0x37,16,19,true,[4,6]),(0x46,7,8,false,[7]),(0x48,7,8,false,[7]),(0x49,7,8,false,[7]),(0x57,16,19,true,[4,6]),(0x67,7,7,false,[6]),(0x89,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1093 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x698907792778265624341201 :=
  GapBounds.node lb full 0x698907792778265624341201 1 [(0x48,0,0x6676949482778265624341201),(0x67,0,0x67698907792778265624341201)] [(0x46,0x786834241202,0x694549482778265624341201),(0x78,0x6848372515,0x363906691668785614132301)] [(0x68,16,19,true,[4])]
    (by decide +kernel) ⟨d1434 lb,d1440 lb,trivial⟩

private theorem d1092 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x498907792778265624341201 :=
  GapBounds.node lb full 0x498907792778265624341201 1 [] [(0x46,0x786834241202,0x694549482778265624341201)] [(0x47,16,23,true,[7]),(0x48,16,16,false,[]),(0x67,16,19,true,[7]),(0x68,0,0,true,[8]),(0x78,7,8,false,[7])]
    (by decide +kernel) trivial

private theorem d1091 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x687807792778265624341201 :=
  GapBounds.node lb full 0x687807792778265624341201 1 [(0x37,0,0x68377807792778265624341201),(0x46,0,0x48780779277846265624341201),(0x49,0x8969,0x48780779277846265624341201),(0x57,0,0x68577807792778265624341201),(0x69,0,0x69687807792778265624341201)] [] [(0x67,16,19,true,[4]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1437 lb,d1432 lb,d1432 lb,d1438 lb,d1439 lb,trivial⟩

private theorem d1090 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x577807792778265624341201 :=
  GapBounds.node lb full 0x577807792778265624341201 1 [(0x46,0x35,0x37780779277846265624341201),(0x47,0x674735,0x37780779277846265624341201),(0x48,0x684835,0x37780779277846265624341201),(0x49,0x694935,0x37780779277846265624341201),(0x68,0,0x68577807792778265624341201)] [] [(0x67,16,19,true,[4,7]),(0x69,0,0,true,[9]),(0x78,5,5,false,[]),(0x79,18,19,true,[4,6]),(0x89,16,17,true,[4,9])]
    (by decide +kernel) ⟨d1431 lb,d1431 lb,d1431 lb,d1431 lb,d1438 lb,trivial⟩

private theorem d1089 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x487807792778265624341201 :=
  GapBounds.node lb full 0x487807792778265624341201 1 [(0x37,0x47,0x34470779482778265624341201),(0x46,0,0x48780779277846265624341201),(0x57,0x684835,0x37780779277846265624341201)] [] [(0x47,16,16,false,[]),(0x49,16,17,true,[9]),(0x67,16,19,true,[7]),(0x69,0,0,true,[9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1435 lb,d1432 lb,d1431 lb,trivial⟩

private theorem d1088 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x377807792778265624341201 :=
  GapBounds.node lb full 0x377807792778265624341201 1 [(0x46,0,0x37780779277846265624341201),(0x48,0x47,0x34470779482778265624341201),(0x49,0x8979,0x34470779482778265624341201),(0x68,0,0x68377807792778265624341201)] [] [(0x67,16,19,true,[4,7]),(0x69,0,0,true,[9]),(0x78,3,3,false,[]),(0x79,18,21,true,[4,6]),(0x89,16,17,true,[4,9])]
    (by decide +kernel) ⟨d1431 lb,d1435 lb,d1435 lb,d1437 lb,trivial⟩

private theorem d1087 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x694979482778265624341201 :=
  GapBounds.node lb full 0x694979482778265624341201 0 [(7,0,0x6676949482778265624341201),(0x17,1,0x6676949482778265624341201),(0x37,0x231301,0x6676949482778265624341201),(0x45,0,0x69454979482778265624341201)] [(0x57,0x45,0x694549482778265624341201)] [(0x46,16,19,false,[])]
    (by decide +kernel) ⟨d1434 lb,d1434 lb,d1434 lb,d1436 lb,trivial⟩

private theorem d1086 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x454979482778265624341201 :=
  GapBounds.node lb full 0x454979482778265624341201 0 [(7,0x8969594535,0x37780779277846265624341201),(0x17,0x896959453501,0x37780779277846265624341201),(0x37,0x897967594737271701,0x37780779277846265624341201),(0x69,0,0x69454979482778265624341201)] [] [(0x56,16,19,true,[6]),(0x59,5,5,false,[])]
    (by decide +kernel) ⟨d1431 lb,d1431 lb,d1431 lb,d1436 lb,trivial⟩

private theorem d1085 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x490779482778265624341201 :=
  GapBounds.node lb full 0x490779482778265624341201 1 [(0x45,0x8969594535,0x37780779277846265624341201),(0x69,0,0x6676949482778265624341201)] [] [(0x46,0,0,true,[6]),(0x47,7,8,false,[4]),(0x67,16,19,true,[7]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1431 lb,d1434 lb,trivial⟩

private theorem d1084 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x470779482778265624341201 :=
  GapBounds.node lb full 0x470779482778265624341201 1 [(0x34,0,0x34470779482778265624341201),(0x45,0x7867574535,0x37780779277846265624341201),(0x67,0x6747,0x48780779277846265624341201)] [] [(0x46,0,0,false,[4]),(0x49,0,0,false,[]),(0x69,0,0,true,[9]),(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1435 lb,d1431 lb,d1432 lb,trivial⟩

private theorem d1083 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x676949482778265624341201 :=
  GapBounds.node lb full 0x676949482778265624341201 0 [(6,0,0x6676949482778265624341201),(0x16,1,0x6676949482778265624341201),(0x36,0x231301,0x6676949482778265624341201),(0x45,0,0x67694549482778265624341201),(0x46,0x564636231301,0x6676949482778265624341201),(0x56,0x5636231301,0x6676949482778265624341201)] [] []
    (by decide +kernel) ⟨d1434 lb,d1434 lb,d1434 lb,d1433 lb,d1434 lb,d1434 lb,trivial⟩

private theorem d1082 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x694549482778265624341201 :=
  GapBounds.node lb full 0x694549482778265624341201 0 [(0x67,0,0x67694549482778265624341201)] [] [(0x56,5,9,false,[5]),(0x57,5,7,false,[5])]
    (by decide +kernel) ⟨d1433 lb,trivial⟩

private theorem d1081 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x498979277846265624341201 :=
  GapBounds.node lb full 0x498979277846265624341201 0 [] [(7,0x786834241202,0x694549482778265624341201),(0x17,0x7868342412,0x694549482778265624341201),(0x37,0x786834,0x694549482778265624341201),(0x57,0x786845,0x694549482778265624341201)] [(0x48,16,19,false,[])]
    (by decide +kernel) trivial

private theorem d1080 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x890779277846265624341201 :=
  GapBounds.node lb full 0x890779277846265624341201 1 [] [(0x49,0x786834241202,0x694549482778265624341201)] [(0x47,16,19,true,[7]),(0x48,0,0,true,[8]),(0x78,7,8,false,[7]),(0x79,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1079 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x780779277846265624341201 :=
  GapBounds.node lb full 0x780779277846265624341201 1 [(0x37,0,0x37780779277846265624341201),(0x48,0,0x48780779277846265624341201),(0x57,0x35,0x37780779277846265624341201)] [] [(0x47,0,0,false,[4]),(0x49,0,0,true,[9]),(0x79,0,0,false,[]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1431 lb,d1432 lb,d1431 lb,trivial⟩

private theorem d1078 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x493435380558576745231201 :=
  GapBounds.node lb full 0x493435380558576745231201 1 [] [] [(0x14,16,22,true,[7]),(0x24,16,22,true,[7]),(0x46,16,22,true,[7]),(0x57,16,17,true,[7]),(0x59,16,17,true,[9]),(0x79,16,20,true,[9])]
    (by decide +kernel) trivial

theorem d1077 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x113398937576745132301 :=
  GapBounds.node lb full 0x113398937576745132301 1 [(0x35,0,0x353989370115576745132301)] [] [(0x13,0,0,false,[]),(0x15,0,0,false,[1]),(0x19,0,0,false,[]),(0x39,0,0,false,[]),(0x59,0,0,true,[9])]
    (by decide +kernel) ⟨d1425 lb,trivial⟩

theorem d1076 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1559138937576745132301 :=
  GapBounds.node lb full 0x1559138937576745132301 0 [] [(0x39,0x12,0x5949894726672524341201)] [(0x35,16,18,true,[5]),(0x59,0,1,false,[0])]
    (by decide +kernel) trivial

theorem d1075 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x559138937576745132301 :=
  GapBounds.node lb full 0x559138937576745132301 1 [(0x18,0,0x55918138937576745132301)] [(0x39,0x786756341402,0x6949482778265624341201)] [(0x15,0,0,false,[1]),(0x19,0,1,false,[1]),(0x35,16,18,true,[5]),(0x59,0,0,false,[])]
    (by decide +kernel) ⟨d1430 lb,trivial⟩

theorem d1074 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5918138937576745132301 :=
  GapBounds.node lb full 0x5918138937576745132301 0 [(5,0,0x55918138937576745132301),(0x25,0x1202,0x55918138937576745132301)] [(0x39,0x7845251203,0x6949482778244656341201)] [(0x35,16,20,true,[5]),(0x38,8,8,false,[]),(0x58,8,8,false,[5]),(0x89,0,1,false,[0])]
    (by decide +kernel) ⟨d1430 lb,d1430 lb,trivial⟩

theorem d1073 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5818138937576745132301 :=
  GapBounds.node lb full 0x5818138937576745132301 0 [(5,0x79584737261301,0x343739177989674514132301),(0x25,0x79675846372306,0x343739177989674514132301),(0x38,0x8967573412,0x498979277846265624341201),(0x45,0x79685647372806,0x343739177989674514132301),(0x56,0x8979685746372806,0x343739177989674514132301)] [] [(0x35,8,8,false,[]),(0x39,16,18,true,[9]),(0x59,8,8,false,[5]),(0x89,20,22,true,[9])]
    (by decide +kernel) ⟨d1207 lb,d1207 lb,d1081 lb,d1207 lb,d1207 lb,trivial⟩

theorem d1072 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3915598917576745132301 :=
  GapBounds.node lb full 0x3915598917576745132301 0 [(0x35,0,0x353915598917576745132301)] [] [(0x37,8,8,false,[8])]
    (by decide +kernel) ⟨d1429 lb,trivial⟩

theorem d1071 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3905598917576745132301 :=
  GapBounds.node lb full 0x3905598917576745132301 1 [(0x35,0,0x353905598917576745132301)] [] [(0x13,0,1,false,[1]),(0x15,0,0,false,[1]),(0x18,8,8,true,[7]),(0x37,8,8,false,[8])]
    (by decide +kernel) ⟨d1428 lb,trivial⟩

theorem d1070 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3559893715576745132301 :=
  GapBounds.node lb full 0x3559893715576745132301 0 [(1,0,0x355989370115576745132301),(3,0x2313,0x355989370115576745132301),(0x12,1,0x355989370115576745132301),(0x13,1,0x355989370115576745132301),(0x14,1,0x355989370115576745132301),(0x16,1,0x355989370115576745132301),(0x18,1,0x355989370115576745132301),(0x23,0x231301,0x355989370115576745132301),(0x34,0x1301,0x355989370115576745132301),(0x36,0x1301,0x355989370115576745132301),(0x38,0x1301,0x355989370115576745132301),(0x59,0,0x593539893715576745132301)] [] []
    (by decide +kernel) ⟨d1426 lb,d1426 lb,d1426 lb,d1426 lb,d1426 lb,d1426 lb,d1426 lb,d1426 lb,d1426 lb,d1426 lb,d1426 lb,d1427 lb,trivial⟩

theorem d1069 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3539893715576745132301 :=
  GapBounds.node lb full 0x3539893715576745132301 0 [(1,0,0x353989370115576745132301),(3,0x2313,0x353989370115576745132301),(0x12,1,0x353989370115576745132301),(0x13,1,0x353989370115576745132301),(0x14,1,0x353989370115576745132301),(0x16,1,0x353989370115576745132301),(0x18,1,0x353989370115576745132301),(0x23,0x231301,0x353989370115576745132301),(0x34,0x1301,0x353989370115576745132301),(0x36,0x1301,0x353989370115576745132301),(0x38,0x1301,0x353989370115576745132301),(0x59,0,0x593539893715576745132301)] [] []
    (by decide +kernel) ⟨d1425 lb,d1425 lb,d1425 lb,d1425 lb,d1425 lb,d1425 lb,d1425 lb,d1425 lb,d1425 lb,d1425 lb,d1425 lb,d1427 lb,trivial⟩

theorem d1068 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8959383715576745132301 :=
  GapBounds.node lb full 0x8959383715576745132301 0 [(0x35,0x78685745231201,0x798924270447264656341201)] [(1,0x78341202,0x6949482778265624341201),(0x12,0x783412,0x6949482778265624341201),(0x13,0x783412,0x6949482778265624341201),(0x14,0x783412,0x6949482778265624341201),(0x15,0x783412,0x6949482778265624341201),(0x16,0x783412,0x6949482778265624341201)] []
    (by decide +kernel) ⟨d1116 lb,trivial⟩

theorem d1067 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3559383715576745132301 :=
  GapBounds.node lb full 0x3559383715576745132301 0 [(1,0x8978675901,0x344635386878155614132301),(0x12,0x89786759,0x344635386878155614132301),(0x14,0x89786759,0x344635386878155614132301),(0x15,0x89786759,0x344635386878155614132301),(0x16,0x89786759,0x344635386878155614132301),(0x89,0x78685745231201,0x798924270447264656341201)] [] [(0x58,9,9,false,[]),(0x59,8,8,false,[])]
    (by decide +kernel) ⟨d1366 lb,d1366 lb,d1366 lb,d1366 lb,d1366 lb,d1116 lb,trivial⟩

theorem d1066 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8938353715576745132301 :=
  GapBounds.node lb full 0x8938353715576745132301 0 [(1,0,0x893835370115576745132301),(0x12,1,0x893835370115576745132301),(0x14,1,0x893835370115576745132301),(0x16,1,0x893835370115576745132301)] [] [(3,8,8,true,[5]),(0x13,8,8,true,[5]),(0x18,9,9,true,[5]),(0x23,8,8,true,[5]),(0x34,8,8,true,[5]),(0x36,8,8,true,[5]),(0x38,8,8,true,[5]),(0x59,8,8,false,[3])]
    (by decide +kernel) ⟨d1424 lb,d1424 lb,d1424 lb,d1424 lb,trivial⟩

theorem d1065 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5989370115576745132301 :=
  GapBounds.node lb full 0x5989370115576745132301 1 [(0x35,0,0x355989370115576745132301)] [(0x39,0x1202,0x5949894726672524341201)] [(0x13,0,0,false,[]),(0x15,0,0,false,[1]),(0x19,0,0,false,[])]
    (by decide +kernel) ⟨d1426 lb,trivial⟩

theorem d1064 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3989370115576745132301 :=
  GapBounds.node lb full 0x3989370115576745132301 1 [(0x35,0,0x353989370115576745132301)] [(0x59,0x1202,0x5949894726672524341201)] [(0x13,0,0,false,[1]),(0x15,0,0,false,[]),(0x19,0,0,false,[])]
    (by decide +kernel) ⟨d1425 lb,trivial⟩

theorem d1063 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8935370115576745132301 :=
  GapBounds.node lb full 0x8935370115576745132301 1 [(0x39,0,0x893835370115576745132301)] [] [(0x13,0,0,false,[]),(0x15,0,0,false,[]),(0x19,0,0,false,[1]),(0x38,8,8,true,[5]),(0x59,8,8,false,[8])]
    (by decide +kernel) ⟨d1424 lb,trivial⟩

theorem d1062 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3835370115576745132301 :=
  GapBounds.node lb full 0x3835370115576745132301 1 [(0x89,0,0x893835370115576745132301)] [] [(0x13,8,8,true,[5]),(0x15,0,0,false,[]),(0x18,0,0,false,[]),(0x19,0,0,false,[1]),(0x23,8,8,true,[5]),(0x34,8,8,true,[5]),(0x36,8,8,true,[5]),(0x39,8,8,true,[5]),(0x58,8,8,false,[3]),(0x59,8,8,false,[3])]
    (by decide +kernel) ⟨d1424 lb,trivial⟩

theorem d1061 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7939891417673545132301 :=
  GapBounds.node lb full 0x7939891417673545132301 0 [(0x47,0,0x477939891417673545132301)] [] [(0x34,4,4,false,[3]),(0x36,6,6,true,[5]),(0x37,16,18,true,[5]),(0x57,6,6,false,[6])]
    (by decide +kernel) ⟨d1423 lb,trivial⟩

theorem d1060 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989481417673545132301 :=
  GapBounds.node lb full 0x7989481417673545132301 0 [(0x37,0,0x377989481417673545132301)] [] [(4,8,8,true,[5]),(0x24,8,8,true,[5]),(0x46,6,6,true,[5]),(0x57,6,6,false,[6])]
    (by decide +kernel) ⟨d1422 lb,trivial⟩

theorem d1059 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7838481417673545132301 :=
  GapBounds.node lb full 0x7838481417673545132301 0 [(0x79,0,0x797838481417673545132301)] [] [(4,8,8,true,[5]),(0x24,8,8,true,[5]),(0x36,6,6,true,[5]),(0x37,16,18,true,[5]),(0x39,4,5,false,[3]),(0x46,6,6,true,[5]),(0x57,6,6,false,[6]),(0x59,6,6,false,[6])]
    (by decide +kernel) ⟨d1421 lb,trivial⟩

theorem d1058 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6968141878363545132301 :=
  GapBounds.node lb full 0x6968141878363545132301 0 [(0x49,0,0x696849141878363545132301)] [] [(6,9,9,true,[5]),(0x26,9,9,true,[5]),(0x36,6,6,true,[5]),(0x37,6,6,true,[5]),(0x46,9,9,true,[5]),(0x59,6,6,false,[3])]
    (by decide +kernel) ⟨d1420 lb,trivial⟩

theorem d1057 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6849141878363545132301 :=
  GapBounds.node lb full 0x6849141878363545132301 0 [(0x69,0,0x696849141878363545132301)] [] [(4,9,9,true,[5]),(0x24,9,9,true,[5]),(0x34,6,6,true,[5]),(0x37,6,6,true,[5]),(0x46,9,9,true,[5]),(0x47,7,7,true,[5]),(0x56,6,6,false,[3]),(0x59,6,6,false,[3])]
    (by decide +kernel) ⟨d1420 lb,trivial⟩

theorem d1056 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4989791778165634132301 :=
  GapBounds.node lb full 0x4989791778165634132301 0 [(7,0x6758463728,0x697989044746155614132301),(0x27,0x67584637281808,0x697989044746155614132301),(0x37,0x7867564538281606,0x33559232779896745341201),(0x46,0x12,0x498979277846265624341201),(0x57,0,0x498957791778165634132301)] [] [(0x48,16,16,false,[]),(0x68,16,18,true,[8])]
    (by decide +kernel) ⟨d1274 lb,d1274 lb,d1098 lb,d1081 lb,d1419 lb,trivial⟩

theorem d1055 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8957791778165634132301 :=
  GapBounds.node lb full 0x8957791778165634132301 0 [(0x46,0x57271202,0x890779177846165634132301),(0x47,0x675745271202,0x890779177846165634132301),(0x48,0,0x574979481778165634132301),(0x49,0,0x498957791778165634132301),(0x69,0x12,0x698957792778265624341201)] [] [(0x67,7,7,false,[]),(0x68,16,18,true,[4,8]),(0x78,5,6,true,[4]),(0x79,5,5,false,[])]
    (by decide +kernel) ⟨d1412 lb,d1412 lb,d1414 lb,d1419 lb,d1097 lb,trivial⟩

theorem d1054 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8937791778165634132301 :=
  GapBounds.node lb full 0x8937791778165634132301 0 [(0x46,0x37271202,0x890779177846165634132301),(0x48,0x7967574534271404,0x685878044546155614132301),(0x49,0x7867564538281606,0x33559232779896745341201),(0x69,0x2301,0x698907792778265624341201),(0x78,0x2301,0x788907792778265624341201)] [] [(0x67,16,18,true,[4,7]),(0x68,4,4,true,[8]),(0x79,4,4,false,[])]
    (by decide +kernel) ⟨d1412 lb,d1237 lb,d1098 lb,d1093 lb,d1094 lb,trivial⟩

theorem d1053 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7837791778165634132301 :=
  GapBounds.node lb full 0x7837791778165634132301 0 [(0x46,0,0x467837791778165634132301),(0x48,0,0x487837791778165634132301),(0x49,0x8969574934271404,0x685878044546155614132301),(0x57,0,0x577837791778165634132301),(0x68,0,0x687837791778165634132301)] [] [(0x67,16,18,true,[4,7]),(0x69,4,4,true,[9]),(0x79,4,4,false,[]),(0x89,16,20,true,[4,9])]
    (by decide +kernel) ⟨d1415 lb,d1416 lb,d1237 lb,d1417 lb,d1418 lb,trivial⟩

theorem d1052 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8907791778165634132301 :=
  GapBounds.node lb full 0x8907791778165634132301 2 [(0x46,0,0x890779177846165634132301),(0x48,0x69453924,0x685878044546155614132301),(0x49,0x6758463728,0x697989044746155614132301),(0x69,0x12,0x698907792778265624341201)] [] [(0x67,16,18,true,[4,7]),(0x68,16,18,true,[4,8]),(0x78,0,1,false,[]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1412 lb,d1237 lb,d1274 lb,d1093 lb,trivial⟩

theorem d1051 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4979481778165634132301 :=
  GapBounds.node lb full 0x4979481778165634132301 0 [(7,0x69453924,0x685878044546155614132301),(0x27,0x694539241404,0x685878044546155614132301),(0x37,0x7967574534271404,0x685878044546155614132301),(0x45,0,0x454979481778165634132301),(0x57,0,0x574979481778165634132301),(0x69,0x12,0x694979482778265624341201)] [] [(0x46,16,18,true,[6])]
    (by decide +kernel) ⟨d1237 lb,d1237 lb,d1237 lb,d1413 lb,d1414 lb,d1087 lb,trivial⟩

theorem d1050 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x779481778165634132301 :=
  GapBounds.node lb full 0x779481778165634132301 2 [(0x47,0x785646,0x683767450557155614132301),(0x49,0x69453924,0x685878044546155614132301)] [] [(0x46,9,9,true,[6]),(0x67,16,18,true,[7]),(0x69,16,18,true,[9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1282 lb,d1237 lb,trivial⟩

theorem d1049 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4549481778165634132301 :=
  GapBounds.node lb full 0x4549481778165634132301 0 [(0x69,0x12,0x694549482778265624341201)] [] [(0x56,9,9,false,[]),(0x57,5,7,false,[5]),(0x59,5,5,false,[]),(0x67,7,7,false,[]),(0x79,5,6,false,[])]
    (by decide +kernel) ⟨d1082 lb,trivial⟩

theorem d1048 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8979177846165634132301 :=
  GapBounds.node lb full 0x8979177846165634132301 0 [(7,0,0x890779177846165634132301),(0x27,0x1202,0x890779177846165634132301),(0x37,0x37271202,0x890779177846165634132301),(0x49,0x12,0x498979277846265624341201),(0x57,0x57271202,0x890779177846165634132301)] [] [(0x48,16,18,true,[8])]
    (by decide +kernel) ⟨d1412 lb,d1412 lb,d1412 lb,d1081 lb,d1412 lb,trivial⟩

theorem d1047 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x779177846165634132301 :=
  GapBounds.node lb full 0x779177846165634132301 2 [(0x89,0,0x890779177846165634132301)] [] [(0x47,0,1,false,[4]),(0x48,9,9,true,[8]),(0x49,16,18,true,[9]),(0x78,0,1,false,[]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1412 lb,trivial⟩

theorem d1046 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1639494868785614132301 :=
  GapBounds.node lb full 0x1639494868785614132301 0 [(4,0,0x163904494868785614132301),(0x24,0x1202,0x163904494868785614132301),(0x36,0,0x361639494868785614132301)] [] [(0x69,5,5,false,[5])]
    (by decide +kernel) ⟨d1409 lb,d1409 lb,d1411 lb,trivial⟩

theorem d1045 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3914494868785614132301 :=
  GapBounds.node lb full 0x3914494868785614132301 0 [] [] [(0x34,4,4,false,[]),(0x36,16,18,true,[9]),(0x46,4,4,false,[4]),(0x69,5,5,false,[5])]
    (by decide +kernel) trivial

theorem d1044 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3904494868785614132301 :=
  GapBounds.node lb full 0x3904494868785614132301 1 [(0x16,0,0x163904494868785614132301),(0x46,0,0x463904494868785614132301)] [] [(0x15,5,5,true,[9]),(0x17,7,7,true,[9]),(0x34,0,18,true,[9]),(0x36,16,18,true,[9]),(0x69,5,5,false,[5])]
    (by decide +kernel) ⟨d1409 lb,d1410 lb,trivial⟩

theorem d1043 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3449693868785614132301 :=
  GapBounds.node lb full 0x3449693868785614132301 0 [(3,0,0x33449693868785614132301),(0x23,2,0x33449693868785614132301),(0x35,0x2302,0x33449693868785614132301),(0x37,0x2302,0x33449693868785614132301)] [] [(6,16,18,true,[9]),(0x13,21,23,true,[9]),(0x15,21,23,true,[9]),(0x16,16,18,true,[9]),(0x17,21,23,true,[9]),(0x26,16,18,true,[9]),(0x36,16,18,true,[9]),(0x49,16,18,false,[6])]
    (by decide +kernel) ⟨d1408 lb,d1408 lb,d1408 lb,d1408 lb,trivial⟩

theorem d1042 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3616693868785614132301 :=
  GapBounds.node lb full 0x3616693868785614132301 0 [(3,0x56231301,0x366935386878155614132301),(0x23,0x5623,0x366935386878155614132301),(0x35,0x56,0x366935386878155614132301),(0x37,0x56,0x366935386878155614132301)] [] [(0x34,4,4,false,[3]),(0x39,4,4,false,[]),(0x46,16,18,true,[6]),(0x49,16,18,true,[9]),(0x69,16,21,true,[9])]
    (by decide +kernel) ⟨d1368 lb,d1368 lb,d1368 lb,d1368 lb,trivial⟩

theorem d1041 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4613393868785614132301 :=
  GapBounds.node lb full 0x4613393868785614132301 0 [(4,0x8978675737281301,0x343639798916674514132301),(0x24,0x896858372308,0x343639798916674514132301),(0x34,0x5949,0x344635386878155614132301)] [(0x69,0x89796735231202,0x7848270447264656341201)] [(0x36,9,9,false,[]),(0x39,4,4,false,[]),(0x49,4,4,false,[])]
    (by decide +kernel) ⟨d1206 lb,d1206 lb,d1366 lb,trivial⟩

theorem d1040 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3913363868785614132301 :=
  GapBounds.node lb full 0x3913363868785614132301 0 [(3,0x8978675645231301,0x343739177989674514132301),(0x23,0x897867564523,0x343739177989674514132301),(0x35,0x8978675645,0x343739177989674514132301),(0x37,0x8978675645,0x343739177989674514132301),(0x46,0x897857452301,0x798924270447264656341201)] [] [(0x49,16,18,true,[9]),(0x69,16,21,true,[9])]
    (by decide +kernel) ⟨d1207 lb,d1207 lb,d1207 lb,d1207 lb,d1116 lb,trivial⟩

theorem d1039 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3439691668785614132301 :=
  GapBounds.node lb full 0x3439691668785614132301 0 [(6,0x78675848342414,0x472829794804474656341201),(0x26,0x78675848342401,0x472829794804474656341201),(0x35,0x89795946271505,0x377968784804474656341201),(0x37,0x897946271505,0x377968784804474656341201),(0x48,0,0x483439691668785614132301)] [] [(0x38,21,23,true,[8])]
    (by decide +kernel) ⟨d1170 lb,d1170 lb,d1169 lb,d1169 lb,d1407 lb,trivial⟩

theorem d1038 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3906691668785614132301 :=
  GapBounds.node lb full 0x3906691668785614132301 2 [(0x34,0x78675848342414,0x472829794804474656341201),(0x36,0,0x363906691668785614132301),(0x46,0x897967593912,0x470779482778244656341201),(0x48,0x341402,0x694549482778265624341201)] [] [(0x38,0,0,true,[8]),(0x68,0,1,false,[])]
    (by decide +kernel) ⟨d1170 lb,d1406 lb,d1101 lb,d1082 lb,trivial⟩

theorem d1037 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x669381668785614132301 :=
  GapBounds.node lb full 0x669381668785614132301 2 [(0x36,0,0x360669381668785614132301),(0x46,0x8978675646281401,0x398967466816674514132301)] [(0x34,0x8967483725,0x3906691668785614132301)] [(0x39,0,0,true,[9]),(0x49,21,23,true,[9]),(0x69,0,0,false,[])]
    (by decide +kernel) ⟨d1405 lb,d1191 lb,trivial⟩

theorem d1036 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4639381668785614132301 :=
  GapBounds.node lb full 0x4639381668785614132301 0 [(0x34,0x5949,0x344635386878155614132301)] [(0x69,0x453412,0x6949482778265624341201)] [(0x49,4,4,false,[])]
    (by decide +kernel) ⟨d1366 lb,trivial⟩

theorem d1035 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3936381668785614132301 :=
  GapBounds.node lb full 0x3936381668785614132301 0 [(3,0x8978675645231301,0x343739177989674514132301),(0x23,0x897867564523,0x343739177989674514132301),(0x34,0x8978675645,0x343739177989674514132301),(0x35,0x8978675645,0x343739177989674514132301),(0x37,0x8978675645,0x343739177989674514132301),(0x46,0x897857452301,0x798924270447264656341201),(0x49,0,0x493936381668785614132301)] [] [(0x69,9,9,false,[3])]
    (by decide +kernel) ⟨d1207 lb,d1207 lb,d1207 lb,d1207 lb,d1207 lb,d1116 lb,d1404 lb,trivial⟩

theorem d1034 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3436381668785614132301 :=
  GapBounds.node lb full 0x3436381668785614132301 0 [(3,0x8978675645231301,0x343739177989674514132301),(0x23,0x897867564523,0x343739177989674514132301),(0x35,0x8978675645,0x343739177989674514132301),(0x37,0x8978675645,0x343739177989674514132301),(0x39,0x8978675645,0x343739177989674514132301),(0x46,0x892301,0x798924270447264656341201)] [] [(0x49,16,18,true,[9]),(0x69,16,21,true,[9])]
    (by decide +kernel) ⟨d1207 lb,d1207 lb,d1207 lb,d1207 lb,d1207 lb,d1116 lb,trivial⟩

theorem d1033 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4906696878465614132301 :=
  GapBounds.node lb full 0x4906696878465614132301 1 [(0x24,0,0x244906696878465614132301)] [] [(0x14,21,23,true,[9]),(0x15,21,23,true,[9]),(0x17,21,23,true,[9]),(0x34,4,4,false,[1]),(0x36,9,9,false,[]),(0x39,21,23,false,[1]),(0x46,4,4,false,[1,4]),(0x69,0,0,false,[])]
    (by decide +kernel) ⟨d1403 lb,trivial⟩

theorem d1032 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3917798947465614132301 :=
  GapBounds.node lb full 0x3917798947465614132301 0 [(4,0x675648352612,0x33559232779896745341201),(0x24,0x675648351606,0x33559232779896745341201),(0x37,0,0x373917798947465614132301),(0x48,0x67564835281606,0x33559232779896745341201)] [(0x36,0x897957231202,0x7848270447264656341201)] [(0x67,7,7,false,[4])]
    (by decide +kernel) ⟨d1098 lb,d1098 lb,d1402 lb,d1098 lb,trivial⟩

theorem d1031 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3767698947465614132301 :=
  GapBounds.node lb full 0x3767698947465614132301 0 [(4,0x78685747342814,0x798949044827264656341201),(6,0x89796957,0x387848044736465614132301),(0x14,0x68584535251303,0x276769894804474656341201),(0x15,0x7856251303,0x682829794804474656341201),(0x18,0x7856251303,0x682829794804474656341201),(0x24,0x7868574734281408,0x798949044827264656341201),(0x26,0x8979695702,0x387848044736465614132301),(0x48,0x784636,0x693539387847465614132301)] [(0x16,0x89796957231202,0x7848270447264656341201)] [(0x36,16,18,false,[])]
    (by decide +kernel) ⟨d1111 lb,d1376 lb,d1174 lb,d1171 lb,d1171 lb,d1111 lb,d1376 lb,d1399 lb,trivial⟩

theorem d1030 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7879488947465614132301 :=
  GapBounds.node lb full 0x7879488947465614132301 0 [(0x15,0,0x787948894746155614132301),(0x18,0x6857,0x566945494878155614132301),(0x38,0,0x387879488947465614132301),(0x39,0,0x397879488947465614132301)] [] [(7,16,18,true,[3,6]),(0x17,16,18,true,[3,6]),(0x27,16,18,true,[3,6]),(0x36,7,8,false,[7]),(0x37,7,7,false,[3]),(0x57,16,18,true,[3,6]),(0x67,7,7,false,[]),(0x68,7,8,false,[7]),(0x69,7,8,false,[7])]
    (by decide +kernel) ⟨d1280 lb,d1364 lb,d1400 lb,d1401 lb,trivial⟩

theorem d1029 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6979488947465614132301 :=
  GapBounds.node lb full 0x6979488947465614132301 0 [(0x15,0x2313,0x377869794889474656341201),(0x17,0x2313,0x377869794889474656341201),(0x18,0x2313,0x377869794889474656341201)] [(0x36,0x89795739271401,0x7848270447264656341201)] [(0x37,16,18,true,[7]),(0x38,16,18,true,[8]),(0x67,7,7,false,[]),(0x68,8,8,false,[]),(0x78,7,8,false,[7])]
    (by decide +kernel) ⟨d1175 lb,d1175 lb,d1175 lb,trivial⟩

theorem d1028 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6769488947465614132301 :=
  GapBounds.node lb full 0x6769488947465614132301 0 [(6,0x89685949392714,0x794934480447264656341201),(0x15,0x785636251303,0x472829794804474656341201),(0x16,0x89796857392807,0x794889473646155614132301),(0x18,0x785636251303,0x472829794804474656341201),(0x26,0x8968594939271407,0x794934480447264656341201),(0x37,0x784636,0x693539387847465614132301)] [] [(0x36,16,18,true,[6]),(0x38,16,18,true,[8]),(0x68,7,8,false,[6]),(0x78,8,8,false,[])]
    (by decide +kernel) ⟨d1135 lb,d1170 lb,d1217 lb,d1170 lb,d1135 lb,d1399 lb,trivial⟩

theorem d1027 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6939387847465614132301 :=
  GapBounds.node lb full 0x6939387847465614132301 0 [(4,0,0x693938780447465614132301),(0x13,0x685835251303,0x798949044827264656341201),(0x15,0x685835251303,0x798949044827264656341201),(0x17,0x685835251303,0x798949044827264656341201),(0x24,2,0x693938780447465614132301),(0x35,0,0x693539387847465614132301)] [(0x14,0x3412,0x6949482778244656341201),(0x34,0x8969574734271401,0x7848270447264656341201)] []
    (by decide +kernel) ⟨d1398 lb,d1111 lb,d1111 lb,d1111 lb,d1398 lb,d1399 lb,trivial⟩

theorem d1026 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3539387847465614132301 :=
  GapBounds.node lb full 0x3539387847465614132301 0 [(4,0,0x353938780447465614132301),(0x14,0x8967584638281606,0x33559232779896745341201),(0x15,0x8978695835251303,0x288949044827264656341201),(0x17,0x796857,0x373536464878155614132301),(0x24,2,0x353938780447465614132301),(0x69,0,0x693539387847465614132301)] [] [(0x56,9,9,false,[]),(0x59,5,5,false,[])]
    (by decide +kernel) ⟨d1397 lb,d1098 lb,d1110 lb,d1360 lb,d1397 lb,d1399 lb,trivial⟩

theorem d1025 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1339387847465614132301 :=
  GapBounds.node lb full 0x1339387847465614132301 0 [(4,0,0x133938780447465614132301),(0x24,0x1202,0x133938780447465614132301),(0x34,0x897867564838281606,0x33559232779896745341201),(0x35,0x8978695835251303,0x288949044827264656341201),(0x69,0x685835251303,0x798949044827264656341201)] [] [(0x36,9,9,false,[]),(0x39,4,4,false,[])]
    (by decide +kernel) ⟨d1396 lb,d1396 lb,d1098 lb,d1110 lb,d1111 lb,trivial⟩

theorem d1024 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6979891447465614132301 :=
  GapBounds.node lb full 0x6979891447465614132301 0 [(0x48,0x2313,0x377869794889474656341201)] [(0x36,0x685612,0x6949482778265624341201)] [(0x34,4,4,false,[]),(0x37,16,18,true,[7]),(0x46,4,4,false,[]),(0x47,4,4,false,[4]),(0x67,7,7,false,[])]
    (by decide +kernel) ⟨d1175 lb,trivial⟩

theorem d1023 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3979891447465614132301 :=
  GapBounds.node lb full 0x3979891447465614132301 0 [(0x48,0x7867564835281606,0x33559232779896745341201)] [(0x36,0x685612,0x6949482778265624341201)] [(0x34,4,4,false,[]),(0x37,16,18,true,[6]),(0x47,4,4,false,[4]),(0x67,7,7,false,[])]
    (by decide +kernel) ⟨d1098 lb,trivial⟩

theorem d1022 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6769891447465614132301 :=
  GapBounds.node lb full 0x6769891447465614132301 0 [(6,0x7869573827,0x781448044736465614132301),(0x26,0x78695738271707,0x781448044736465614132301),(0x37,0x68584535251303,0x276769894804474656341201),(0x48,0x785636251303,0x472829794804474656341201)] [] [(0x34,4,4,false,[]),(0x36,16,18,true,[6]),(0x46,4,4,false,[4]),(0x47,4,4,false,[])]
    (by decide +kernel) ⟨d1375 lb,d1375 lb,d1174 lb,d1170 lb,trivial⟩

theorem d1021 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6979890447465614132301 :=
  GapBounds.node lb full 0x6979890447465614132301 1 [(0x15,0,0x697989044746155614132301),(0x17,0,0x697989044746155614132301),(0x18,0,0x697989044746155614132301)] [(0x36,0x895949372414,0x7848270447264656341201)] [(0x34,4,4,false,[1]),(0x37,16,18,true,[7]),(0x46,0,0,false,[]),(0x47,7,7,false,[4]),(0x67,7,7,false,[])]
    (by decide +kernel) ⟨d1274 lb,d1274 lb,d1274 lb,trivial⟩

theorem d1020 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3979890447465614132301 :=
  GapBounds.node lb full 0x3979890447465614132301 1 [(0x15,0,0x397989044746155614132301),(0x17,0x675648352612,0x33559232779896745341201)] [(0x18,0x896857352513,0x7834480447264656341201),(0x36,0x895949372414,0x7848270447264656341201)] [(0x34,16,24,true,[4]),(0x37,16,18,true,[6]),(0x46,0,0,false,[]),(0x47,7,7,false,[4]),(0x67,7,7,false,[])]
    (by decide +kernel) ⟨d1273 lb,d1098 lb,trivial⟩

theorem d1019 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1779890447465614132301 :=
  GapBounds.node lb full 0x1779890447465614132301 2 [(0x36,0x6958473625,0x697989044746155614132301),(0x39,0x675648352612,0x33559232779896745341201),(0x69,0,0x697989044746155614132301)] [(0x47,0x89792313,0x7849344804474656341201)] [(0x34,4,4,false,[]),(0x37,16,18,true,[6,7]),(0x46,0,0,false,[]),(0x49,0,0,false,[]),(0x67,7,7,false,[]),(0x79,4,4,false,[])]
    (by decide +kernel) ⟨d1274 lb,d1098 lb,d1274 lb,trivial⟩

theorem d1018 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6769890447465614132301 :=
  GapBounds.node lb full 0x6769890447465614132301 1 [(0x15,0x89796857473713,0x893449044827264656341201),(0x16,0x89794539261401,0x694549384878155614132301),(0x18,0x89796857473713,0x893449044827264656341201),(0x26,0x8979695745362414,0x380558784546155614132301),(0x37,0x78685747342814,0x798949044827264656341201)] [] [(0x34,4,4,false,[1]),(0x36,16,18,true,[6]),(0x46,4,4,false,[1,4]),(0x47,0,0,false,[])]
    (by decide +kernel) ⟨d1109 lb,d1355 lb,d1109 lb,d1245 lb,d1111 lb,trivial⟩

theorem d1017 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4669890447465614132301 :=
  GapBounds.node lb full 0x4669890447465614132301 1 [(0x14,0x89792313,0x377968784804474656341201),(0x15,0x8979,0x460449486878155614132301),(0x18,0x8979,0x460449486878155614132301),(0x24,0x796758382414,0x122728480447264656341201),(0x36,0x6846241501,0x395958786816674514132301),(0x45,0x8978675949392714,0x794934480447264656341201),(0x48,0x8978675949392714,0x794934480447264656341201),(0x67,0x89786739231501,0x395936464878155614132301)] [] [(0x34,0,0,false,[3]),(0x37,16,18,true,[7]),(0x47,0,0,false,[])]
    (by decide +kernel) ⟨d1169 lb,d1372 lb,d1372 lb,d1122 lb,d1204 lb,d1135 lb,d1135 lb,d1361 lb,trivial⟩

theorem d1016 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3938780447465614132301 :=
  GapBounds.node lb full 0x3938780447465614132301 1 [(0x13,0,0x133938780447465614132301),(0x15,0x5646,0x393878066816674514132301),(0x17,0x796757473524,0x685878044546155614132301),(0x35,0,0x353938780447465614132301),(0x69,0,0x693938780447465614132301)] [] [(0x46,0,0,false,[]),(0x49,16,23,true,[9])]
    (by decide +kernel) ⟨d1396 lb,d1184 lb,d1237 lb,d1397 lb,d1398 lb,trivial⟩

theorem d1015 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3438780447465614132301 :=
  GapBounds.node lb full 0x3438780447465614132301 1 [(0x13,0x3424,0x385878044546155614132301),(0x15,0x6857352513,0x782434480447264656341201),(0x17,0x57463427,0x680558784546155614132301),(0x23,0x685745352414,0x55878453646155614132301),(0x35,0x34,0x387845480447465614132301),(0x46,0x34,0x387848044736465614132301)] [] [(0x36,0,0,false,[]),(0x39,0,0,false,[3]),(0x49,16,23,true,[9]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1235 lb,d1130 lb,d1247 lb,d1211 lb,d1387 lb,d1376 lb,trivial⟩

theorem d1014 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6989480447465614132301 :=
  GapBounds.node lb full 0x6989480447465614132301 1 [(0x14,0,0x698914480447465614132301),(0x15,0x7856362513,0x297949344804474656341201),(0x18,0x7856362513,0x297949344804474656341201),(0x24,0x796758382414,0x122728480447264656341201),(0x36,0x8979,0x387848044736465614132301),(0x45,0x8979,0x687845480447465614132301),(0x67,0,0x676989480447465614132301)] [] [(0x37,16,17,true,[7])]
    (by decide +kernel) ⟨d1380 lb,d1159 lb,d1159 lb,d1122 lb,d1376 lb,d1389 lb,d1395 lb,trivial⟩

theorem d1013 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3989480447465614132301 :=
  GapBounds.node lb full 0x3989480447465614132301 1 [(0x14,0x897924,0x385878044546155614132301),(0x15,0x7856362513,0x697949344804474656341201),(0x18,0x786758453728,0x66749798957155614132301),(0x24,0x89796857452414,0x55878453646155614132301),(0x36,0x8979,0x387848044736465614132301),(0x45,0x8979,0x387845480447465614132301)] [] [(0x37,16,17,true,[7]),(0x67,7,7,false,[])]
    (by decide +kernel) ⟨d1235 lb,d1160 lb,d1351 lb,d1211 lb,d1376 lb,d1387 lb,trivial⟩

theorem d1012 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4779480447465614132301 :=
  GapBounds.node lb full 0x4779480447465614132301 1 [(0x15,0x89786857463625,0x781449344804474656341201),(0x17,0x79493927,0x791449344804474656341201),(0x36,0,0x477948044736465614132301),(0x39,0x8968572514,0x55878453646155614132301),(0x69,0x79675949392714,0x794934480447264656341201)] [] [(0x37,16,18,true,[6,7]),(0x38,9,9,true,[8]),(0x67,8,8,true,[7]),(0x68,7,7,true,[8]),(0x78,9,9,false,[]),(0x79,0,0,false,[]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1154 lb,d1155 lb,d1377 lb,d1211 lb,d1135 lb,trivial⟩

theorem d1011 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3979480447465614132301 :=
  GapBounds.node lb full 0x3979480447465614132301 1 [(0x14,0x372713,0x297949344804474656341201),(0x15,0x8968572313,0x784934480447264656341201),(0x17,0x8979391302,0x473449482778244656341201),(0x24,0x896857452414,0x55878453646155614132301),(0x36,0x78685646341402,0x676949482778244656341201),(0x38,0,0x383979480447465614132301),(0x45,0,0x397945480447465614132301),(0x47,0x8968572514,0x55878453646155614132301)] [] [(0x68,7,7,true,[8])]
    (by decide +kernel) ⟨d1159 lb,d1134 lb,d1099 lb,d1211 lb,d1100 lb,d1394 lb,d1391 lb,d1211 lb,trivial⟩

theorem d1010 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7978480447465614132301 :=
  GapBounds.node lb full 0x7978480447465614132301 1 [(0x14,0,0x797814480447465614132301),(0x15,0x892313,0x797849344804474656341201),(0x24,0,0x797824480447465614132301),(0x38,0,0x793878480447465614132301),(0x39,0,0x397978480447465614132301),(0x45,0,0x797845480447465614132301)] [] [(0x17,16,18,true,[3,6]),(0x27,16,18,true,[3,6]),(0x36,7,8,false,[4,7]),(0x47,16,18,true,[3,6]),(0x57,16,18,true,[3,6]),(0x68,7,8,false,[4,7]),(0x69,7,8,false,[4,7]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1379 lb,d1158 lb,d1385 lb,d1392 lb,d1393 lb,d1390 lb,trivial⟩

theorem d1009 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6878480447465614132301 :=
  GapBounds.node lb full 0x6878480447465614132301 1 [(0x14,0,0x687814480447465614132301),(0x15,0x897856362513,0x298949344804474656341201),(0x17,0x897856362513,0x298949344804474656341201),(0x24,0,0x687824480447465614132301),(0x36,0,0x387848044736465614132301),(0x45,0,0x687845480447465614132301)] [] [(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x67,7,7,false,[]),(0x69,20,21,true,[9]),(0x79,7,8,false,[4,7])]
    (by decide +kernel) ⟨d1378 lb,d1161 lb,d1161 lb,d1384 lb,d1376 lb,d1389 lb,trivial⟩

theorem d1008 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3878480447465614132301 :=
  GapBounds.node lb full 0x3878480447465614132301 1 [(0x14,0x564736,0x44635386878155614132301),(0x15,0x897856362513,0x698949344804474656341201),(0x17,0x89786758453728,0x66749798957155614132301),(0x24,0,0x387824480447465614132301),(0x36,0,0x387848044736465614132301),(0x45,0,0x387845480447465614132301),(0x79,0,0x793878480447465614132301)] [] [(0x37,16,17,true,[7]),(0x39,16,17,true,[9]),(0x67,7,7,false,[]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1365 lb,d1162 lb,d1351 lb,d1383 lb,d1376 lb,d1387 lb,d1392 lb,trivial⟩

theorem d1007 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1778480447465614132301 :=
  GapBounds.node lb full 0x1778480447465614132301 2 [(0x24,0x23,0x144778344804474656341201),(0x36,0x685727,0x380558784546155614132301),(0x38,0x89786758453728,0x66749798957155614132301),(0x45,0x6857473827,0x255878044546155614132301),(0x68,0x897856362513,0x298949344804474656341201),(0x79,0x89786958,0x894604484757155614132301)] [] [(0x37,16,17,true,[7,8]),(0x39,16,17,true,[8,9]),(0x67,7,7,false,[]),(0x69,7,7,true,[9]),(0x78,4,4,false,[]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1163 lb,d1245 lb,d1351 lb,d1234 lb,d1161 lb,d1301 lb,trivial⟩

theorem d1006 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7945480447465614132301 :=
  GapBounds.node lb full 0x7945480447465614132301 1 [(0x15,0x8956463625,0x781449344804474656341201),(0x17,0x8957452313,0x577978344804474656341201),(0x36,0x893412,0x782434480447264656341201),(0x39,0,0x397945480447465614132301),(0x69,0x79675949392714,0x794934480447264656341201)] [] [(0x35,16,18,true,[5,6]),(0x38,5,5,true,[8]),(0x56,0,0,false,[]),(0x58,5,5,false,[]),(0x59,18,20,true,[3,6]),(0x68,7,7,true,[8]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1154 lb,d1167 lb,d1130 lb,d1391 lb,d1135 lb,trivial⟩

theorem d1005 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7845480447465614132301 :=
  GapBounds.node lb full 0x7845480447465614132301 1 [(0x15,0x8956463625,0x791449344804474656341201),(0x17,0x6857473827,0x255878044546155614132301),(0x36,0x3412,0x782434480447264656341201),(0x38,0,0x387845480447465614132301),(0x57,0,0x577845480447465614132301),(0x59,0x45382715,0x495878044546155614132301),(0x68,0,0x687845480447465614132301),(0x79,0,0x797845480447465614132301)] [] [(0x35,16,17,true,[5,8]),(0x37,5,5,true,[7]),(0x39,16,17,true,[8,9]),(0x56,0,0,false,[]),(0x58,5,5,false,[]),(0x67,7,7,false,[]),(0x69,7,7,true,[9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1155 lb,d1234 lb,d1130 lb,d1387 lb,d1388 lb,d1236 lb,d1389 lb,d1390 lb,trivial⟩

theorem d1004 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5945480447465614132301 :=
  GapBounds.node lb full 0x5945480447465614132301 1 [(0x36,0x8967563514,0x683767450557155614132301),(0x39,0,0x395945480447465614132301),(0x78,0x45382715,0x495878044546155614132301)] [] [(0x15,16,18,true,[3,6]),(0x25,16,18,true,[3,6]),(0x37,5,5,true,[7]),(0x38,5,5,true,[8]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x79,18,25,true,[3,9]),(0x89,18,25,true,[3,9])]
    (by decide +kernel) ⟨d1282 lb,d1386 lb,d1236 lb,trivial⟩

theorem d1003 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7924480447465614132301 :=
  GapBounds.node lb full 0x7924480447465614132301 1 [(0x15,0x8923,0x781449344804474656341201),(0x17,0x894723,0x177978344804474656341201),(0x36,0x89342312,0x782434480447264656341201),(0x39,0x896857452414,0x55878453646155614132301),(0x69,0x89786758382414,0x122728480447264656341201)] [] [(0x34,4,4,false,[1]),(0x38,16,18,true,[6,8]),(0x46,7,7,true,[6]),(0x48,2,2,false,[]),(0x49,20,21,true,[6,9]),(0x68,2,2,true,[8]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1154 lb,d1166 lb,d1130 lb,d1211 lb,d1122 lb,trivial⟩

theorem d1002 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7824480447465614132301 :=
  GapBounds.node lb full 0x7824480447465614132301 1 [(0x15,0x89785645362413,0x894549344804474656341201),(0x17,0x23,0x144778344804474656341201),(0x36,0x342312,0x782434480447264656341201),(0x38,0,0x387824480447465614132301),(0x49,0,0x784924480447465614132301),(0x68,0,0x687824480447465614132301),(0x79,0,0x797824480447465614132301)] [] [(0x34,4,4,false,[1]),(0x37,16,17,true,[7,8]),(0x39,16,17,true,[8,9]),(0x46,7,7,true,[6]),(0x47,7,7,false,[4]),(0x48,2,2,false,[]),(0x67,7,7,false,[]),(0x69,7,7,true,[9]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1157 lb,d1163 lb,d1130 lb,d1383 lb,d1382 lb,d1384 lb,d1385 lb,trivial⟩

theorem d1001 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4924480447465614132301 :=
  GapBounds.node lb full 0x4924480447465614132301 1 [(0x14,0x89786856463824,0x680667466816674514132301),(0x15,0x89785645362413,0x574549344804474656341201),(0x36,0x8945372414,0x365847044546155614132301),(0x45,0x8978,0x454724480447465614132301),(0x69,0x896845382414,0x364858044746155614132301),(0x78,0,0x784924480447465614132301)] [] [(0x37,8,8,true,[7]),(0x38,16,18,true,[6,8]),(0x39,16,18,true,[6,9]),(0x67,7,7,false,[]),(0x68,2,2,true,[8]),(0x79,18,19,true,[3,9]),(0x89,18,19,true,[3,9])]
    (by decide +kernel) ⟨d1187 lb,d1156 lb,d1225 lb,d1381 lb,d1265 lb,d1382 lb,trivial⟩

theorem d1000 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4724480447465614132301 :=
  GapBounds.node lb full 0x4724480447465614132301 1 [(0x14,0x453624,0x454604484757155614132301),(0x15,0x7823,0x481447344804474656341201),(0x36,0x7845372414,0x365847044546155614132301),(0x45,0,0x454724480447465614132301),(0x67,0x45362414,0x460448374757155614132301),(0x89,0x8979685745362414,0x590558784546155614132301)] [] [(0x34,4,4,false,[1]),(0x37,8,8,true,[7]),(0x38,16,18,true,[6,8]),(0x39,16,18,true,[6,9]),(0x46,7,7,false,[]),(0x48,2,2,false,[]),(0x49,2,2,false,[4]),(0x68,2,2,true,[8]),(0x69,7,7,true,[9]),(0x78,18,19,true,[3,8]),(0x79,18,19,true,[3,9])]
    (by decide +kernel) ⟨d1300 lb,d1152 lb,d1225 lb,d1381 lb,d1298 lb,d1246 lb,trivial⟩

theorem d999 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8914480447465614132301 :=
  GapBounds.node lb full 0x8914480447465614132301 2 [(0x36,0x8979,0x781448044736465614132301),(0x39,0x897924,0x385878044546155614132301),(0x45,0x7856463625,0x791449344804474656341201),(0x69,0,0x698914480447465614132301)] [] [(0x34,4,4,false,[]),(0x37,8,8,true,[7]),(0x46,0,0,false,[]),(0x47,0,1,false,[]),(0x49,4,4,false,[]),(0x67,7,7,false,[]),(0x79,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1375 lb,d1235 lb,d1155 lb,d1380 lb,trivial⟩

theorem d998 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7914480447465614132301 :=
  GapBounds.node lb full 0x7914480447465614132301 2 [(0x36,0x7969362713,0x697949344804474656341201),(0x39,0x372713,0x297949344804474656341201),(0x45,0x8956463625,0x781449344804474656341201),(0x47,0x79493927,0x791449344804474656341201),(0x69,0x892313,0x377968784804474656341201)] [] [(0x34,4,4,false,[]),(0x38,16,18,true,[6,8]),(0x46,0,0,false,[]),(0x48,4,4,false,[]),(0x49,0,1,false,[]),(0x68,7,7,true,[8]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1160 lb,d1159 lb,d1154 lb,d1155 lb,d1169 lb,trivial⟩

theorem d997 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7814480447465614132301 :=
  GapBounds.node lb full 0x7814480447465614132301 2 [(0x36,0,0x781448044736465614132301),(0x38,0x564736,0x44635386878155614132301),(0x45,0x8956463625,0x791449344804474656341201),(0x68,0,0x687814480447465614132301),(0x79,0,0x797814480447465614132301)] [] [(0x34,4,4,false,[]),(0x37,16,17,true,[7,8]),(0x39,16,17,true,[8,9]),(0x46,0,0,false,[]),(0x47,7,7,false,[4]),(0x48,4,4,false,[]),(0x49,0,1,false,[4]),(0x67,7,7,false,[]),(0x69,7,7,true,[9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1375 lb,d1365 lb,d1155 lb,d1378 lb,d1379 lb,trivial⟩

theorem d996 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3979894736465614132301 :=
  GapBounds.node lb full 0x3979894736465614132301 0 [] [(4,0x895949372414,0x7848270447264656341201),(0x14,0x685612,0x6949482778265624341201),(0x15,0x897957231202,0x7848270447264656341201),(0x17,0x897957231202,0x7848270447264656341201),(0x18,0x897957231202,0x7848270447264656341201),(0x24,0x89594937241401,0x7848270447264656341201),(0x48,0x89795739271401,0x7848270447264656341201)] [(0x37,16,18,false,[])]
    (by decide +kernel) trivial

theorem d995 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1779894736465614132301 :=
  GapBounds.node lb full 0x1779894736465614132301 0 [(4,0x6958473625,0x697989044746155614132301),(0x24,0x69584736251505,0x697989044746155614132301),(0x48,0x6857,0x694549384878155614132301)] [(0x39,0x897957231202,0x7848270447264656341201)] [(0x37,16,18,true,[7]),(0x79,4,4,false,[])]
    (by decide +kernel) ⟨d1274 lb,d1274 lb,d1355 lb,trivial⟩

theorem d994 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7948894736465614132301 :=
  GapBounds.node lb full 0x7948894736465614132301 0 [(0x15,0,0x794889473646155614132301),(0x17,0x6857,0x694549384878155614132301),(0x18,0x786857,0x694549384878155614132301)] [(0x39,0x89795739271401,0x7848270447264656341201)] [(0x37,16,18,true,[7]),(0x38,16,18,true,[8]),(0x78,7,8,false,[7])]
    (by decide +kernel) ⟨d1217 lb,d1355 lb,d1355 lb,trivial⟩

theorem d993 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989144736465614132301 :=
  GapBounds.node lb full 0x7989144736465614132301 0 [(0x48,0x786857,0x694549384878155614132301)] [(0x39,0x685612,0x6949482778265624341201)] [(0x34,4,4,false,[]),(0x37,16,18,true,[7]),(0x47,4,4,false,[4]),(0x49,4,4,false,[])]
    (by decide +kernel) ⟨d1355 lb,trivial⟩

theorem d992 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7948044736465614132301 :=
  GapBounds.node lb full 0x7948044736465614132301 1 [(0x14,0x7969362713,0x697949344804474656341201),(0x15,0x892313,0x784934480447264656341201),(0x17,0x896857,0x490446384878155614132301),(0x24,0x89342312,0x782434480447264656341201),(0x39,0x78685646341402,0x676949482778244656341201),(0x45,0x893412,0x782434480447264656341201),(0x47,0,0x477948044736465614132301)] [] [(0x38,16,18,true,[8]),(0x89,20,21,true,[9])]
    (by decide +kernel) ⟨d1160 lb,d1134 lb,d1353 lb,d1130 lb,d1100 lb,d1130 lb,d1377 lb,trivial⟩

theorem d991 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7848044736465614132301 :=
  GapBounds.node lb full 0x7848044736465614132301 1 [(0x14,0,0x781448044736465614132301),(0x15,0x892313,0x794934480447264656341201),(0x17,0x685727,0x380558784546155614132301),(0x24,0x342312,0x782434480447264656341201),(0x38,0,0x387848044736465614132301),(0x45,0x3412,0x782434480447264656341201)] [] [(0x37,16,18,true,[7]),(0x39,16,18,true,[9]),(0x79,7,8,false,[4,7]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1375 lb,d1135 lb,d1245 lb,d1130 lb,d1376 lb,d1130 lb,trivial⟩

theorem d990 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1448044736465614132301 :=
  GapBounds.node lb full 0x1448044736465614132301 2 [(0x45,0x3412,0x252434480447264656341201),(0x78,0,0x781448044736465614132301),(0x79,0x7969362713,0x697949344804474656341201),(0x89,0x8979,0x781448044736465614132301)] [] [(0x34,8,8,false,[]),(0x37,8,8,true,[7]),(0x38,16,18,true,[8]),(0x39,16,18,true,[9]),(0x47,0,1,false,[]),(0x48,4,4,false,[]),(0x49,0,1,false,[4])]
    (by decide +kernel) ⟨d1129 lb,d1375 lb,d1160 lb,d1375 lb,trivial⟩

theorem d989 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5606696878155614132301 :=
  GapBounds.node lb full 0x5606696878155614132301 2 [(0x25,0,0x255606696878155614132301),(0x38,0,0x560669386878155614132301),(0x39,0x89796759491302,0x473449482778244656341201),(0x48,0x674536251302,0x473449482778244656341201),(0x57,0x57493827,0x255606696878155614132301)] [] [(0x34,4,4,false,[]),(0x35,0,0,false,[3]),(0x36,4,4,true,[6]),(0x45,0,0,false,[4]),(0x46,16,18,true,[3,6]),(0x49,16,18,true,[3,9]),(0x58,0,0,false,[]),(0x59,0,0,false,[]),(0x68,9,9,true,[8]),(0x69,21,23,true,[8,9]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1374 lb,d1371 lb,d1099 lb,d1099 lb,d1374 lb,trivial⟩

theorem d988 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6949486878155614132301 :=
  GapBounds.node lb full 0x6949486878155614132301 0 [(4,0x6959493625,0x685878044546155614132301),(6,0x69453625,0x685878044546155614132301),(0x24,0x69594936251505,0x685878044546155614132301),(0x26,0x694536251505,0x685878044546155614132301),(0x39,0,0x396949486878155614132301)] [] [(0x35,5,5,false,[]),(0x36,16,18,true,[6]),(0x56,5,5,false,[5]),(0x59,20,21,true,[9])]
    (by decide +kernel) ⟨d1237 lb,d1237 lb,d1237 lb,d1237 lb,d1373 lb,trivial⟩

theorem d987 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x449486878155614132301 :=
  GapBounds.node lb full 0x449486878155614132301 2 [(0x45,0x6759372613,0x493435380558576745231201),(0x46,0,0x460449486878155614132301),(0x59,0x6945,0x680558784546155614132301),(0x69,0x6959493625,0x685878044546155614132301)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x39,5,5,true,[9]),(0x49,0,0,false,[]),(0x56,5,5,false,[5])]
    (by decide +kernel) ⟨d1078 lb,d1372 lb,d1247 lb,d1237 lb,trivial⟩

theorem d986 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x669386878155614132301 :=
  GapBounds.node lb full 0x669386878155614132301 2 [(0x35,0,0x66935386878155614132301),(0x36,0,0x360669386878155614132301),(0x56,0,0x560669386878155614132301)] [] [(0x34,16,18,true,[4]),(0x39,0,1,true,[9]),(0x45,5,5,false,[]),(0x46,16,18,true,[6]),(0x49,16,18,true,[9]),(0x59,21,23,true,[9]),(0x69,0,0,false,[])]
    (by decide +kernel) ⟨d1367 lb,d1370 lb,d1371 lb,trivial⟩

theorem d985 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x446386878155614132301 :=
  GapBounds.node lb full 0x446386878155614132301 2 [(0x34,0x4527,0x44635386878155614132301),(0x35,0,0x44635386878155614132301),(0x36,0x897868341402,0x694549482778265624341201),(0x39,0,0x44639386878155614132301),(0x45,0,0x450446384878155614132301),(0x49,0,0x490446384878155614132301),(0x59,0x8978,0x44639698957155614132301)] [] [(0x46,0,0,false,[]),(0x56,5,5,false,[]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1365 lb,d1365 lb,d1082 lb,d1369 lb,d1352 lb,d1353 lb,d1342 lb,trivial⟩

theorem d984 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4639386878155614132301 :=
  GapBounds.node lb full 0x4639386878155614132301 0 [(4,0,0x44639386878155614132301),(0x24,0x1202,0x44639386878155614132301),(0x34,0x8978675747,0x343639798916674514132301)] [(0x69,0x89796735231202,0x7848270447264656341201)] [(0x45,4,4,false,[4]),(0x49,4,4,false,[]),(0x56,5,5,false,[]),(0x59,16,21,true,[9])]
    (by decide +kernel) ⟨d1369 lb,d1369 lb,d1206 lb,trivial⟩

theorem d983 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6935386878155614132301 :=
  GapBounds.node lb full 0x6935386878155614132301 0 [(6,0,0x66935386878155614132301),(0x26,0x1202,0x66935386878155614132301),(0x36,0,0x366935386878155614132301),(0x37,0x89784534,0x398967466816674514132301)] [] [(0x34,5,5,false,[]),(0x39,5,5,false,[3]),(0x45,16,4,true,[5]),(0x49,21,23,true,[9]),(0x59,16,21,true,[9])]
    (by decide +kernel) ⟨d1367 lb,d1367 lb,d1368 lb,d1191 lb,trivial⟩

theorem d982 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4635386878155614132301 :=
  GapBounds.node lb full 0x4635386878155614132301 0 [(4,0,0x44635386878155614132301),(0x24,0x1202,0x44635386878155614132301),(0x34,0,0x344635386878155614132301),(0x37,0x89695735251303,0x288949044827264656341201),(0x56,0x897835251303,0x798949044827264656341201)] [] [(0x36,5,5,false,[]),(0x39,5,5,false,[3]),(0x45,4,4,false,[]),(0x49,4,4,false,[4]),(0x59,16,21,true,[9]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1365 lb,d1365 lb,d1366 lb,d1110 lb,d1111 lb,trivial⟩

theorem d981 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3969494878155614132301 :=
  GapBounds.node lb full 0x3969494878155614132301 0 [(0x45,0x78684835281606,0x33559232779896745341201)] [(4,0x6959352513,0x7834480447264656341201),(0x24,0x6959231505,0x7834480447264656341201),(0x35,0x8978675735251303,0x8949044827264656341201),(0x38,0x897967231202,0x7848270447264656341201)] [(0x36,16,18,true,[8]),(0x56,5,5,false,[5]),(0x58,5,5,false,[]),(0x68,5,5,true,[8])]
    (by decide +kernel) ⟨d1098 lb,trivial⟩

theorem d980 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6859494878155614132301 :=
  GapBounds.node lb full 0x6859494878155614132301 0 [(4,0x67574536251302,0x344979482778244656341201),(5,0x796956362512,0x470779482778265624341201),(0x24,0x67574536231205,0x344979482778244656341201),(0x25,0x796956361505,0x470779482778265624341201),(0x39,0x675645,0x395958786816674514132301),(0x45,0x794536251303,0x470779482778244656341201),(0x57,0x7936251303,0x470779482778244656341201)] [] [(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x56,5,5,false,[5]),(0x69,20,23,true,[9])]
    (by decide +kernel) ⟨d1102 lb,d1084 lb,d1102 lb,d1084 lb,d1204 lb,d1101 lb,d1101 lb,trivial⟩

theorem d979 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3959494878155614132301 :=
  GapBounds.node lb full 0x3959494878155614132301 0 [(4,0,0x395904494878155614132301),(5,0x8968372313,0x294934480447264656341201),(0x24,0x1202,0x395904494878155614132301),(0x25,0x8968372301,0x294934480447264656341201),(0x36,0x69,0x395936464878155614132301),(0x38,0x675645,0x395958786816674514132301),(0x45,0x897969574536251303,0x687807792778244656341201),(0x57,0x69,0x575936464878155614132301),(0x68,0x675645,0x395958786816674514132301)] [] [(0x35,5,5,false,[]),(0x56,4,4,false,[]),(0x58,5,5,false,[])]
    (by decide +kernel) ⟨d1363 lb,d1133 lb,d1363 lb,d1133 lb,d1361 lb,d1204 lb,d1105 lb,d1362 lb,d1204 lb,trivial⟩

theorem d978 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6945494878155614132301 :=
  GapBounds.node lb full 0x6945494878155614132301 0 [(0x38,0,0x694549384878155614132301),(0x39,0x78684835281606,0x33559232779896745341201),(0x56,0,0x566945494878155614132301),(0x89,0x68572313,0x377869794889474656341201)] [] [(0x35,16,18,true,[5,8]),(0x36,16,18,true,[6,8]),(0x58,5,5,false,[]),(0x59,4,4,false,[]),(0x68,5,5,true,[8])]
    (by decide +kernel) ⟨d1355 lb,d1098 lb,d1364 lb,d1175 lb,trivial⟩

theorem d977 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5645494878155614132301 :=
  GapBounds.node lb full 0x5645494878155614132301 0 [(0x36,0x897969584835281606,0x33559232779896745341201),(0x38,0x8978675637261404,0x55759177989674514132301)] [(0x68,0x8967574538271505,0x3906691668785614132301)] [(0x35,16,18,true,[5,8]),(0x39,5,5,true,[9]),(0x58,5,5,false,[]),(0x59,4,5,false,[5]),(0x69,16,21,true,[3,9]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1098 lb,d1208 lb,trivial⟩

theorem d976 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6904494878155614132301 :=
  GapBounds.node lb full 0x6904494878155614132301 2 [(0x38,0x89786757473625,0x697989044746155614132301),(0x89,0x786758,0x697989044746155614132301)] [(0x39,0x6959352513,0x7834480447264656341201)] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,16,18,true,[6,8]),(0x45,0,0,false,[4]),(0x46,9,9,false,[4]),(0x48,0,0,false,[]),(0x49,0,0,false,[]),(0x56,5,5,false,[5]),(0x58,5,5,false,[]),(0x59,4,4,false,[]),(0x68,5,5,true,[8])]
    (by decide +kernel) ⟨d1274 lb,d1274 lb,trivial⟩

theorem d975 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5904494878155614132301 :=
  GapBounds.node lb full 0x5904494878155614132301 2 [(0x25,0x69,0x255904464878155614132301),(0x38,0x67574636231402,0x454979482778265624341201),(0x39,0,0x395904494878155614132301),(0x45,0x89695746362512,0x377807792778265624341201),(0x46,0x8978,0x894604484757155614132301),(0x57,0x69,0x575904464878155614132301),(0x68,0x67574536251302,0x344979482778244656341201),(0x89,0x78,0x798904484757155614132301)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x48,0,0,false,[]),(0x49,0,0,false,[]),(0x56,4,4,false,[]),(0x58,5,5,false,[]),(0x69,20,23,true,[8,9])]
    (by decide +kernel) ⟨d1358 lb,d1086 lb,d1363 lb,d1088 lb,d1301 lb,d1359 lb,d1102 lb,d1307 lb,trivial⟩

theorem d974 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4604494878155614132301 :=
  GapBounds.node lb full 0x4604494878155614132301 2 [(0x24,0x68574723,0x177978344804474656341201),(0x36,0x786956453728,0x66749798957155614132301),(0x38,0x27,0x380558784546155614132301),(0x47,0x473827,0x255878044546155614132301),(0x59,0x8978,0x894604484757155614132301),(0x68,0x896757362513,0x297949344804474656341201)] [] [(0x34,0,0,false,[3]),(0x35,5,5,false,[]),(0x39,5,5,true,[9]),(0x45,0,0,false,[4]),(0x48,0,0,false,[]),(0x49,0,0,false,[]),(0x56,4,4,false,[]),(0x58,5,5,false,[]),(0x69,16,21,true,[3,9]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1166 lb,d1351 lb,d1245 lb,d1234 lb,d1301 lb,d1159 lb,trivial⟩

theorem d973 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5759464878155614132301 :=
  GapBounds.node lb full 0x5759464878155614132301 0 [(4,0,0x575904464878155614132301),(0x24,0x1202,0x575904464878155614132301),(0x36,0,0x575936464878155614132301),(0x38,0x684734251303,0x780779277846265624341201),(0x68,0x6736251303,0x470779482778244656341201),(0x89,0x896736251303,0x470779482778244656341201)] [] [(0x34,4,4,false,[]),(0x37,4,4,true,[7]),(0x39,4,4,true,[9]),(0x47,4,4,false,[4]),(0x49,4,4,false,[4]),(0x67,20,23,true,[7,8]),(0x69,20,23,true,[8,9]),(0x78,5,5,false,[]),(0x79,7,7,false,[])]
    (by decide +kernel) ⟨d1359 lb,d1359 lb,d1362 lb,d1079 lb,d1101 lb,d1101 lb,trivial⟩

theorem d972 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4559464878155614132301 :=
  GapBounds.node lb full 0x4559464878155614132301 0 [(5,0x685746362512,0x377807792778265624341201),(0x25,0x685746361505,0x377807792778265624341201),(0x36,0x7868574536251303,0x687807792778244656341201),(0x38,0x89694537251303,0x244928270447264656341201),(0x68,0x67574536251303,0x487807792778244656341201),(0x89,0x8967574536251303,0x487807792778244656341201)] [] [(0x35,16,18,true,[5,8]),(0x39,4,4,true,[9]),(0x56,4,4,false,[]),(0x58,5,5,false,[]),(0x59,4,5,false,[5]),(0x69,20,23,true,[8,9])]
    (by decide +kernel) ⟨d1088 lb,d1088 lb,d1105 lb,d1117 lb,d1104 lb,d1104 lb,trivial⟩

theorem d971 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x559464878155614132301 :=
  GapBounds.node lb full 0x559464878155614132301 2 [(0x24,0,0x255904464878155614132301),(0x36,0x89372313,0x294934480447264656341201),(0x38,0x6847342312,0x780779277846265624341201),(0x45,0x685746362512,0x377807792778265624341201),(0x68,0x6756362512,0x470779482778265624341201),(0x89,0x896756362512,0x470779482778265624341201)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x39,4,4,true,[9]),(0x49,4,4,false,[4]),(0x56,0,1,false,[]),(0x58,16,18,true,[3,8]),(0x59,0,0,false,[]),(0x69,20,23,true,[8,9])]
    (by decide +kernel) ⟨d1358 lb,d1133 lb,d1079 lb,d1088 lb,d1084 lb,d1084 lb,trivial⟩

theorem d970 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5936464878155614132301 :=
  GapBounds.node lb full 0x5936464878155614132301 0 [(4,0x7845382313,0x493448270447264656341201),(5,0x89372313,0x294934480447264656341201),(0x24,0x7845382301,0x493448270447264656341201),(0x25,0x89372301,0x294934480447264656341201),(0x38,0x89786856251203,0x676949482778244656341201),(0x39,0,0x395936464878155614132301),(0x45,0x7868574536251303,0x687807792778244656341201),(0x57,0,0x575936464878155614132301),(0x89,0x78685645,0x395958786816674514132301)] [] [(0x34,4,4,false,[]),(0x49,4,4,false,[4])]
    (by decide +kernel) ⟨d1120 lb,d1133 lb,d1120 lb,d1133 lb,d1100 lb,d1361 lb,d1105 lb,d1362 lb,d1204 lb,trivial⟩

theorem d969 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3536464878155614132301 :=
  GapBounds.node lb full 0x3536464878155614132301 0 [(4,0x6856473524,0x685878044546155614132301),(0x24,0x68564735241404,0x685878044546155614132301),(0x34,0x89796938281606,0x33559232779896745341201),(0x37,0,0x373536464878155614132301),(0x58,0x897835251303,0x798949044827264656341201)] [] [(0x38,5,5,false,[]),(0x39,5,5,false,[3]),(0x45,4,4,false,[]),(0x49,4,4,false,[4]),(0x59,16,21,true,[9]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1237 lb,d1237 lb,d1098 lb,d1360 lb,d1111 lb,trivial⟩

theorem d968 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5904464878155614132301 :=
  GapBounds.node lb full 0x5904464878155614132301 2 [(0x25,0,0x255904464878155614132301),(0x36,0x7845382313,0x493448270447264656341201),(0x38,0,0x590446384878155614132301),(0x45,0x685746362512,0x377807792778265624341201),(0x49,0x8978,0x470446698957155614132301),(0x57,0,0x575904464878155614132301),(0x68,0x79694536251302,0x473449482778244656341201),(0x89,0x7867,0x798904484757155614132301)] [] [(0x34,4,4,false,[]),(0x39,4,4,true,[9]),(0x46,0,0,false,[]),(0x48,0,0,false,[]),(0x69,21,23,true,[8,9])]
    (by decide +kernel) ⟨d1358 lb,d1120 lb,d1354 lb,d1088 lb,d1344 lb,d1359 lb,d1099 lb,d1307 lb,trivial⟩

theorem d967 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4504464878155614132301 :=
  GapBounds.node lb full 0x4504464878155614132301 2 [(0x24,0,0x244504464878155614132301),(0x36,0x6857391302,0x473449482778244656341201),(0x38,0,0x450446384878155614132301),(0x47,0x473827,0x244504464878155614132301),(0x49,0,0x494504464878155614132301),(0x59,0x8978,0x470446698957155614132301),(0x68,0x695736251302,0x473449482778244656341201)] [] [(0x34,0,0,false,[3]),(0x35,16,18,true,[5,8]),(0x39,16,18,true,[8,9]),(0x46,0,0,false,[]),(0x48,0,0,false,[]),(0x56,0,1,false,[]),(0x58,16,18,true,[3,8]),(0x69,21,23,true,[8,9]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1356 lb,d1099 lb,d1352 lb,d1356 lb,d1357 lb,d1344 lb,d1099 lb,trivial⟩

theorem d966 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3604464878155614132301 :=
  GapBounds.node lb full 0x3604464878155614132301 2 [(0x34,0x68463427,0x680558784546155614132301),(0x35,0x6856473524,0x685878044546155614132301),(0x38,0x897868341402,0x694549482778265624341201),(0x39,0x896859473524,0x685878044546155614132301),(0x45,0x6857391302,0x473449482778244656341201),(0x49,0x796859391302,0x473449482778244656341201),(0x59,0x7845382313,0x493448270447264656341201)] [] [(0x48,0,0,false,[]),(0x58,5,5,false,[]),(0x89,5,5,true,[9])]
    (by decide +kernel) ⟨d1247 lb,d1237 lb,d1082 lb,d1237 lb,d1099 lb,d1099 lb,d1120 lb,trivial⟩

theorem d965 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6949384878155614132301 :=
  GapBounds.node lb full 0x6949384878155614132301 0 [(4,0x89786757473625,0x697989044746155614132301),(0x24,0x897867574736251505,0x697989044746155614132301),(0x45,0,0x694549384878155614132301)] [(0x39,0x897967231202,0x7848270447264656341201)] [(0x35,5,5,false,[]),(0x36,16,18,true,[6]),(0x56,5,5,false,[5]),(0x59,4,4,false,[])]
    (by decide +kernel) ⟨d1274 lb,d1274 lb,d1355 lb,trivial⟩

theorem d964 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5949384878155614132301 :=
  GapBounds.node lb full 0x5949384878155614132301 0 [(4,0x67574636231402,0x454979482778265624341201),(5,0x896947342312,0x780779277846265624341201),(0x24,0x67574636241203,0x454979482778265624341201),(0x25,0x896947341303,0x780779277846265624341201),(0x39,0x675645,0x395958786816674514132301),(0x45,0x8969574534251303,0x780779277846265624341201),(0x57,0x89694734251303,0x780779277846265624341201)] [] [(0x35,4,4,false,[3]),(0x36,4,4,true,[6]),(0x56,4,4,false,[]),(0x69,20,23,true,[9])]
    (by decide +kernel) ⟨d1086 lb,d1079 lb,d1086 lb,d1079 lb,d1204 lb,d1079 lb,d1079 lb,trivial⟩

theorem d963 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4549384878155614132301 :=
  GapBounds.node lb full 0x4549384878155614132301 0 [(0x56,0x8978675637261404,0x55759177989674514132301),(0x59,0x8969574534251303,0x780779277846265624341201),(0x69,0,0x694549384878155614132301)] [] [(0x35,16,18,true,[5]),(0x36,4,4,true,[6]),(0x39,5,5,true,[9])]
    (by decide +kernel) ⟨d1208 lb,d1079 lb,d1355 lb,trivial⟩

theorem d962 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x449384878155614132301 :=
  GapBounds.node lb full 0x449384878155614132301 2 [(0x46,0x27,0x380558784546155614132301),(0x59,0x67574636231402,0x454979482778265624341201),(0x69,0x89786757473625,0x697989044746155614132301)] [] [(0x34,16,18,true,[4]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x39,5,5,true,[9]),(0x45,0,0,false,[4]),(0x49,0,0,false,[]),(0x56,4,4,false,[])]
    (by decide +kernel) ⟨d1245 lb,d1086 lb,d1274 lb,trivial⟩

theorem d961 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5946384878155614132301 :=
  GapBounds.node lb full 0x5946384878155614132301 0 [(4,0,0x590446384878155614132301),(5,0x6847342312,0x780779277846265624341201),(0x24,0x1202,0x590446384878155614132301),(0x25,0x6847341303,0x780779277846265624341201),(0x36,0x89786856251203,0x676949482778244656341201),(0x45,0x89694537251303,0x244928270447264656341201),(0x57,0x684734251303,0x780779277846265624341201)] [] [(0x34,4,4,false,[]),(0x39,4,4,true,[9]),(0x49,4,4,false,[4]),(0x69,21,23,true,[9])]
    (by decide +kernel) ⟨d1354 lb,d1079 lb,d1354 lb,d1079 lb,d1100 lb,d1117 lb,d1079 lb,trivial⟩

theorem d960 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x446384878155614132301 :=
  GapBounds.node lb full 0x446384878155614132301 2 [(0x36,0x897868341402,0x694549482778265624341201),(0x45,0,0x450446384878155614132301),(0x49,0,0x490446384878155614132301),(0x59,0,0x590446384878155614132301)] [] [(0x34,16,18,true,[4]),(0x35,5,5,false,[]),(0x39,16,18,true,[9]),(0x46,0,0,false,[]),(0x56,4,4,false,[]),(0x69,21,23,true,[9])]
    (by decide +kernel) ⟨d1082 lb,d1352 lb,d1353 lb,d1354 lb,trivial⟩

theorem d959 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x667798957155614132301 :=
  GapBounds.node lb full 0x667798957155614132301 2 [(0x25,0,0x266989670557155614132301),(0x37,0x897969594939,0x55878453646155614132301),(0x39,0,0x66739798957155614132301),(0x49,0,0x66749798957155614132301),(0x58,0x45,0x890667466816674514132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x46,16,18,true,[3,6]),(0x47,16,18,true,[3,7]),(0x67,0,0,false,[]),(0x69,0,0,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1294 lb,d1211 lb,d1348 lb,d1351 lb,d1188 lb,trivial⟩

theorem d958 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6749798957155614132301 :=
  GapBounds.node lb full 0x6749798957155614132301 0 [(5,0x8979695949,0x685878044546155614132301),(6,0,0x66749798957155614132301),(0x25,0x89796959491202,0x685878044546155614132301),(0x26,0x1202,0x66749798957155614132301),(0x37,0x785646251303,0x682829794804474656341201),(0x58,0x894636251303,0x470779482778244656341201)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x46,4,4,false,[4]),(0x47,21,22,true,[7])]
    (by decide +kernel) ⟨d1237 lb,d1351 lb,d1237 lb,d1351 lb,d1171 lb,d1101 lb,trivial⟩

theorem d957 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4547798957155614132301 :=
  GapBounds.node lb full 0x4547798957155614132301 0 [(5,0x786856463625,0x791449344804474656341201),(0x25,0x7868564636251505,0x791449344804474656341201),(0x37,0x786845352501,0x794934480447264656341201),(0x39,0x67,0x454639698957155614132301),(0x79,0x8969574536251303,0x487807792778244656341201)] [] [(0x35,16,18,true,[5,7]),(0x36,4,4,true,[6]),(0x56,4,5,false,[5]),(0x57,5,5,false,[]),(0x67,16,18,true,[3,7]),(0x69,16,24,true,[3,9])]
    (by decide +kernel) ⟨d1155 lb,d1155 lb,d1135 lb,d1343 lb,d1104 lb,trivial⟩

theorem d956 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3747798957155614132301 :=
  GapBounds.node lb full 0x3747798957155614132301 0 [(4,0,0x370447798957155614132301),(5,0x78682313,0x794934480447264656341201),(0x24,0x1202,0x370447798957155614132301),(0x25,0x78682301,0x794934480447264656341201),(0x39,0x78675645,0x395958786816674514132301),(0x45,0x786845352501,0x794934480447264656341201),(0x58,0x7868352501,0x794934480447264656341201)] [] [(0x34,4,4,false,[]),(0x36,16,18,true,[6]),(0x46,4,4,false,[4]),(0x69,23,24,true,[9])]
    (by decide +kernel) ⟨d1349 lb,d1135 lb,d1349 lb,d1135 lb,d1204 lb,d1135 lb,d1135 lb,trivial⟩

theorem d955 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x447798957155614132301 :=
  GapBounds.node lb full 0x447798957155614132301 2 [(0x25,0x89786957362513,0x577978344804474656341201),(0x37,0,0x370447798957155614132301),(0x39,0,0x44739798957155614132301),(0x45,0x786856463625,0x791449344804474656341201),(0x46,0,0x460447798957155614132301),(0x58,0x7868563625,0x791449344804474656341201),(0x79,0,0x798904484757155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x47,0,0,false,[]),(0x49,0,0,false,[]),(0x67,16,18,true,[3,7]),(0x69,0,0,true,[9])]
    (by decide +kernel) ⟨d1167 lb,d1349 lb,d1347 lb,d1155 lb,d1350 lb,d1155 lb,d1307 lb,trivial⟩

theorem d954 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6739798957155614132301 :=
  GapBounds.node lb full 0x6739798957155614132301 0 [(5,0,0x396989670557155614132301),(6,0,0x66739798957155614132301),(0x25,0x1202,0x396989670557155614132301),(0x26,0x1202,0x66739798957155614132301),(0x34,0,0x673439798957155614132301),(0x58,0x45,0x398967466816674514132301)] [] [(0x36,5,7,false,[3,5]),(0x37,21,22,true,[7]),(0x46,4,4,false,[4]),(0x47,21,22,true,[7])]
    (by decide +kernel) ⟨d1295 lb,d1348 lb,d1295 lb,d1348 lb,d1346 lb,d1191 lb,trivial⟩

theorem d953 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4739798957155614132301 :=
  GapBounds.node lb full 0x4739798957155614132301 0 [(4,0,0x44739798957155614132301),(5,0x897968372312,0x288949044827264656341201),(0x24,0x1202,0x44739798957155614132301),(0x25,0x897968371303,0x288949044827264656341201),(0x36,0x67,0x463739698957155614132301),(0x37,0x78675645,0x395958786816674514132301),(0x45,0x67,0x454639698957155614132301),(0x58,0x89796837251303,0x288949044827264656341201)] [] [(0x34,4,4,false,[]),(0x46,4,4,false,[4]),(0x67,16,18,true,[7])]
    (by decide +kernel) ⟨d1347 lb,d1110 lb,d1347 lb,d1110 lb,d1341 lb,d1204 lb,d1343 lb,d1110 lb,trivial⟩

theorem d952 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3739798957155614132301 :=
  GapBounds.node lb full 0x3739798957155614132301 0 [] [] [(5,16,24,true,[7]),(0x25,16,24,true,[7]),(0x34,16,18,true,[4]),(0x35,16,24,true,[7]),(0x36,5,7,false,[3,5]),(0x46,16,18,true,[6]),(0x47,16,24,false,[5]),(0x58,16,24,true,[7]),(0x67,16,23,true,[7])]
    (by decide +kernel) trivial

theorem d951 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3439798957155614132301 :=
  GapBounds.node lb full 0x3439798957155614132301 0 [(0x36,0,0x363439798957155614132301),(0x67,0,0x673439798957155614132301)] [] [(5,16,24,true,[4]),(0x25,16,24,true,[4]),(0x37,16,18,true,[4]),(0x46,16,24,false,[5]),(0x47,16,24,false,[5]),(0x58,16,24,true,[4])]
    (by decide +kernel) ⟨d1345 lb,d1346 lb,trivial⟩

theorem d950 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4546698957155614132301 :=
  GapBounds.node lb full 0x4546698957155614132301 0 [(5,0x7856463625,0x791449344804474656341201),(0x25,0x78564636251505,0x791449344804474656341201),(0x36,0x7968564636271505,0x377968784804474656341201),(0x39,0,0x454639698957155614132301),(0x69,0x897967574536251303,0x487807792778244656341201)] [] [(0x35,16,18,true,[5,6]),(0x37,4,4,true,[7]),(0x56,5,5,false,[]),(0x57,4,5,false,[5]),(0x59,4,4,false,[]),(0x67,16,18,true,[3,7]),(0x79,16,24,true,[3,9])]
    (by decide +kernel) ⟨d1155 lb,d1155 lb,d1169 lb,d1343 lb,d1104 lb,trivial⟩

theorem d949 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x446698957155614132301 :=
  GapBounds.node lb full 0x446698957155614132301 2 [(0x25,0x796857362513,0x577978344804474656341201),(0x36,0x8979452313,0x784934480447264656341201),(0x39,0,0x44639698957155614132301),(0x45,0x7856463625,0x791449344804474656341201),(0x47,0,0x470446698957155614132301),(0x58,0x897968563625,0x177978344804474656341201),(0x69,0x89694536251302,0x473449482778244656341201)] [] [(0x34,4,4,false,[]),(0x37,4,4,true,[7]),(0x46,0,0,false,[]),(0x49,0,0,false,[]),(0x67,16,18,true,[3,7]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1167 lb,d1134 lb,d1342 lb,d1155 lb,d1344 lb,d1166 lb,d1099 lb,trivial⟩

theorem d948 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4639698957155614132301 :=
  GapBounds.node lb full 0x4639698957155614132301 0 [(4,0,0x44639698957155614132301),(5,0x7869372312,0x288949044827264656341201),(0x24,0x1202,0x44639698957155614132301),(0x25,0x7869371303,0x288949044827264656341201),(0x36,0x6856251203,0x676949482778244656341201),(0x37,0,0x463739698957155614132301),(0x45,0,0x454639698957155614132301),(0x58,0x786937251303,0x288949044827264656341201)] [] [(0x34,4,4,false,[]),(0x47,4,4,false,[4]),(0x67,16,18,true,[7])]
    (by decide +kernel) ⟨d1342 lb,d1110 lb,d1342 lb,d1110 lb,d1100 lb,d1341 lb,d1343 lb,d1110 lb,trivial⟩

theorem d947 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3739698957155614132301 :=
  GapBounds.node lb full 0x3739698957155614132301 0 [(0x34,0,0x343739698957155614132301),(0x36,0,0x363739698957155614132301),(0x46,0,0x463739698957155614132301)] [] [(5,16,24,true,[7]),(0x25,16,24,true,[7]),(0x47,16,24,false,[5]),(0x58,16,24,true,[7]),(0x67,4,4,false,[])]
    (by decide +kernel) ⟨d1339 lb,d1340 lb,d1341 lb,trivial⟩

theorem d946 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3639698957155614132301 :=
  GapBounds.node lb full 0x3639698957155614132301 0 [] [] [(5,16,24,true,[6]),(0x25,16,24,true,[6]),(0x34,16,18,true,[4]),(0x35,16,24,true,[6]),(0x37,5,6,false,[3]),(0x46,16,24,false,[5]),(0x47,16,18,true,[7]),(0x58,16,24,true,[6]),(0x67,16,21,true,[7])]
    (by decide +kernel) trivial

theorem d945 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7879588957155614132301 :=
  GapBounds.node lb full 0x7879588957155614132301 0 [(7,0,0x77879588957155614132301),(0x27,0x1202,0x77879588957155614132301),(0x38,0x685745372501,0x794934480447264656341201),(0x39,0x8978695838,0x563538376757155614132301),(0x46,0x45,0x787948894746155614132301),(0x49,0x8979694636251303,0x470779482778244656341201)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x47,4,4,false,[4]),(0x48,23,24,true,[8,9]),(0x67,7,7,false,[]),(0x68,23,24,true,[8,9]),(0x69,16,24,true,[3,9])]
    (by decide +kernel) ⟨d1338 lb,d1338 lb,d1135 lb,d1318 lb,d1280 lb,d1101 lb,trivial⟩

theorem d944 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6869588957155614132301 :=
  GapBounds.node lb full 0x6869588957155614132301 0 [(6,0,0x66869588957155614132301),(0x26,0x1202,0x66869588957155614132301),(0x38,0x8979674735251303,0x122728480447264656341201),(0x39,0x79685838,0x563538376757155614132301),(0x47,0,0x476869588957155614132301),(0x49,0x89794636251303,0x470779482778244656341201)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x46,4,4,false,[4]),(0x48,21,24,true,[8,9]),(0x67,8,8,false,[]),(0x78,21,24,true,[8,9]),(0x79,5,22,true,[9]),(0x89,4,4,false,[])]
    (by decide +kernel) ⟨d1336 lb,d1336 lb,d1122 lb,d1318 lb,d1337 lb,d1101 lb,trivial⟩

theorem d943 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7968588957155614132301 :=
  GapBounds.node lb full 0x7968588957155614132301 0 [(6,0x7845,0x890667466816674514132301),(0x26,0x78451202,0x890667466816674514132301),(0x38,0x685845382501,0x794934480447264656341201),(0x39,0x7845,0x398967466816674514132301),(0x47,0x896745,0x795847784546155614132301),(0x49,0x89794636251303,0x470779482778244656341201)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x46,4,4,false,[4]),(0x48,7,7,true,[8]),(0x67,5,8,false,[6]),(0x78,21,22,true,[8,9]),(0x89,21,22,true,[8,9])]
    (by decide +kernel) ⟨d1188 lb,d1188 lb,d1135 lb,d1191 lb,d1240 lb,d1101 lb,trivial⟩

theorem d942 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7868588957155614132301 :=
  GapBounds.node lb full 0x7868588957155614132301 0 [(6,0x89795949362512,0x232747794804474656341201),(0x26,0x89795949361505,0x232747794804474656341201),(0x38,0,0x387868588957155614132301),(0x48,0x67564636251303,0x477978284804474656341201)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x39,4,4,true,[9]),(0x46,4,4,false,[4]),(0x47,21,22,true,[7,8]),(0x49,21,24,true,[8,9]),(0x67,8,8,false,[]),(0x69,5,5,false,[]),(0x79,21,22,true,[8,9])]
    (by decide +kernel) ⟨d1172 lb,d1172 lb,d1335 lb,d1151 lb,trivial⟩

theorem d941 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5905487857155614132301 :=
  GapBounds.node lb full 0x5905487857155614132301 2 [] [] [(0x25,9,9,true,[8]),(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x38,9,9,false,[5]),(0x39,4,4,true,[9]),(0x45,9,9,true,[8]),(0x46,21,22,true,[6,8]),(0x49,23,25,true,[8,9]),(0x57,9,9,true,[8]),(0x68,9,9,false,[5]),(0x69,21,22,true,[8,9]),(0x89,9,9,false,[5])]
    (by decide +kernel) trivial

theorem d940 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4905487857155614132301 :=
  GapBounds.node lb full 0x4905487857155614132301 2 [] [] [(0x24,9,9,true,[8]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x38,9,9,false,[4]),(0x39,5,5,true,[9]),(0x45,9,9,true,[8]),(0x56,0,1,false,[]),(0x59,20,23,true,[8,9]),(0x68,9,9,false,[4]),(0x69,21,22,true,[8,9]),(0x89,9,9,false,[4])]
    (by decide +kernel) trivial

theorem d939 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3805487857155614132301 :=
  GapBounds.node lb full 0x3805487857155614132301 2 [] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x36,4,4,true,[6]),(0x39,9,9,false,[3]),(0x45,18,24,true,[3]),(0x46,21,22,true,[6]),(0x49,9,9,false,[4]),(0x56,0,1,false,[]),(0x59,9,9,false,[5]),(0x69,9,9,false,[6])]
    (by decide +kernel) trivial

theorem d938 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3934387857155614132301 :=
  GapBounds.node lb full 0x3934387857155614132301 0 [(3,0x89695747352312,0x244928270447264656341201),(5,0x896947352513,0x344928270447264656341201),(0x23,0x89695747351303,0x244928270447264656341201),(0x25,0x896947231505,0x344928270447264656341201),(0x35,0x8969574735251303,0x244928270447264656341201),(0x36,0x8969574735251303,0x244928270447264656341201),(0x37,0x8969574735251303,0x244928270447264656341201),(0x46,0x897868564636251203,0x676949482778244656341201),(0x69,0x68574735251303,0x498924270447264656341201)] [] [(0x49,5,5,true,[9])]
    (by decide +kernel) ⟨d1117 lb,d1118 lb,d1117 lb,d1118 lb,d1117 lb,d1117 lb,d1117 lb,d1100 lb,d1115 lb,trivial⟩

theorem d937 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3969896757155614132301 :=
  GapBounds.node lb full 0x3969896757155614132301 0 [(5,0,0x396989670557155614132301),(6,0,0x390669896757155614132301),(0x25,0x1202,0x396989670557155614132301),(0x26,0x1202,0x390669896757155614132301),(0x34,0,0x343969896757155614132301),(0x58,0x45,0x398967466816674514132301)] [] [(0x36,5,6,false,[3]),(0x37,21,22,true,[7]),(0x46,4,4,false,[4]),(0x47,21,22,true,[7])]
    (by decide +kernel) ⟨d1295 lb,d1333 lb,d1295 lb,d1333 lb,d1334 lb,d1191 lb,trivial⟩

theorem d936 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x669896757155614132301 :=
  GapBounds.node lb full 0x669896757155614132301 2 [(0x25,0,0x266989670557155614132301),(0x37,0x79675848382313,0x297949344804474656341201),(0x39,0,0x390669896757155614132301),(0x49,0x89796945,0x680558784546155614132301),(0x58,0,0x66958896757155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x46,16,18,true,[3,6]),(0x47,16,18,true,[3,7]),(0x67,0,0,false,[]),(0x69,0,0,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1294 lb,d1159 lb,d1333 lb,d1247 lb,d1330 lb,trivial⟩

theorem d935 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7958896757155614132301 :=
  GapBounds.node lb full 0x7958896757155614132301 0 [(0x48,0,0x487958896757155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x39,0,0,false,[0]),(0x46,21,22,true,[6,9]),(0x47,21,24,true,[7,9]),(0x49,0,0,false,[0]),(0x67,21,22,true,[7,9]),(0x68,21,22,true,[8,9]),(0x78,5,22,true,[9])]
    (by decide +kernel) ⟨d1332 lb,trivial⟩

theorem d934 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6958896757155614132301 :=
  GapBounds.node lb full 0x6958896757155614132301 0 [(6,0,0x66958896757155614132301),(0x26,0x1202,0x66958896757155614132301),(0x37,0x8967594739251303,0x122728480447264656341201),(0x39,0x45,0x398967466816674514132301),(0x48,0,0x486958896757155614132301),(0x49,0x894636251303,0x470779482778244656341201)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x38,4,4,true,[8]),(0x46,4,4,false,[4]),(0x47,8,8,true,[7]),(0x68,5,6,false,[6]),(0x78,8,8,false,[]),(0x79,21,22,true,[7,9]),(0x89,4,4,false,[])]
    (by decide +kernel) ⟨d1330 lb,d1330 lb,d1122 lb,d1191 lb,d1331 lb,d1101 lb,trivial⟩

theorem d933 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6858896757155614132301 :=
  GapBounds.node lb full 0x6858896757155614132301 0 [(6,0,0x66858896757155614132301),(0x26,0x1202,0x66858896757155614132301),(0x37,0,0x685889376757155614132301),(0x38,0x78685838,0x388936376757155614132301),(0x49,0x89786745342301,0x788907792778265624341201)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x39,4,4,true,[9]),(0x46,4,4,false,[4]),(0x47,8,8,true,[7]),(0x48,21,22,true,[7,8]),(0x69,5,5,false,[]),(0x78,8,8,false,[]),(0x79,21,22,true,[8,9]),(0x89,21,22,true,[7,9])]
    (by decide +kernel) ⟨d1329 lb,d1329 lb,d1325 lb,d1315 lb,d1094 lb,trivial⟩

theorem d932 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6906686757155614132301 :=
  GapBounds.node lb full 0x6906686757155614132301 2 [(0x25,0x796949,0x255847044546155614132301),(0x26,0,0x266906686757155614132301),(0x37,0x78674736,0x493848580557155614132301),(0x38,0x89695949,0x365847044546155614132301),(0x56,0,0x566906686757155614132301)] [] [(0x34,4,4,false,[]),(0x39,4,4,true,[9]),(0x47,8,8,true,[7]),(0x48,16,18,true,[3,8]),(0x49,16,18,true,[3,9]),(0x78,8,8,false,[]),(0x79,8,8,true,[9]),(0x89,21,22,true,[7,9])]
    (by decide +kernel) ⟨d1224 lb,d1327 lb,d1289 lb,d1225 lb,d1328 lb,trivial⟩

theorem d931 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x548476757155614132301 :=
  GapBounds.node lb full 0x548476757155614132301 2 [(0x59,0,0x590548476757155614132301)] [] [(0x24,8,8,true,[7]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x37,8,8,false,[4]),(0x38,5,5,true,[8]),(0x39,16,18,true,[7,9]),(0x45,8,8,true,[7]),(0x56,0,1,false,[]),(0x58,20,21,true,[7,8]),(0x68,16,18,true,[3,7]),(0x69,21,22,true,[7,9]),(0x78,8,8,false,[4]),(0x79,8,8,false,[4]),(0x89,20,21,true,[7,9])]
    (by decide +kernel) ⟨d1326 lb,trivial⟩

theorem d930 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6989376757155614132301 :=
  GapBounds.node lb full 0x6989376757155614132301 0 [(5,0x8979694939,0x487804453646155614132301),(6,0x79675848382313,0x297949344804474656341201),(0x25,0x89796949391202,0x487804453646155614132301),(0x26,0x79675848382301,0x297949344804474656341201),(0x34,0,0x698934376757155614132301),(0x49,0x785646251303,0x682829794804474656341201),(0x58,0x8967594739251303,0x122728480447264656341201)] [] [(0x36,5,6,false,[3]),(0x39,21,22,true,[9]),(0x46,4,4,false,[4])]
    (by decide +kernel) ⟨d1209 lb,d1159 lb,d1209 lb,d1159 lb,d1314 lb,d1171 lb,d1122 lb,trivial⟩

theorem d929 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5889376757155614132301 :=
  GapBounds.node lb full 0x5889376757155614132301 0 [(0x34,0x7967251303,0x698907792778244656341201),(0x36,0,0x588936376757155614132301),(0x38,0x67574734251303,0x122728480447264656341201),(0x39,0x685838,0x353989376757155614132301),(0x46,0x796938251303,0x288949044827264656341201),(0x48,0x896737251303,0x288949044827264656341201),(0x49,0x8979684636251303,0x698907792778244656341201),(0x68,0,0x685889376757155614132301),(0x69,0x8967594739251303,0x122728480447264656341201)] [] [(0x89,7,7,false,[])]
    (by decide +kernel) ⟨d1106 lb,d1316 lb,d1122 lb,d1323 lb,d1110 lb,d1110 lb,d1106 lb,d1325 lb,d1122 lb,trivial⟩

theorem d928 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3989376757155614132301 :=
  GapBounds.node lb full 0x3989376757155614132301 0 [(5,0x79675846352512,0x698907792778265624341201),(0x25,0x79675846351505,0x698907792778265624341201),(0x34,0,0x343989376757155614132301),(0x35,0,0x353989376757155614132301),(0x36,0,0x363989376757155614132301),(0x46,0,0x893837574546155614132301),(0x49,0x78685712,0x498979277846265624341201),(0x58,0x685838,0x353989376757155614132301)] [] [(0x69,4,4,false,[])]
    (by decide +kernel) ⟨d1093 lb,d1093 lb,d1322 lb,d1323 lb,d1324 lb,d1239 lb,d1081 lb,d1323 lb,trivial⟩

theorem d927 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x668376757155614132301 :=
  GapBounds.node lb full 0x668376757155614132301 2 [(0x25,0x786858483823,0x144734480447264656341201),(0x36,0x78574735,0x384858044746155614132301),(0x39,0x89,0x66938376757155614132301),(0x69,0x78674736,0x493848580557155614132301)] [] [(0x34,16,18,true,[4]),(0x38,21,22,true,[8]),(0x46,16,18,true,[6]),(0x48,16,18,true,[8]),(0x49,16,18,true,[9]),(0x68,0,0,false,[]),(0x89,21,22,true,[9])]
    (by decide +kernel) ⟨d1131 lb,d1266 lb,d1320 lb,d1289 lb,trivial⟩

theorem d926 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6938376757155614132301 :=
  GapBounds.node lb full 0x6938376757155614132301 0 [(5,0x89786848382313,0x894734480447264656341201),(6,0,0x66938376757155614132301),(0x25,0x89786848382301,0x894734480447264656341201),(0x26,0x1202,0x66938376757155614132301),(0x35,0x79584534,0x398967466816674514132301),(0x36,0,0x366938376757155614132301)] [] [(0x48,5,5,true,[8]),(0x49,21,22,true,[9]),(0x89,16,21,true,[9])]
    (by decide +kernel) ⟨d1132 lb,d1320 lb,d1132 lb,d1320 lb,d1191 lb,d1321 lb,trivial⟩

theorem d925 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3538376757155614132301 :=
  GapBounds.node lb full 0x3538376757155614132301 0 [(0x45,0,0x453538376757155614132301),(0x46,0x89796935251303,0x288949044827264656341201),(0x49,0x89786756,0x363938786816674514132301),(0x56,0,0x563538376757155614132301),(0x59,0,0x593538376757155614132301),(0x69,0x79584534,0x398967466816674514132301)] [] [(0x48,5,5,true,[8]),(0x58,5,5,false,[]),(0x68,16,21,true,[8]),(0x89,16,21,true,[9])]
    (by decide +kernel) ⟨d1317 lb,d1110 lb,d1201 lb,d1318 lb,d1319 lb,d1191 lb,trivial⟩

theorem d924 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8936376757155614132301 :=
  GapBounds.node lb full 0x8936376757155614132301 0 [(5,0x5634,0x893767450557155614132301),(0x25,0x56341202,0x893767450557155614132301),(0x38,0,0x388936376757155614132301),(0x58,0,0x588936376757155614132301)] [] [(0x34,16,18,true,[4]),(0x39,5,6,false,[3]),(0x46,16,18,true,[6]),(0x49,16,18,true,[9]),(0x69,16,21,true,[9])]
    (by decide +kernel) ⟨d1283 lb,d1283 lb,d1315 lb,d1316 lb,trivial⟩

theorem d923 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8934376757155614132301 :=
  GapBounds.node lb full 0x8934376757155614132301 0 [(5,0x786746352312,0x490779482778265624341201),(0x25,0x786746351303,0x490779482778265624341201),(0x38,0,0x388934376757155614132301),(0x39,0,0x893834376757155614132301),(0x49,0x78573412,0x694979482778265624341201),(0x58,0x7967251303,0x698907792778244656341201),(0x69,0,0x698934376757155614132301)] [] [(0x36,16,18,true,[4]),(0x46,16,18,true,[6])]
    (by decide +kernel) ⟨d1085 lb,d1085 lb,d1313 lb,d1312 lb,d1087 lb,d1106 lb,d1314 lb,trivial⟩

theorem d922 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6834376757155614132301 :=
  GapBounds.node lb full 0x6834376757155614132301 0 [(5,0x7846352312,0x470779482778265624341201),(0x25,0x7846351303,0x470779482778265624341201),(0x39,0x89,0x693834376757155614132301)] [] [(6,16,18,true,[4]),(0x26,16,18,true,[4]),(0x36,16,18,true,[4]),(0x38,21,22,true,[8]),(0x48,16,18,false,[6]),(0x49,5,5,true,[9]),(0x89,21,22,true,[9])]
    (by decide +kernel) ⟨d1084 lb,d1084 lb,d1311 lb,trivial⟩

theorem d921 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3834376757155614132301 :=
  GapBounds.node lb full 0x3834376757155614132301 0 [(3,0,0x33834376757155614132301),(5,0,0x53834376757155614132301),(0x23,0x1202,0x33834376757155614132301),(0x25,0x1202,0x53834376757155614132301),(0x35,0x231202,0x33834376757155614132301),(0x36,0x231202,0x33834376757155614132301),(0x39,0x231202,0x33834376757155614132301),(0x69,0,0x693834376757155614132301),(0x89,0,0x893834376757155614132301)] [] [(0x46,16,18,true,[6]),(0x48,5,5,true,[8]),(0x49,5,5,true,[9]),(0x68,16,18,true,[4])]
    (by decide +kernel) ⟨d1309 lb,d1310 lb,d1309 lb,d1310 lb,d1309 lb,d1309 lb,d1309 lb,d1311 lb,d1312 lb,trivial⟩

theorem d920 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6779894757155614132301 :=
  GapBounds.node lb full 0x6779894757155614132301 0 [(5,0,0x56779894757155614132301),(6,0x6758482313,0x698949344804474656341201),(0x25,0x1202,0x56779894757155614132301),(0x26,0x6758482301,0x698949344804474656341201),(0x37,0x785646251303,0x682829794804474656341201),(0x58,0x894636251303,0x470779482778244656341201)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x46,4,4,false,[4]),(0x47,21,22,true,[7])]
    (by decide +kernel) ⟨d1308 lb,d1162 lb,d1308 lb,d1162 lb,d1171 lb,d1101 lb,trivial⟩

theorem d919 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7969894757155614132301 :=
  GapBounds.node lb full 0x7969894757155614132301 0 [(5,0x6745,0x697989044746155614132301),(0x25,0x67451202,0x697989044746155614132301)] [(0x37,0x8979695747231202,0x7848270447264656341201),(0x58,0x4738271505,0x3906691668785614132301)] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x46,4,4,false,[4]),(0x47,21,22,true,[7]),(0x67,16,18,true,[3])]
    (by decide +kernel) ⟨d1274 lb,d1274 lb,trivial⟩

theorem d918 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989484757155614132301 :=
  GapBounds.node lb full 0x7989484757155614132301 0 [(4,0,0x798904484757155614132301),(5,0x896956362512,0x470779482778265624341201),(0x24,0x1202,0x798904484757155614132301),(0x25,0x896956361505,0x470779482778265624341201),(0x37,0x78675645,0x395958786816674514132301),(0x45,0x8969574536251303,0x487807792778244656341201),(0x58,0x8936251303,0x470779482778244656341201)] [] [(0x36,4,4,true,[6]),(0x67,20,23,true,[7])]
    (by decide +kernel) ⟨d1307 lb,d1084 lb,d1307 lb,d1084 lb,d1204 lb,d1104 lb,d1101 lb,trivial⟩

theorem d917 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3989484757155614132301 :=
  GapBounds.node lb full 0x3989484757155614132301 0 [(4,0,0x398904484757155614132301),(5,0x897968372312,0x288949044827264656341201),(0x24,0x1202,0x398904484757155614132301),(0x25,0x897968371303,0x288949044827264656341201),(0x36,0x78695735251303,0x297978480447264656341201),(0x37,0x78675645,0x395958786816674514132301),(0x45,0x8979684537251303,0x288949044827264656341201),(0x58,0x89796837251303,0x288949044827264656341201)] [] [(0x67,16,18,true,[7])]
    (by decide +kernel) ⟨d1306 lb,d1110 lb,d1306 lb,d1110 lb,d1140 lb,d1204 lb,d1110 lb,d1110 lb,trivial⟩

theorem d916 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8904484757155614132301 :=
  GapBounds.node lb full 0x8904484757155614132301 2 [(0x25,0x89786957362513,0x577978344804474656341201),(0x37,0x685635241401,0x393767466816674514132301),(0x39,0,0x398904484757155614132301),(0x45,0x786856463625,0x791449344804474656341201),(0x46,0,0x894604484757155614132301),(0x58,0x7869563625,0x177978344804474656341201),(0x79,0,0x798904484757155614132301)] [] [(0x34,4,4,false,[]),(0x36,4,4,true,[6]),(0x47,0,0,false,[]),(0x49,0,0,false,[]),(0x67,8,8,true,[7]),(0x69,0,0,true,[9])]
    (by decide +kernel) ⟨d1167 lb,d1189 lb,d1306 lb,d1155 lb,d1301 lb,d1166 lb,d1307 lb,trivial⟩

theorem d915 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4904484757155614132301 :=
  GapBounds.node lb full 0x4904484757155614132301 2 [(0x24,0,0x244904484757155614132301),(0x25,0x7868,0x492558044746155614132301),(0x37,0x7836,0x493848580557155614132301),(0x45,0,0x454904484757155614132301),(0x68,0x67,0x495878044546155614132301),(0x69,0,0x694904484757155614132301),(0x89,0,0x894904484757155614132301)] [] [(0x36,4,4,true,[6]),(0x38,5,5,true,[8]),(0x39,5,5,true,[9]),(0x67,8,8,true,[7]),(0x78,8,8,false,[]),(0x79,8,8,true,[9])]
    (by decide +kernel) ⟨d1302 lb,d1263 lb,d1289 lb,d1303 lb,d1236 lb,d1304 lb,d1305 lb,trivial⟩

theorem d914 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4604484757155614132301 :=
  GapBounds.node lb full 0x4604484757155614132301 2 [(0x24,0,0x244604484757155614132301),(0x25,0x7868,0x482558044746155614132301),(0x36,0x7868,0x384858044746155614132301),(0x37,0,0x460448374757155614132301),(0x45,0,0x454604484757155614132301),(0x89,0,0x894604484757155614132301)] [] [(0x34,0,0,false,[3]),(0x38,5,5,true,[8]),(0x39,16,18,true,[7,9]),(0x47,0,0,false,[]),(0x48,0,0,false,[]),(0x49,0,0,false,[4]),(0x67,8,8,true,[7]),(0x68,16,21,true,[3,8]),(0x69,16,21,true,[3,9]),(0x78,8,8,false,[]),(0x79,8,8,true,[9])]
    (by decide +kernel) ⟨d1299 lb,d1262 lb,d1266 lb,d1298 lb,d1300 lb,d1301 lb,trivial⟩

theorem d913 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2504484757155614132301 :=
  GapBounds.node lb full 0x2504484757155614132301 3 [(0x37,0x67342312,0x252434480447264656341201),(0x46,0x7868,0x482558044746155614132301),(0x49,0x7868,0x492558044746155614132301),(0x58,0x6745,0x482558044746155614132301),(0x59,0x6745,0x492558044746155614132301),(0x68,0x67,0x782558044746155614132301),(0x69,0x89785747362513,0x577978344804474656341201),(0x89,0x89786957362513,0x577978344804474656341201)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x38,5,5,true,[8]),(0x39,16,18,true,[7,9]),(0x45,0,0,false,[4]),(0x47,0,0,false,[]),(0x48,0,0,false,[]),(0x56,2,3,false,[]),(0x57,2,2,false,[]),(0x67,8,8,true,[7]),(0x78,8,8,false,[]),(0x79,8,8,true,[9])]
    (by decide +kernel) ⟨d1129 lb,d1262 lb,d1263 lb,d1262 lb,d1263 lb,d1264 lb,d1167 lb,d1167 lb,trivial⟩

theorem d912 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6989374757155614132301 :=
  GapBounds.node lb full 0x6989374757155614132301 0 [(5,0x8979584736251403,0x377869794889474656341201),(0x25,0x7968584736241305,0x377869794889474656341201),(0x58,0x8967574739251303,0x477928480447264656341201)] [(0x39,0x8979695747231202,0x7848270447264656341201)] [(0x34,4,4,false,[]),(0x36,16,18,true,[6]),(0x46,4,4,false,[4]),(0x49,21,22,true,[9])]
    (by decide +kernel) ⟨d1175 lb,d1175 lb,d1128 lb,trivial⟩

theorem d911 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5889374757155614132301 :=
  GapBounds.node lb full 0x5889374757155614132301 0 [(0x46,0x7967564635,0x398967466816674514132301),(0x49,0x8979695737251303,0x122728480447264656341201),(0x68,0x6734251303,0x780779277846265624341201),(0x69,0x8967574739251303,0x477928480447264656341201)] [] [(0x34,4,4,false,[]),(0x36,8,8,true,[6]),(0x38,16,18,true,[8]),(0x39,4,4,true,[9]),(0x48,4,4,false,[4]),(0x89,7,7,false,[])]
    (by decide +kernel) ⟨d1191 lb,d1122 lb,d1079 lb,d1128 lb,trivial⟩

theorem d910 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8948374757155614132301 :=
  GapBounds.node lb full 0x8948374757155614132301 0 [(4,0x685635241401,0x393767466816674514132301),(5,0x78682313,0x794934480447264656341201),(0x24,0x68563524,0x393767466816674514132301),(0x25,0x78682301,0x794934480447264656341201),(0x39,0x78675645,0x395958786816674514132301),(0x45,0x897869564636271505,0x377968784804474656341201),(0x58,0x8979695737251303,0x122728480447264656341201)] [] [(0x36,16,18,true,[6]),(0x69,20,23,true,[9])]
    (by decide +kernel) ⟨d1189 lb,d1135 lb,d1189 lb,d1135 lb,d1204 lb,d1169 lb,d1122 lb,trivial⟩

theorem d909 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x448374757155614132301 :=
  GapBounds.node lb full 0x448374757155614132301 2 [(0x25,0x67342312,0x252434480447264656341201),(0x45,0x673412,0x252434480447264656341201),(0x46,0,0x460448374757155614132301),(0x49,0x7836,0x493848580557155614132301),(0x68,0x8967452313,0x794934480447264656341201),(0x69,0x89785747362513,0x377968784804474656341201),(0x89,0x685635241401,0x393767466816674514132301)] [] [(0x34,16,18,true,[4]),(0x36,8,8,true,[6]),(0x38,16,18,true,[8]),(0x39,16,18,true,[9]),(0x48,0,0,false,[])]
    (by decide +kernel) ⟨d1129 lb,d1129 lb,d1298 lb,d1289 lb,d1135 lb,d1169 lb,d1189 lb,trivial⟩

theorem d908 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5669890557155614132301 :=
  GapBounds.node lb full 0x5669890557155614132301 2 [(0x39,0,0x563969890557155614132301),(0x47,0,0x475669890557155614132301),(0x49,0x89695747372613,0x493435380558576745231201)] [] [(0x25,18,24,true,[3,9]),(0x34,4,4,false,[]),(0x35,0,0,false,[3]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x45,18,24,true,[3,9]),(0x46,21,24,true,[6,9]),(0x57,0,0,false,[]),(0x58,18,24,true,[3,9]),(0x67,21,24,true,[7,9]),(0x69,0,1,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1296 lb,d1297 lb,d1078 lb,trivial⟩

theorem d907 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4969890557155614132301 :=
  GapBounds.node lb full 0x4969890557155614132301 2 [(0x46,0x89796756362512,0x470779482778265624341201),(0x47,0x89796945,0x685878044546155614132301),(0x56,0x89695747372613,0x493435380558576745231201),(0x67,0x8979695949,0x685878044546155614132301)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x45,18,24,true,[3]),(0x57,0,0,false,[])]
    (by decide +kernel) ⟨d1084 lb,d1237 lb,d1078 lb,d1237 lb,trivial⟩

theorem d906 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3969890557155614132301 :=
  GapBounds.node lb full 0x3969890557155614132301 2 [(0x46,0x7869372312,0x288949044827264656341201),(0x47,0x6745,0x397989044746155614132301),(0x56,0,0x563969890557155614132301),(0x67,0,0x396989670557155614132301)] [] [(0x34,16,24,true,[4]),(0x35,16,24,true,[5]),(0x36,16,24,true,[6]),(0x37,16,24,true,[7]),(0x45,18,24,true,[3]),(0x57,0,0,false,[])]
    (by decide +kernel) ⟨d1110 lb,d1273 lb,d1296 lb,d1295 lb,trivial⟩

theorem d905 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6989670557155614132301 :=
  GapBounds.node lb full 0x6989670557155614132301 2 [(0x26,0,0x266989670557155614132301),(0x37,0x8979694939,0x487804453646155614132301),(0x39,0,0x396989670557155614132301),(0x49,0x8979695949,0x685878044546155614132301)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x45,18,24,true,[3,9]),(0x46,4,4,false,[4]),(0x47,21,22,true,[7,9]),(0x56,5,5,false,[5]),(0x57,0,0,false,[]),(0x59,0,1,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1294 lb,d1209 lb,d1295 lb,d1237 lb,trivial⟩

theorem d904 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2668670557155614132301 :=
  GapBounds.node lb full 0x2668670557155614132301 3 [(0x37,0x786858483823,0x144734480447264656341201),(0x38,0x6858483823,0x144734480447264656341201),(0x56,0,0x562668670557155614132301),(0x59,0x79695949,0x255847044546155614132301),(0x69,0x796949,0x255847044546155614132301)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,8,8,false,[]),(0x39,16,18,true,[4,9]),(0x45,16,18,true,[3,5]),(0x46,16,18,true,[3,6]),(0x47,8,8,true,[7]),(0x48,16,18,true,[3,8]),(0x49,16,18,true,[3,9]),(0x57,0,0,false,[]),(0x58,0,1,false,[]),(0x67,2,2,false,[]),(0x68,2,2,false,[]),(0x78,8,8,false,[]),(0x79,21,22,true,[8,9]),(0x89,21,22,true,[7,9])]
    (by decide +kernel) ⟨d1131 lb,d1131 lb,d1293 lb,d1224 lb,d1224 lb,trivial⟩

theorem d903 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8937670557155614132301 :=
  GapBounds.node lb full 0x8937670557155614132301 2 [(0x34,0x786746352312,0x490779482778265624341201),(0x35,0x8979695949352513,0x782434480447264656341201),(0x36,0x5634,0x893767450557155614132301),(0x39,0x79675846352512,0x698907792778265624341201),(0x45,0,0x893767450557155614132301),(0x46,0x8979695945392513,0x782434480447264656341201),(0x49,0x79685745362512,0x698907792778265624341201),(0x59,0x8979695949,0x487804453646155614132301),(0x69,0x8979694939,0x487804453646155614132301)] [] [(0x56,0,1,false,[])]
    (by decide +kernel) ⟨d1085 lb,d1130 lb,d1283 lb,d1093 lb,d1283 lb,d1130 lb,d1093 lb,d1209 lb,d1209 lb,trivial⟩

theorem d902 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3868580557155614132301 :=
  GapBounds.node lb full 0x3868580557155614132301 2 [(0x25,0x68584823,0x144734480447264656341201),(0x46,0x45,0x384858044746155614132301),(0x47,0x8978685646362513,0x698949344804474656341201),(0x49,0x89786756,0x397969066816674514132301),(0x67,0x78685848,0x375747044546155614132301),(0x69,0x695949,0x384858044746155614132301),(0x79,0x8978685747362513,0x698949344804474656341201)] [] [(0x34,16,17,true,[4]),(0x36,16,17,true,[6]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9])]
    (by decide +kernel) ⟨d1131 lb,d1266 lb,d1162 lb,d1182 lb,d1223 lb,d1266 lb,d1162 lb,trivial⟩

theorem d901 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4948580557155614132301 :=
  GapBounds.node lb full 0x4948580557155614132301 2 [(0x24,0,0x244948580557155614132301),(0x25,0x89796745,0x244958044746155614132301),(0x38,0,0x493848580557155614132301),(0x45,0,0x454948580557155614132301),(0x67,0,0x674948580557155614132301)] [] [(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x39,5,5,true,[9]),(0x68,7,7,true,[8]),(0x69,20,24,true,[8,9]),(0x78,16,17,true,[3,8]),(0x79,20,24,true,[8,9]),(0x89,9,9,false,[4])]
    (by decide +kernel) ⟨d1290 lb,d1267 lb,d1289 lb,d1291 lb,d1292 lb,trivial⟩

theorem d900 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3848580557155614132301 :=
  GapBounds.node lb full 0x3848580557155614132301 2 [(0x25,0x7867342312,0x252434480447264656341201),(0x46,0x45,0x384858044746155614132301),(0x47,0x6745,0x384858044746155614132301),(0x49,0,0x493848580557155614132301),(0x67,0x675747,0x387847044546155614132301),(0x69,0x89785747362513,0x697949344804474656341201),(0x79,0x8978685747362513,0x697949344804474656341201)] [] [(0x34,4,4,false,[]),(0x36,7,7,true,[6]),(0x37,16,17,true,[7]),(0x39,16,17,true,[9])]
    (by decide +kernel) ⟨d1129 lb,d1266 lb,d1266 lb,d1289 lb,d1229 lb,d1160 lb,d1160 lb,trivial⟩

theorem d899 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5625580557155614132301 :=
  GapBounds.node lb full 0x5625580557155614132301 3 [(0x47,0x78684523,0x481447344804474656341201),(0x48,0x684523,0x481447344804474656341201),(0x49,0x89786756,0x672669066816674514132301),(0x78,0,0x785625580557155614132301),(0x79,0x897968594923,0x481447344804474656341201),(0x89,0x8968594923,0x481447344804474656341201)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x39,0,18,true,[9]),(0x45,2,2,false,[4]),(0x46,7,7,true,[6]),(0x57,0,2,false,[]),(0x58,2,2,false,[]),(0x59,2,2,false,[5]),(0x67,18,19,true,[3,7]),(0x68,18,19,true,[3,8]),(0x69,18,19,true,[3,9])]
    (by decide +kernel) ⟨d1152 lb,d1152 lb,d1176 lb,d1288 lb,d1152 lb,d1152 lb,trivial⟩

theorem d898 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4525580557155614132301 :=
  GapBounds.node lb full 0x4525580557155614132301 3 [(0x67,0x5745362413,0x574549344804474656341201),(0x68,0x785745362413,0x574549344804474656341201),(0x69,0x89785745362413,0x574549344804474656341201),(0x78,0x78685745362413,0x574549344804474656341201),(0x79,0x8978685745362413,0x574549344804474656341201),(0x89,0x79685745362413,0x574549344804474656341201)] [] [(0x35,0,17,true,[5]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x39,0,17,true,[9]),(0x46,2,2,false,[4]),(0x47,2,2,false,[4]),(0x48,2,2,false,[]),(0x49,2,2,false,[4]),(0x56,7,7,true,[6]),(0x57,16,18,true,[3,7]),(0x58,16,18,true,[3,8]),(0x59,16,18,true,[3,9])]
    (by decide +kernel) ⟨d1156 lb,d1156 lb,d1156 lb,d1156 lb,d1156 lb,d1156 lb,trivial⟩

theorem d897 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4889450557155614132301 :=
  GapBounds.node lb full 0x4889450557155614132301 2 [(0x67,0,0x488967450557155614132301),(0x68,0x78,0x674669066816674514132301),(0x78,0x7868,0x674669066816674514132301)] [] [(0x35,8,8,true,[5]),(0x36,4,4,true,[6]),(0x37,4,4,true,[7]),(0x38,16,18,true,[5,8]),(0x39,4,4,true,[9]),(0x56,16,18,true,[3,6]),(0x57,16,18,true,[3,7]),(0x58,8,8,false,[]),(0x59,16,18,true,[3,9]),(0x69,18,24,true,[3,9]),(0x79,18,24,true,[3,9]),(0x89,0,4,false,[])]
    (by decide +kernel) ⟨d1287 lb,d1178 lb,d1178 lb,trivial⟩

theorem d896 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8967450557155614132301 :=
  GapBounds.node lb full 0x8967450557155614132301 2 [(0x37,0,0x893767450557155614132301),(0x48,0,0x488967450557155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[3,5]),(0x36,4,4,true,[6]),(0x39,4,4,true,[9]),(0x46,4,4,false,[4]),(0x47,0,0,false,[]),(0x49,0,0,false,[4]),(0x56,16,18,true,[3,6]),(0x57,16,18,true,[3,7]),(0x59,16,18,true,[3,9]),(0x69,18,24,true,[3,9]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1283 lb,d1287 lb,trivial⟩

theorem d895 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7867450557155614132301 :=
  GapBounds.node lb full 0x7867450557155614132301 2 [(0x38,0,0x387867450557155614132301),(0x47,0,0x477867450557155614132301),(0x58,0,0x587867450557155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[3,5]),(0x36,4,4,true,[6]),(0x39,16,18,true,[5,9]),(0x46,4,4,false,[4]),(0x49,0,0,false,[4]),(0x56,16,18,true,[3,6]),(0x59,16,18,true,[3,9]),(0x69,21,22,true,[8,9])]
    (by decide +kernel) ⟨d1284 lb,d1285 lb,d1286 lb,trivial⟩

theorem d894 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6867450557155614132301 :=
  GapBounds.node lb full 0x6867450557155614132301 2 [(0x37,0,0x683767450557155614132301),(0x38,0x78,0x683767450557155614132301)] [] [(0x26,16,18,true,[3,5]),(0x34,4,4,false,[]),(0x35,16,18,true,[3,5]),(0x39,16,18,true,[5,9]),(0x46,16,18,true,[3,5]),(0x47,0,0,false,[]),(0x48,0,1,false,[]),(0x49,0,0,false,[4]),(0x57,16,18,true,[3,7]),(0x58,16,18,true,[3,8]),(0x59,16,18,true,[3,9]),(0x78,8,8,false,[6]),(0x79,21,22,true,[8,9]),(0x89,21,22,true,[7,9])]
    (by decide +kernel) ⟨d1282 lb,d1282 lb,trivial⟩

theorem d893 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3767450557155614132301 :=
  GapBounds.node lb full 0x3767450557155614132301 2 [(0x38,0x786756453424,0x685878044546155614132301),(0x39,0x89786756453424,0x685878044546155614132301),(0x68,0,0x683767450557155614132301),(0x69,0x89,0x683767450557155614132301),(0x89,0,0x893767450557155614132301)] [] [(0x34,0,1,false,[3]),(0x35,16,18,true,[5]),(0x36,16,18,true,[5]),(0x46,4,4,false,[4]),(0x48,0,0,false,[4]),(0x49,0,0,false,[4]),(0x56,16,18,true,[6]),(0x58,16,18,true,[8]),(0x59,16,18,true,[9])]
    (by decide +kernel) ⟨d1237 lb,d1237 lb,d1282 lb,d1282 lb,d1283 lb,trivial⟩

theorem d892 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3979894746155614132301 :=
  GapBounds.node lb full 0x3979894746155614132301 0 [(4,0,0x397989044746155614132301),(0x24,0x1202,0x397989044746155614132301),(0x35,0,0x353979894746155614132301),(0x48,0x69584537251303,0x892449044827264656341201)] [(0x36,0x897957231202,0x7848270447264656341201)] [(0x37,16,18,true,[6]),(0x57,5,5,false,[5]),(0x67,7,7,false,[4])]
    (by decide +kernel) ⟨d1273 lb,d1273 lb,d1281 lb,d1108 lb,trivial⟩

theorem d891 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7948894746155614132301 :=
  GapBounds.node lb full 0x7948894746155614132301 0 [(0x36,0,0x794889473646155614132301),(0x39,0x69584537251303,0x892449044827264656341201),(0x69,0x2313,0x377869794889474656341201),(0x78,0,0x787948894746155614132301)] [] [(0x35,5,5,false,[]),(0x37,5,5,true,[7]),(0x38,5,5,true,[8]),(0x57,5,5,false,[5]),(0x58,5,5,false,[5]),(0x59,20,21,true,[6,9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8])]
    (by decide +kernel) ⟨d1217 lb,d1108 lb,d1175 lb,d1280 lb,trivial⟩

theorem d890 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6979584746155614132301 :=
  GapBounds.node lb full 0x6979584746155614132301 0 [(4,0x8979694536251302,0x473449482778244656341201),(5,0x896756362512,0x470779482778265624341201),(0x24,0x8979694536231205,0x473449482778244656341201),(0x25,0x896756361505,0x470779482778265624341201),(0x36,0x786856251203,0x676949482778244656341201),(0x45,0x8967574536251303,0x487807792778244656341201),(0x57,0x896736251303,0x470779482778244656341201)] [] [(0x38,4,4,true,[8]),(0x68,20,21,true,[8])]
    (by decide +kernel) ⟨d1099 lb,d1084 lb,d1099 lb,d1084 lb,d1100 lb,d1104 lb,d1101 lb,trivial⟩

theorem d889 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5779584746155614132301 :=
  GapBounds.node lb full 0x5779584746155614132301 0 [(4,0x8968563625,0x177978344804474656341201),(0x24,0x89685636251505,0x177978344804474656341201),(0x36,0x895737251303,0x122728480447264656341201),(0x39,0x6937251303,0x288949044827264656341201),(0x69,0x896736251303,0x470779482778244656341201)] [] [(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x67,7,7,false,[4]),(0x68,8,8,false,[]),(0x78,9,9,false,[]),(0x79,8,8,false,[]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1166 lb,d1166 lb,d1122 lb,d1110 lb,d1101 lb,trivial⟩

theorem d888 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7978584746155614132301 :=
  GapBounds.node lb full 0x7978584746155614132301 0 [(4,0,0x797858044746155614132301),(5,0x45,0x797858044746155614132301),(0x24,0x1202,0x797858044746155614132301),(0x25,0x451202,0x797858044746155614132301),(0x36,0,0x797858473646155614132301),(0x38,0,0x793878584746155614132301),(0x39,0,0x397978584746155614132301),(0x45,0,0x795847784546155614132301),(0x68,0,0x796878584746155614132301),(0x69,0,0x697978584746155614132301)] [] [(7,16,18,true,[3,6]),(0x27,16,18,true,[3,6]),(0x47,16,18,true,[3,6]),(0x57,16,18,true,[3,6]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1272 lb,d1272 lb,d1272 lb,d1272 lb,d1216 lb,d1276 lb,d1278 lb,d1240 lb,d1277 lb,d1279 lb,trivial⟩

theorem d887 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6878584746155614132301 :=
  GapBounds.node lb full 0x6878584746155614132301 0 [(4,0x5747,0x680558784546155614132301),(5,0x57,0x680558784546155614132301),(0x24,0x57471202,0x680558784546155614132301),(0x25,0x571202,0x680558784546155614132301),(0x36,0,0x387858473646155614132301),(0x45,0x674536251303,0x470779482778244656341201),(0x79,0,0x796878584746155614132301)] [] [(0x37,16,18,true,[7]),(0x39,16,18,true,[9]),(0x67,7,7,false,[4]),(0x69,20,21,true,[9])]
    (by decide +kernel) ⟨d1247 lb,d1247 lb,d1247 lb,d1247 lb,d1215 lb,d1101 lb,d1277 lb,trivial⟩

theorem d886 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3878584746155614132301 :=
  GapBounds.node lb full 0x3878584746155614132301 0 [(4,0,0x387858044746155614132301),(5,0x45,0x387858044746155614132301),(0x24,0x1202,0x387858044746155614132301),(0x25,0x451202,0x387858044746155614132301),(0x36,0,0x387858473646155614132301),(0x39,0,0x393878584746155614132301),(0x45,0x89694537251303,0x288949044827264656341201),(0x79,0,0x793878584746155614132301)] [] [(0x37,16,18,true,[6]),(0x67,7,7,false,[4]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1271 lb,d1271 lb,d1271 lb,d1271 lb,d1215 lb,d1275 lb,d1110 lb,d1276 lb,trivial⟩

theorem d885 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989044746155614132301 :=
  GapBounds.node lb full 0x7989044746155614132301 2 [(0x36,0x897969584736251403,0x377869794889474656341201),(0x39,0,0x397989044746155614132301),(0x45,0,0x798945044746155614132301),(0x69,0,0x697989044746155614132301)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x37,5,5,true,[7]),(0x46,0,0,false,[]),(0x47,7,7,false,[4]),(0x49,0,0,false,[]),(0x57,5,5,false,[5]),(0x59,0,0,true,[9]),(0x67,7,7,false,[])]
    (by decide +kernel) ⟨d1175 lb,d1273 lb,d1261 lb,d1274 lb,trivial⟩

theorem d884 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8958044746155614132301 :=
  GapBounds.node lb full 0x8958044746155614132301 2 [(0x25,0x79685747362513,0x577978344804474656341201),(0x36,0x78452313,0x794934480447264656341201),(0x39,0x786945372312,0x288949044827264656341201),(0x45,0x7856463625,0x791449344804474656341201),(0x69,0x8979675646362512,0x470779482778265624341201)] [] [(0x34,4,4,false,[]),(0x37,5,5,true,[7]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,21,22,true,[6,9]),(0x67,7,7,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1167 lb,d1135 lb,d1110 lb,d1155 lb,d1084 lb,trivial⟩

theorem d883 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7858044746155614132301 :=
  GapBounds.node lb full 0x7858044746155614132301 2 [(0x25,0,0x782558044746155614132301),(0x36,0x89452313,0x794934480447264656341201),(0x38,0,0x387858044746155614132301),(0x45,0x8956463625,0x791449344804474656341201),(0x49,0,0x495878044546155614132301),(0x68,0x5747,0x680558784546155614132301),(0x79,0,0x797858044746155614132301)] [] [(0x34,4,4,false,[]),(0x37,16,18,true,[6,7]),(0x39,16,18,true,[6,9]),(0x46,0,0,false,[]),(0x47,7,7,false,[4]),(0x48,0,0,false,[]),(0x67,7,7,false,[]),(0x69,7,7,true,[9]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1264 lb,d1135 lb,d1271 lb,d1155 lb,d1236 lb,d1247 lb,d1272 lb,trivial⟩

theorem d882 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4958044746155614132301 :=
  GapBounds.node lb full 0x4958044746155614132301 2 [(0x24,0,0x244958044746155614132301),(0x25,0,0x492558044746155614132301),(0x36,0x7968,0x385847044546155614132301),(0x45,0,0x454958044746155614132301),(0x78,0,0x495878044546155614132301),(0x79,0,0x794958044746155614132301),(0x89,0,0x894958044746155614132301)] [] [(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x39,5,5,true,[9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1267 lb,d1263 lb,d1226 lb,d1268 lb,d1236 lb,d1269 lb,d1270 lb,trivial⟩

theorem d881 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4858044746155614132301 :=
  GapBounds.node lb full 0x4858044746155614132301 2 [(0x24,0,0x582447044546155614132301),(0x25,0,0x482558044746155614132301),(0x36,0,0x364858044746155614132301),(0x38,0,0x384858044746155614132301),(0x45,0x6756,0x680667466816674514132301),(0x79,0x8968572313,0x797849344804474656341201)] [] [(0x34,0,0,false,[3]),(0x37,5,5,true,[7]),(0x39,16,18,true,[6,9]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x49,0,0,false,[4]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,21,22,true,[6,8]),(0x89,21,22,true,[6,9])]
    (by decide +kernel) ⟨d1220 lb,d1262 lb,d1265 lb,d1266 lb,d1187 lb,d1158 lb,trivial⟩

theorem d880 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2558044746155614132301 :=
  GapBounds.node lb full 0x2558044746155614132301 3 [(0x36,0x342312,0x252434480447264656341201),(0x48,0,0x482558044746155614132301),(0x49,0,0x492558044746155614132301),(0x57,0x7845,0x482558044746155614132301),(0x59,0x7845,0x492558044746155614132301),(0x78,0,0x782558044746155614132301),(0x79,0x89786857362513,0x577978344804474656341201),(0x89,0x79685747362513,0x577978344804474656341201)] [] [(0x34,4,4,false,[]),(0x35,5,5,false,[]),(0x37,5,5,true,[7]),(0x38,4,4,true,[8]),(0x39,16,18,true,[6,9]),(0x45,0,0,false,[4]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x56,2,2,false,[]),(0x58,2,2,false,[]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1129 lb,d1262 lb,d1263 lb,d1262 lb,d1263 lb,d1264 lb,d1167 lb,d1167 lb,trivial⟩

theorem d879 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8945044746155614132301 :=
  GapBounds.node lb full 0x8945044746155614132301 2 [(0x24,0,0x892445044746155614132301),(0x36,0,0x894504473646155614132301),(0x48,0,0x488945044746155614132301),(0x49,0x7856463625,0x791449344804474656341201),(0x57,0,0x895745044746155614132301),(0x59,0,0x598945044746155614132301),(0x69,0,0x698945044746155614132301),(0x79,0,0x798945044746155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,18,true,[5,6]),(0x37,5,5,true,[7]),(0x39,4,4,true,[9]),(0x47,0,0,false,[]),(0x56,0,0,false,[]),(0x67,7,7,false,[])]
    (by decide +kernel) ⟨d1252 lb,d1214 lb,d1258 lb,d1155 lb,d1256 lb,d1259 lb,d1260 lb,d1261 lb,trivial⟩

theorem d878 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5845044746155614132301 :=
  GapBounds.node lb full 0x5845044746155614132301 2 [(0x24,0,0x582445044746155614132301),(0x25,0x7858,0x255745044746155614132301),(0x36,0,0x584504473646155614132301),(0x38,0,0x385845044746155614132301),(0x45,0x6756,0x680667466816674514132301),(0x49,0x6756,0x680667466816674514132301),(0x79,0x896857472313,0x797849344804474656341201)] [] [(0x34,0,0,false,[3]),(0x37,5,5,true,[7]),(0x39,16,17,true,[8,9]),(0x47,0,0,false,[]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,16,17,true,[3,8]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1251 lb,d1253 lb,d1213 lb,d1257 lb,d1187 lb,d1187 lb,d1158 lb,trivial⟩

theorem d877 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5745044746155614132301 :=
  GapBounds.node lb full 0x5745044746155614132301 2 [(0x24,0,0x572445044746155614132301),(0x25,0,0x255745044746155614132301),(0x36,0,0x574504473646155614132301),(0x37,0,0x375745044746155614132301),(0x48,0x786756,0x680667466816674514132301),(0x49,0x786756,0x680667466816674514132301),(0x58,0,0x585745044746155614132301),(0x59,0x89,0x585745044746155614132301),(0x89,0,0x895745044746155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,17,true,[5,7]),(0x38,16,17,true,[7,8]),(0x39,16,17,true,[7,9]),(0x45,0,0,false,[]),(0x56,0,0,false,[]),(0x67,16,17,true,[3,7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,16,17,true,[3,8]),(0x79,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1250 lb,d1253 lb,d1212 lb,d1254 lb,d1187 lb,d1187 lb,d1255 lb,d1255 lb,d1256 lb,trivial⟩

theorem d876 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4845044746155614132301 :=
  GapBounds.node lb full 0x4845044746155614132301 2 [(0x36,0x3412,0x252434480447264656341201),(0x57,0x786756,0x680667466816674514132301),(0x58,0x6756,0x680667466816674514132301),(0x59,0x896756,0x680667466816674514132301),(0x78,0x8956463625,0x791449344804474656341201),(0x79,0x56463625,0x791449344804474656341201),(0x89,0x7856463625,0x791449344804474656341201)] [] [(0x35,16,18,true,[5,6]),(0x37,5,5,true,[7]),(0x38,16,18,true,[6,8]),(0x39,16,18,true,[6,9]),(0x56,0,0,false,[]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1129 lb,d1187 lb,d1187 lb,d1187 lb,d1155 lb,d1155 lb,d1155 lb,trivial⟩

theorem d875 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2445044746155614132301 :=
  GapBounds.node lb full 0x2445044746155614132301 3 [(0x36,0x23,0x144734480447264656341201),(0x47,0,0x472445044746155614132301),(0x57,0,0x572445044746155614132301),(0x58,0,0x582445044746155614132301),(0x59,0x89,0x582445044746155614132301),(0x78,0x78685745362413,0x454778344804474656341201),(0x79,0x8978685745362413,0x454778344804474656341201),(0x89,0,0x892445044746155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5,6]),(0x37,5,5,true,[7]),(0x38,16,18,true,[6,8]),(0x39,16,18,true,[6,9]),(0x45,2,2,false,[]),(0x46,2,2,false,[]),(0x48,2,2,false,[4]),(0x49,2,2,false,[4]),(0x56,0,0,false,[]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1131 lb,d1249 lb,d1250 lb,d1251 lb,d1251 lb,d1164 lb,d1164 lb,d1252 lb,trivial⟩

theorem d874 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6968784546155614132301 :=
  GapBounds.node lb full 0x6968784546155614132301 0 [(4,0x675746,0x595878066816674514132301),(6,0x69572313,0x684778344804474656341201),(0x24,0x6757461202,0x595878066816674514132301),(0x26,0x69572301,0x684778344804474656341201),(0x39,0x5746251203,0x676949482778244656341201),(0x46,0x5745,0x565958786816674514132301),(0x47,0x79564536251303,0x470779482778244656341201)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x49,4,4,false,[4]),(0x59,21,23,true,[9])]
    (by decide +kernel) ⟨d1186 lb,d1165 lb,d1186 lb,d1165 lb,d1100 lb,d1205 lb,d1101 lb,trivial⟩

theorem d873 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6858784546155614132301 :=
  GapBounds.node lb full 0x6858784546155614132301 0 [(4,0,0x685878044546155614132301),(5,0,0x680558784546155614132301),(0x24,0x1202,0x685878044546155614132301),(0x25,0x1202,0x680558784546155614132301),(0x36,0x8968251303,0x682829794804474656341201),(0x47,0x674536251303,0x470779482778244656341201)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x39,16,18,true,[9]),(0x45,4,4,false,[4]),(0x49,4,4,false,[4]),(0x59,4,5,false,[4,5]),(0x69,20,21,true,[9])]
    (by decide +kernel) ⟨d1237 lb,d1247 lb,d1237 lb,d1247 lb,d1171 lb,d1101 lb,trivial⟩

theorem d872 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3858784546155614132301 :=
  GapBounds.node lb full 0x3858784546155614132301 0 [(4,0,0x385878044546155614132301),(5,0,0x380558784546155614132301),(0x24,0x1202,0x385878044546155614132301),(0x25,0x1202,0x380558784546155614132301),(0x36,0x8968251303,0x682829794804474656341201),(0x39,0,0x393858784546155614132301),(0x47,0x89694537251303,0x288949044827264656341201)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[6]),(0x45,4,4,false,[4]),(0x49,4,4,false,[4]),(0x59,4,5,false,[4,5]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1235 lb,d1245 lb,d1235 lb,d1245 lb,d1171 lb,d1248 lb,d1110 lb,trivial⟩

theorem d871 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x558784546155614132301 :=
  GapBounds.node lb full 0x558784546155614132301 2 [(0x24,0,0x255878044546155614132301),(0x36,0,0x55878453646155614132301),(0x38,0,0x380558784546155614132301),(0x47,0x8956463625,0x791449344804474656341201),(0x59,0,0x590558784546155614132301),(0x68,0,0x680558784546155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5,6]),(0x39,16,18,true,[6,9]),(0x45,4,4,false,[4]),(0x49,4,4,false,[4]),(0x56,0,0,false,[]),(0x58,0,0,false,[]),(0x69,16,18,true,[3,9]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1234 lb,d1211 lb,d1245 lb,d1155 lb,d1246 lb,d1247 lb,trivial⟩

theorem d870 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7947784546155614132301 :=
  GapBounds.node lb full 0x7947784546155614132301 0 [(0x36,0,0x794778453646155614132301),(0x39,0,0x397947784546155614132301),(0x58,0,0x795847784546155614132301),(0x59,0,0x597947784546155614132301),(0x68,0x7969564536251303,0x470779482778244656341201),(0x69,0,0x697947784546155614132301),(0x89,0,0x897947784546155614132301)] [] [(7,16,18,true,[3,6]),(0x27,16,18,true,[3,6]),(0x35,7,7,true,[5]),(0x38,4,4,true,[8])]
    (by decide +kernel) ⟨d1210 lb,d1241 lb,d1240 lb,d1242 lb,d1101 lb,d1243 lb,d1244 lb,trivial⟩

theorem d869 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5847784546155614132301 :=
  GapBounds.node lb full 0x5847784546155614132301 0 [(5,0x8956463625,0x791449344804474656341201),(0x25,0x89564636251505,0x791449344804474656341201),(0x36,0x8945352501,0x794934480447264656341201),(0x38,0x89694537251303,0x288949044827264656341201),(0x68,0x674536251303,0x470779482778244656341201),(0x79,0,0x795847784546155614132301)] [] [(0x35,16,18,true,[5,6]),(0x37,16,18,true,[6,7]),(0x39,16,18,true,[6,9]),(0x57,4,5,false,[5]),(0x59,4,5,false,[5]),(0x67,7,7,false,[]),(0x69,7,7,true,[9]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1155 lb,d1155 lb,d1135 lb,d1110 lb,d1101 lb,d1240 lb,trivial⟩

theorem d868 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4889574546155614132301 :=
  GapBounds.node lb full 0x4889574546155614132301 0 [(5,0x45,0x588957044546155614132301),(0x25,0x451202,0x588957044546155614132301),(0x36,0x695635,0x398967466816674514132301),(0x37,0x79694538251303,0x288949044827264656341201),(0x69,0x894536251303,0x470779482778244656341201)] [] [(0x38,16,18,true,[6,8]),(0x39,4,4,true,[9]),(0x67,7,7,false,[5]),(0x68,8,8,false,[]),(0x78,8,8,false,[]),(0x79,20,21,true,[6,9]),(0x89,4,5,false,[])]
    (by decide +kernel) ⟨d1233 lb,d1233 lb,d1191 lb,d1110 lb,d1101 lb,trivial⟩

theorem d867 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3837574546155614132301 :=
  GapBounds.node lb full 0x3837574546155614132301 0 [(4,0x6747372513,0x782434480447264656341201),(5,0x675745372513,0x782434480447264656341201),(0x24,0x67574537231505,0x782434480447264656341201),(0x25,0x674737231505,0x782434480447264656341201),(0x34,0x8979694535251303,0x288949044827264656341201),(0x35,0x89796935251303,0x288949044827264656341201),(0x68,0,0x683837574546155614132301),(0x89,0,0x893837574546155614132301)] [] [(0x48,4,4,false,[]),(0x49,4,4,false,[4]),(0x69,16,18,true,[9])]
    (by decide +kernel) ⟨d1130 lb,d1130 lb,d1130 lb,d1130 lb,d1110 lb,d1110 lb,d1238 lb,d1239 lb,trivial⟩

theorem d866 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5878044546155614132301 :=
  GapBounds.node lb full 0x5878044546155614132301 2 [(0x25,0,0x255878044546155614132301),(0x36,0x45,0x487804453646155614132301),(0x38,0,0x385878044546155614132301),(0x49,0,0x495878044546155614132301),(0x68,0,0x685878044546155614132301)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5,6]),(0x39,16,18,true,[6,9]),(0x45,4,4,false,[4]),(0x46,0,0,false,[]),(0x48,0,0,false,[]),(0x59,4,5,false,[5]),(0x69,16,18,true,[3,9]),(0x89,0,0,true,[9])]
    (by decide +kernel) ⟨d1234 lb,d1209 lb,d1235 lb,d1236 lb,d1237 lb,trivial⟩

theorem d865 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8957044546155614132301 :=
  GapBounds.node lb full 0x8957044546155614132301 2 [(0x25,0,0x892557044546155614132301),(0x36,0x452313,0x894734480447264656341201),(0x37,0x89796949392513,0x782434480447264656341201),(0x49,0x78,0x795847044546155614132301),(0x58,0,0x588957044546155614132301),(0x69,0x896945362512,0x470779482778265624341201)] [] [(0x34,4,4,false,[]),(0x39,4,4,true,[9]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x67,7,7,false,[5]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1232 lb,d1132 lb,d1130 lb,d1228 lb,d1233 lb,d1084 lb,trivial⟩

theorem d864 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2557044546155614132301 :=
  GapBounds.node lb full 0x2557044546155614132301 3 [(0x36,0x23,0x144734480447264656341201),(0x37,0x6747372312,0x252434480447264656341201),(0x45,0,0x452557044546155614132301),(0x48,0x78,0x255847044546155614132301),(0x49,0x8978,0x255847044546155614132301),(0x58,0x7845,0x255847044546155614132301),(0x59,0x897845,0x255847044546155614132301),(0x89,0,0x892557044546155614132301)] [] [(0x34,4,4,false,[]),(0x35,7,7,false,[]),(0x38,16,18,true,[6,8]),(0x39,16,18,true,[6,9]),(0x46,0,0,false,[]),(0x47,0,0,false,[]),(0x56,2,2,false,[]),(0x57,2,2,false,[]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9]),(0x78,20,21,true,[6,8]),(0x79,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1131 lb,d1129 lb,d1231 lb,d1224 lb,d1224 lb,d1224 lb,d1224 lb,d1232 lb,trivial⟩

theorem d863 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7847044546155614132301 :=
  GapBounds.node lb full 0x7847044546155614132301 2 [(0x24,0x79695845362413,0x894549344804474656341201),(0x36,0,0x487804453646155614132301),(0x38,0,0x387847044546155614132301),(0x59,0x89,0x795847044546155614132301),(0x68,0,0x687847044546155614132301)] [] [(0x35,16,17,true,[5,8]),(0x39,16,17,true,[8,9]),(0x58,16,17,true,[3,8]),(0x69,16,18,true,[3,9]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1157 lb,d1209 lb,d1229 lb,d1228 lb,d1230 lb,trivial⟩

theorem d862 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5847044546155614132301 :=
  GapBounds.node lb full 0x5847044546155614132301 2 [(0x24,0,0x582447044546155614132301),(0x25,0,0x255847044546155614132301),(0x36,0,0x365847044546155614132301),(0x38,0,0x385847044546155614132301),(0x45,0,0x455847044546155614132301),(0x79,0,0x795847044546155614132301)] [] [(0x37,16,18,true,[6,7]),(0x39,16,18,true,[6,9]),(0x67,16,18,true,[3,7]),(0x68,8,8,false,[5]),(0x69,16,18,true,[3,9]),(0x78,20,21,true,[6,8]),(0x89,20,21,true,[6,9])]
    (by decide +kernel) ⟨d1220 lb,d1224 lb,d1225 lb,d1226 lb,d1227 lb,d1228 lb,trivial⟩

theorem d861 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5747044546155614132301 :=
  GapBounds.node lb full 0x5747044546155614132301 2 [(0x24,0,0x572447044546155614132301),(0x25,0,0x255747044546155614132301),(0x36,0,0x365747044546155614132301),(0x37,0,0x375747044546155614132301),(0x89,0x79685746,0x797869066816674514132301)] [] [(0x35,16,17,true,[5,7]),(0x38,16,17,true,[7,8]),(0x39,16,17,true,[7,9]),(0x58,4,5,false,[5]),(0x59,4,5,false,[5]),(0x67,16,17,true,[3,7]),(0x68,16,18,true,[3,8]),(0x69,16,18,true,[3,9]),(0x78,16,17,true,[3,8]),(0x79,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1219 lb,d1221 lb,d1222 lb,d1223 lb,d1180 lb,trivial⟩

theorem d860 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2447044546155614132301 :=
  GapBounds.node lb full 0x2447044546155614132301 3 [(0x36,0x23,0x144734480447264656341201),(0x45,0,0x452447044546155614132301),(0x48,0x785645362413,0x574549344804474656341201),(0x49,0x89785645362413,0x574549344804474656341201),(0x57,0,0x572447044546155614132301),(0x58,0,0x582447044546155614132301),(0x59,0x89,0x582447044546155614132301),(0x78,0x79695845362413,0x894549344804474656341201),(0x79,0x8979695845362413,0x894549344804474656341201),(0x89,0x79685746,0x782669066816674514132301)] [] [(0x34,4,4,false,[]),(0x35,7,7,true,[5]),(0x37,16,18,true,[6,7]),(0x38,16,18,true,[6,8]),(0x39,16,18,true,[6,9]),(0x46,16,18,true,[3,6]),(0x47,2,2,false,[]),(0x67,2,2,true,[7]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1131 lb,d1218 lb,d1156 lb,d1156 lb,d1219 lb,d1220 lb,d1220 lb,d1157 lb,d1157 lb,d1177 lb,trivial⟩

theorem d859 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989473646155614132301 :=
  GapBounds.node lb full 0x7989473646155614132301 0 [(4,0x897969584736251403,0x377869794889474656341201),(0x24,0x897869584736241305,0x377869794889474656341201),(0x48,0,0x794889473646155614132301)] [(0x39,0x897957231202,0x7848270447264656341201)] [(0x35,5,5,false,[]),(0x37,16,18,true,[7]),(0x57,5,5,false,[5]),(0x59,20,21,true,[9])]
    (by decide +kernel) ⟨d1175 lb,d1175 lb,d1217 lb,trivial⟩

theorem d858 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4889473646155614132301 :=
  GapBounds.node lb full 0x4889473646155614132301 0 [(0x57,0x695635,0x398967466816674514132301),(0x59,0x8979574737251303,0x122728480447264656341201),(0x79,0,0x794889473646155614132301)] [] [(0x35,5,5,false,[]),(0x37,8,8,true,[7]),(0x38,16,18,true,[8]),(0x39,4,4,true,[9]),(0x58,5,5,false,[5]),(0x78,8,8,false,[]),(0x89,7,7,false,[])]
    (by decide +kernel) ⟨d1191 lb,d1122 lb,d1217 lb,trivial⟩

theorem d857 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7958473646155614132301 :=
  GapBounds.node lb full 0x7958473646155614132301 0 [(4,0x89452313,0x784934480447264656341201),(5,0x2313,0x794934480447264656341201),(0x24,0x89452301,0x784934480447264656341201),(0x25,0x2301,0x794934480447264656341201),(0x39,0x786856251203,0x676949482778244656341201),(0x45,0x897868564636271505,0x377968784804474656341201),(0x57,0x895737251303,0x122728480447264656341201)] [] [(0x38,16,18,true,[8]),(0x89,20,21,true,[9])]
    (by decide +kernel) ⟨d1134 lb,d1135 lb,d1134 lb,d1135 lb,d1100 lb,d1169 lb,d1122 lb,trivial⟩

theorem d856 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7858473646155614132301 :=
  GapBounds.node lb full 0x7858473646155614132301 0 [(4,0x89452313,0x794934480447264656341201),(5,0x892313,0x794934480447264656341201),(0x24,0x89452301,0x794934480447264656341201),(0x25,0x892301,0x794934480447264656341201),(0x38,0,0x387858473646155614132301),(0x45,0x8945352501,0x794934480447264656341201),(0x79,0,0x797858473646155614132301)] [] [(0x37,16,18,true,[7]),(0x39,16,18,true,[9]),(0x89,20,21,true,[9])]
    (by decide +kernel) ⟨d1135 lb,d1135 lb,d1135 lb,d1135 lb,d1215 lb,d1135 lb,d1216 lb,trivial⟩

theorem d855 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4558473646155614132301 :=
  GapBounds.node lb full 0x4558473646155614132301 0 [(5,0x3412,0x252434480447264656341201),(0x25,0x3401,0x252434480447264656341201),(0x78,0x8945352501,0x794934480447264656341201),(0x79,0x897868564636271505,0x377968784804474656341201),(0x89,0x7968564636271505,0x377968784804474656341201)] [] [(0x35,16,18,true,[5]),(0x37,8,8,true,[7]),(0x38,7,7,true,[8]),(0x39,16,18,true,[9]),(0x57,8,8,false,[]),(0x58,7,7,false,[]),(0x59,4,5,false,[5])]
    (by decide +kernel) ⟨d1129 lb,d1129 lb,d1135 lb,d1169 lb,d1169 lb,trivial⟩

theorem d854 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8904473646155614132301 :=
  GapBounds.node lb full 0x8904473646155614132301 2 [(0x45,0,0x894504473646155614132301),(0x49,0x782313,0x794934480447264656341201),(0x57,0x452313,0x894734480447264656341201),(0x59,0x78452313,0x794934480447264656341201),(0x79,0x897969584736251403,0x377869794889474656341201)] [] [(0x34,16,18,true,[4]),(0x35,5,5,false,[]),(0x37,16,18,true,[7]),(0x39,4,4,true,[9]),(0x47,0,0,false,[])]
    (by decide +kernel) ⟨d1214 lb,d1135 lb,d1132 lb,d1135 lb,d1175 lb,trivial⟩

theorem d853 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4504473646155614132301 :=
  GapBounds.node lb full 0x4504473646155614132301 2 [(0x24,0x23,0x144734480447264656341201),(0x48,0x3412,0x252434480447264656341201),(0x49,0x3412,0x252434480447264656341201),(0x57,0,0x574504473646155614132301),(0x58,0,0x584504473646155614132301),(0x59,0x89,0x584504473646155614132301),(0x78,0x786857362513,0x684778344804474656341201),(0x79,0x89786857362513,0x684778344804474656341201),(0x89,0,0x894504473646155614132301)] [] [(0x34,0,0,false,[3]),(0x35,16,18,true,[5]),(0x37,16,18,true,[7]),(0x38,16,18,true,[8]),(0x39,16,18,true,[9]),(0x47,0,0,false,[])]
    (by decide +kernel) ⟨d1131 lb,d1129 lb,d1129 lb,d1212 lb,d1213 lb,d1213 lb,d1165 lb,d1165 lb,d1214 lb,trivial⟩

theorem d852 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5878453646155614132301 :=
  GapBounds.node lb full 0x5878453646155614132301 0 [(4,0x45,0x487804453646155614132301),(5,0,0x55878453646155614132301),(0x24,0x451202,0x487804453646155614132301),(0x25,0x1202,0x55878453646155614132301),(0x38,0x8968251303,0x682829794804474656341201),(0x47,0x8945352501,0x794934480447264656341201)] [] [(0x34,4,4,false,[]),(0x35,16,18,true,[5]),(0x39,16,18,true,[9]),(0x45,4,4,false,[4]),(0x49,4,4,false,[4]),(0x59,4,5,false,[4,5]),(0x89,20,21,true,[9])]
    (by decide +kernel) ⟨d1209 lb,d1211 lb,d1209 lb,d1211 lb,d1171 lb,d1135 lb,trivial⟩

theorem d851 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4778453646155614132301 :=
  GapBounds.node lb full 0x4778453646155614132301 0 [(0x58,0x8945352501,0x794934480447264656341201),(0x59,0x8978695635,0x398967466816674514132301),(0x79,0,0x794778453646155614132301),(0x89,0x89795739251303,0x477928480447264656341201)] [] [(0x35,16,18,true,[5]),(0x37,16,18,true,[7]),(0x38,4,4,true,[8]),(0x39,16,18,true,[9]),(0x57,7,7,false,[]),(0x78,4,5,false,[])]
    (by decide +kernel) ⟨d1135 lb,d1191 lb,d1210 lb,d1128 lb,trivial⟩

theorem d850 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8957453646155614132301 :=
  GapBounds.node lb full 0x8957453646155614132301 0 [(4,0x452313,0x894734480447264656341201),(5,0x2313,0x894734480447264656341201),(0x24,0x452301,0x894734480447264656341201),(0x25,0x2301,0x894734480447264656341201),(0x48,0x695635,0x398967466816674514132301),(0x58,0x69564635,0x398967466816674514132301)] [] [(0x34,4,4,false,[]),(0x37,16,18,true,[7]),(0x39,4,4,true,[9]),(0x49,4,4,false,[4]),(0x79,20,21,true,[9])]
    (by decide +kernel) ⟨d1132 lb,d1132 lb,d1132 lb,d1132 lb,d1191 lb,d1191 lb,trivial⟩

theorem d849 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7804453646155614132301 :=
  GapBounds.node lb full 0x7804453646155614132301 2 [(0x48,0,0x487804453646155614132301),(0x49,0x89782313,0x894734480447264656341201),(0x58,0x45,0x487804453646155614132301),(0x59,0x8978452313,0x894734480447264656341201),(0x89,0x897969584736251403,0x377869794889474656341201)] [] [(0x34,16,18,true,[4]),(0x35,16,18,true,[5]),(0x38,4,4,true,[8]),(0x39,16,18,true,[9]),(0x45,0,0,false,[])]
    (by decide +kernel) ⟨d1209 lb,d1132 lb,d1209 lb,d1132 lb,d1175 lb,trivial⟩

theorem d848 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5759177989674514132301 :=
  GapBounds.node lb full 0x5759177989674514132301 0 [(5,0,0x55759177989674514132301),(0x25,0x1202,0x55759177989674514132301)] [(0x37,0x7845251203,0x6949482778244656341201)] [(0x35,16,18,true,[5])]
    (by decide +kernel) ⟨d1208 lb,d1208 lb,trivial⟩

theorem d847 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3739177989674514132301 :=
  GapBounds.node lb full 0x3739177989674514132301 0 [(0x34,0,0x343739177989674514132301)] [(0x57,0x78453412,0x6949482778265624341201)] [(0x35,16,18,true,[5])]
    (by decide +kernel) ⟨d1207 lb,trivial⟩

theorem d846 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3639798916674514132301 :=
  GapBounds.node lb full 0x3639798916674514132301 0 [(0x34,0,0x343639798916674514132301),(0x38,0x7967594835251303,0x892449044827264656341201)] [(0x56,0x68563412,0x6949482778244656341201)] [(0x35,6,6,false,[]),(0x37,6,6,false,[3]),(0x57,16,18,true,[7]),(0x67,16,18,true,[5])]
    (by decide +kernel) ⟨d1206 lb,d1108 lb,trivial⟩

theorem d845 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5979786816674514132301 :=
  GapBounds.node lb full 0x5979786816674514132301 0 [(6,0x8979695946362512,0x470779482778265624341201),(0x26,0x8979695946361505,0x470779482778265624341201),(0x46,0x897969564536251303,0x470779482778244656341201)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x35,6,6,true,[5]),(0x38,16,18,false,[7]),(0x47,16,18,true,[3]),(0x58,9,9,false,[7])]
    (by decide +kernel) ⟨d1084 lb,d1084 lb,d1101 lb,trivial⟩

theorem d844 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3979786816674514132301 :=
  GapBounds.node lb full 0x3979786816674514132301 0 [(6,0x8979695645392312,0x470779482778265624341201),(0x26,0x8979695645391303,0x470779482778265624341201),(0x46,0x694539251303,0x780779277846265624341201)] [] [(7,16,18,true,[5]),(0x27,16,18,true,[5]),(0x35,6,6,true,[5]),(0x38,9,9,false,[7]),(0x47,16,18,true,[5]),(0x58,16,18,false,[7])]
    (by decide +kernel) ⟨d1084 lb,d1084 lb,d1079 lb,trivial⟩

theorem d843 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7958786816674514132301 :=
  GapBounds.node lb full 0x7958786816674514132301 0 [(6,0x79695946362512,0x470779482778265624341201),(0x26,0x79695946361505,0x470779482778265624341201),(0x46,0x7969564536251303,0x470779482778244656341201)] [] [(7,16,18,true,[3]),(0x27,16,18,true,[3]),(0x35,6,6,true,[5]),(0x39,16,18,false,[7]),(0x47,16,18,true,[3]),(0x59,22,23,true,[9])]
    (by decide +kernel) ⟨d1084 lb,d1084 lb,d1101 lb,trivial⟩

theorem d842 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5958786816674514132301 :=
  GapBounds.node lb full 0x5958786816674514132301 0 [(5,0,0x55958786816674514132301),(6,0,0x595878066816674514132301),(0x25,0x1202,0x55958786816674514132301),(0x26,0x1202,0x595878066816674514132301),(0x39,0,0x395958786816674514132301),(0x46,0x794536251303,0x470779482778244656341201),(0x56,0,0x565958786816674514132301)] [] [(0x37,4,4,true,[7]),(0x79,16,18,true,[3])]
    (by decide +kernel) ⟨d1203 lb,d1186 lb,d1203 lb,d1186 lb,d1204 lb,d1101 lb,d1205 lb,trivial⟩

theorem d841 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7938786816674514132301 :=
  GapBounds.node lb full 0x7938786816674514132301 0 [(6,0x79695645392312,0x470779482778265624341201),(0x26,0x79695645391303,0x470779482778265624341201),(0x46,0x89694539251303,0x780779277846265624341201)] [] [(7,16,18,true,[5]),(0x27,16,18,true,[5]),(0x35,6,6,true,[5]),(0x39,22,23,true,[9]),(0x47,16,18,true,[5]),(0x59,16,18,false,[7])]
    (by decide +kernel) ⟨d1084 lb,d1084 lb,d1079 lb,trivial⟩

theorem d840 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3938786816674514132301 :=
  GapBounds.node lb full 0x3938786816674514132301 0 [(6,0,0x393878066816674514132301),(0x26,0x1202,0x393878066816674514132301),(0x34,0,0x343938786816674514132301),(0x36,0,0x363938786816674514132301),(0x46,0,0x393878466816674514132301),(0x59,0,0x593938786816674514132301)] [] [(0x57,16,18,true,[7]),(0x79,16,18,true,[5])]
    (by decide +kernel) ⟨d1184 lb,d1184 lb,d1200 lb,d1201 lb,d1199 lb,d1202 lb,trivial⟩

theorem d839 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7978466816674514132301 :=
  GapBounds.node lb full 0x7978466816674514132301 0 [(0x38,0x89694539251303,0x780779277846265624341201),(0x39,0x694539251303,0x780779277846265624341201),(0x58,0x7969564536251303,0x470779482778244656341201),(0x59,0x897969564536251303,0x470779482778244656341201)] [] [(7,16,18,true,[3,5]),(0x27,16,18,true,[3,5]),(0x35,6,6,true,[5]),(0x36,16,18,true,[5,6]),(0x56,6,6,false,[]),(0x68,5,5,false,[]),(0x69,22,23,true,[8,9]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1079 lb,d1079 lb,d1101 lb,d1101 lb,trivial⟩

theorem d838 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3878466816674514132301 :=
  GapBounds.node lb full 0x3878466816674514132301 0 [(0x36,0,0x363878466816674514132301),(0x39,0,0x393878466816674514132301),(0x69,0,0x387869466816674514132301),(0x79,0x89694539251303,0x780779277846265624341201)] [] [(0x35,6,6,true,[5]),(0x37,16,18,true,[5]),(0x56,6,6,false,[]),(0x57,16,18,true,[7]),(0x59,16,18,true,[9]),(0x67,4,6,false,[6])]
    (by decide +kernel) ⟨d1198 lb,d1199 lb,d1193 lb,d1079 lb,trivial⟩

theorem d837 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7969466816674514132301 :=
  GapBounds.node lb full 0x7969466816674514132301 0 [(6,0x7959362512,0x232747794804474656341201),(0x26,0x7959361505,0x232747794804474656341201),(0x39,0,0x397969466816674514132301),(0x59,0,0x597969466816674514132301),(0x78,0,0x797869466816674514132301)] [] [(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x57,16,18,true,[3,7]),(0x58,16,18,true,[3,8]),(0x89,20,21,true,[5,9])]
    (by decide +kernel) ⟨d1172 lb,d1172 lb,d1196 lb,d1197 lb,d1194 lb,trivial⟩

theorem d836 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7869466816674514132301 :=
  GapBounds.node lb full 0x7869466816674514132301 0 [(6,0x8978,0x890667466816674514132301),(0x26,0x89781202,0x890667466816674514132301),(0x38,0,0x387869466816674514132301),(0x39,0,0x783969466816674514132301),(0x58,0x79564536251303,0x470779482778244656341201),(0x79,0,0x797869466816674514132301),(0x89,0,0x897869466816674514132301)] [] [(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x57,16,18,true,[3,7]),(0x59,16,18,true,[3,9])]
    (by decide +kernel) ⟨d1188 lb,d1188 lb,d1193 lb,d1192 lb,d1101 lb,d1194 lb,d1195 lb,trivial⟩

theorem d835 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3969466816674514132301 :=
  GapBounds.node lb full 0x3969466816674514132301 0 [(6,0x89786757473712,0x252434480447264656341201),(0x26,0x89786757473701,0x252434480447264656341201),(0x37,0x79,0x393767466816674514132301),(0x38,0x8978,0x393767466816674514132301),(0x78,0,0x783969466816674514132301)] [] [(0x35,16,18,true,[5]),(0x57,8,8,true,[7]),(0x58,16,18,true,[8])]
    (by decide +kernel) ⟨d1129 lb,d1129 lb,d1189 lb,d1189 lb,d1192 lb,trivial⟩

theorem d834 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8967466816674514132301 :=
  GapBounds.node lb full 0x8967466816674514132301 0 [(6,0,0x890667466816674514132301),(0x26,0x1202,0x890667466816674514132301),(0x37,0x897869564939271505,0x377968784804474656341201),(0x39,0,0x398967466816674514132301),(0x59,0x89564536251303,0x470779482778244656341201)] [] [(0x35,6,6,true,[5]),(0x36,16,18,true,[5,6]),(0x56,6,6,false,[]),(0x57,8,8,true,[7]),(0x69,5,5,false,[]),(0x79,22,23,true,[7,9])]
    (by decide +kernel) ⟨d1188 lb,d1188 lb,d1169 lb,d1191 lb,d1101 lb,trivial⟩

theorem d833 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7867466816674514132301 :=
  GapBounds.node lb full 0x7867466816674514132301 0 [(6,0x897959362512,0x232747794804474656341201),(0x26,0x897959361505,0x232747794804474656341201),(0x38,0,0x387867466816674514132301),(0x58,0x796736251303,0x477978284804474656341201)] [] [(0x35,6,6,true,[5]),(0x36,16,18,true,[5,6]),(0x37,4,4,true,[7]),(0x39,16,18,true,[5,9]),(0x56,6,6,false,[]),(0x57,16,18,true,[3,7]),(0x59,16,18,true,[3,9]),(0x67,5,5,false,[]),(0x69,4,6,false,[6]),(0x79,22,23,true,[8,9])]
    (by decide +kernel) ⟨d1172 lb,d1172 lb,d1190 lb,d1151 lb,trivial⟩

theorem d832 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3767466816674514132301 :=
  GapBounds.node lb full 0x3767466816674514132301 0 [(6,0x6757473712,0x252434480447264656341201),(0x26,0x6757473701,0x252434480447264656341201),(0x38,0x78564535271505,0x377968784804474656341201),(0x39,0,0x393767466816674514132301),(0x89,0x897869564939271505,0x377968784804474656341201)] [] [(0x35,8,8,true,[5]),(0x36,16,18,true,[5]),(0x56,6,6,false,[]),(0x58,16,18,true,[8]),(0x59,16,18,true,[9]),(0x68,5,5,false,[]),(0x69,4,6,false,[6])]
    (by decide +kernel) ⟨d1129 lb,d1129 lb,d1169 lb,d1189 lb,d1169 lb,trivial⟩

theorem d831 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x667466816674514132301 :=
  GapBounds.node lb full 0x667466816674514132301 2 [(0x37,0x6757473712,0x252434480447264656341201),(0x68,0,0x680667466816674514132301),(0x69,0x89,0x680667466816674514132301),(0x78,0x897959362512,0x232747794804474656341201),(0x79,0x7959362512,0x232747794804474656341201),(0x89,0,0x890667466816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,16,18,true,[5,6]),(0x38,4,4,true,[8]),(0x39,16,18,true,[5,9]),(0x56,16,18,true,[3,6]),(0x57,8,8,true,[7]),(0x58,16,18,true,[3,8]),(0x59,16,18,true,[3,9]),(0x67,0,0,false,[])]
    (by decide +kernel) ⟨d1129 lb,d1187 lb,d1187 lb,d1172 lb,d1172 lb,d1188 lb,trivial⟩

theorem d830 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7978066816674514132301 :=
  GapBounds.node lb full 0x7978066816674514132301 2 [(0x38,0x79695645392312,0x470779482778265624341201),(0x39,0x8979695645392312,0x470779482778265624341201),(0x58,0x79695946362512,0x470779482778265624341201),(0x59,0x8979695946362512,0x470779482778265624341201)] [] [(0x27,16,18,true,[3,5]),(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x47,16,18,true,[3,5]),(0x56,16,18,true,[3,6]),(0x68,0,0,false,[]),(0x69,0,1,false,[]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1084 lb,d1084 lb,d1084 lb,d1084 lb,trivial⟩

theorem d829 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5878066816674514132301 :=
  GapBounds.node lb full 0x5878066816674514132301 2 [(0x56,0,0x565878066816674514132301),(0x59,0,0x595878066816674514132301),(0x69,0,0x587869066816674514132301),(0x79,0x79695946362512,0x470779482778265624341201)] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x39,16,18,true,[9]),(0x57,16,18,true,[3]),(0x67,0,1,false,[])]
    (by decide +kernel) ⟨d1185 lb,d1186 lb,d1179 lb,d1084 lb,trivial⟩

theorem d828 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3878066816674514132301 :=
  GapBounds.node lb full 0x3878066816674514132301 2 [(0x36,0x78675847352513,0x782434480447264656341201),(0x39,0,0x393878066816674514132301),(0x69,0x796859482313,0x894734480447264656341201),(0x79,0x79695645392312,0x470779482778265624341201)] [] [(0x35,6,6,true,[5]),(0x37,16,18,true,[5]),(0x56,16,18,true,[6]),(0x57,16,18,true,[7]),(0x59,16,18,true,[9]),(0x67,0,1,false,[])]
    (by decide +kernel) ⟨d1130 lb,d1184 lb,d1132 lb,d1084 lb,trivial⟩

theorem d827 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7969066816674514132301 :=
  GapBounds.node lb full 0x7969066816674514132301 2 [(0x26,0x89,0x782669066816674514132301),(0x39,0,0x397969066816674514132301),(0x46,0x7959362512,0x232747794804474656341201),(0x59,0,0x597969066816674514132301),(0x78,0,0x797869066816674514132301)] [] [(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x57,16,18,true,[3,7]),(0x58,16,18,true,[3,8]),(0x89,16,17,true,[3,9])]
    (by decide +kernel) ⟨d1177 lb,d1182 lb,d1172 lb,d1183 lb,d1180 lb,trivial⟩

theorem d826 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7869066816674514132301 :=
  GapBounds.node lb full 0x7869066816674514132301 2 [(0x26,0,0x782669066816674514132301),(0x38,0x796859482313,0x894734480447264656341201),(0x46,0x89786958493928,0x891447344804474656341201),(0x58,0,0x587869066816674514132301),(0x79,0,0x797869066816674514132301),(0x89,0,0x897869066816674514132301)] [] [(0x35,6,6,true,[5]),(0x37,4,4,true,[7]),(0x39,4,4,true,[9]),(0x57,16,18,true,[3,7]),(0x59,16,18,true,[3,9])]
    (by decide +kernel) ⟨d1177 lb,d1132 lb,d1153 lb,d1179 lb,d1180 lb,d1181 lb,trivial⟩

theorem d825 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4669066816674514132301 :=
  GapBounds.node lb full 0x4669066816674514132301 2 [(0x67,0,0x674669066816674514132301),(0x68,0x78,0x674669066816674514132301),(0x78,0x89786958493928,0x891447344804474656341201),(0x79,0x7959362512,0x232747794804474656341201),(0x89,0x897859362512,0x232747794804474656341201)] [] [(0x35,6,6,true,[5]),(0x36,16,18,true,[5,6]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x39,4,4,true,[9]),(0x56,9,9,false,[]),(0x57,8,8,true,[7]),(0x58,9,9,true,[8]),(0x59,16,18,true,[3,9]),(0x69,5,5,false,[])]
    (by decide +kernel) ⟨d1178 lb,d1178 lb,d1153 lb,d1172 lb,d1172 lb,trivial⟩

theorem d824 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2669066816674514132301 :=
  GapBounds.node lb full 0x2669066816674514132301 3 [(0x67,0,0x672669066816674514132301),(0x68,0x78,0x672669066816674514132301),(0x78,0,0x782669066816674514132301),(0x79,0x89,0x782669066816674514132301),(0x89,0x8979,0x782669066816674514132301)] [] [(0x35,6,6,true,[5]),(0x36,6,6,false,[]),(0x37,4,4,true,[7]),(0x38,4,4,true,[8]),(0x39,4,4,true,[9]),(0x56,16,18,true,[3,6]),(0x57,8,8,true,[7]),(0x58,9,9,true,[8]),(0x59,2,2,true,[9]),(0x69,2,2,false,[])]
    (by decide +kernel) ⟨d1176 lb,d1176 lb,d1177 lb,d1177 lb,d1177 lb,trivial⟩

theorem d823 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7923277989474656341201 :=
  GapBounds.node lb full 0x7923277989474656341201 0 [] [] [(4,16,24,true,[7]),(0x14,16,24,true,[7]),(0x36,7,7,false,[4]),(0x37,3,3,false,[]),(0x48,16,24,true,[7]),(0x67,16,24,false,[4])]
    (by decide +kernel) trivial

theorem d822 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6923277989474656341201 :=
  GapBounds.node lb full 0x6923277989474656341201 0 [] [] [(4,16,24,true,[7]),(0x14,16,24,true,[7]),(0x36,16,21,true,[7]),(0x48,16,24,true,[7]),(0x67,16,24,false,[4])]
    (by decide +kernel) trivial

theorem d821 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6723277989474656341201 :=
  GapBounds.node lb full 0x6723277989474656341201 0 [] [] [(4,16,24,true,[9]),(0x14,16,24,true,[9]),(0x36,16,19,true,[6]),(0x39,3,3,false,[]),(0x48,16,24,true,[9]),(0x69,16,24,false,[4])]
    (by decide +kernel) trivial

theorem d820 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3778794889474656341201 :=
  GapBounds.node lb full 0x3778794889474656341201 0 [(0x26,0x574734271401,0x892449044827264656341201),(0x29,0x3424,0x498937792778265624341201),(0x69,0,0x377869794889474656341201)] [] [(0x27,16,19,true,[6,7]),(0x28,3,3,true,[8]),(0x67,7,7,false,[]),(0x68,16,19,true,[2,8]),(0x78,3,3,false,[]),(0x79,3,3,false,[])]
    (by decide +kernel) ⟨d1108 lb,d1095 lb,d1175 lb,trivial⟩

theorem d819 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2978794889474656341201 :=
  GapBounds.node lb full 0x2978794889474656341201 0 [(0x26,0x78584737251301,0x798924270447264656341201),(0x37,0x3424,0x498937792778265624341201),(0x57,0x3524,0x498937792778265624341201)] [(7,0x6857352412,0x3906691668785614132301),(0x17,0x685735241202,0x3906691668785614132301)] [(0x27,7,7,false,[2]),(0x28,16,7,false,[7]),(0x67,7,7,false,[]),(0x68,19,21,true,[8])]
    (by decide +kernel) ⟨d1116 lb,d1095 lb,d1095 lb,trivial⟩

theorem d818 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x778794889474656341201 :=
  GapBounds.node lb full 0x778794889474656341201 1 [(0x26,0x4727,0x892449044827264656341201),(0x69,0x78692812,0x477928480447264656341201)] [(0x29,0x6857352412,0x3906691668785614132301)] [(0x27,16,19,true,[6,7]),(0x28,16,19,true,[6,8]),(0x67,16,19,true,[2,7]),(0x68,0,0,true,[8]),(0x78,0,0,false,[]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1108 lb,d1128 lb,trivial⟩

theorem d817 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7869794889474656341201 :=
  GapBounds.node lb full 0x7869794889474656341201 0 [(7,0x78692812,0x477928480447264656341201),(0x17,0x7869281202,0x477928480447264656341201),(0x26,0x78584737251301,0x798924270447264656341201),(0x37,0,0x377869794889474656341201),(0x57,0x4535,0x377869794889474656341201)] [] [(0x27,7,7,false,[2]),(0x28,16,24,true,[8]),(0x67,7,7,false,[]),(0x68,19,21,true,[8])]
    (by decide +kernel) ⟨d1128 lb,d1128 lb,d1116 lb,d1175 lb,d1175 lb,trivial⟩

theorem d816 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6923298927474656341201 :=
  GapBounds.node lb full 0x6923298927474656341201 0 [] [] [(4,16,24,true,[7]),(0x14,16,24,true,[7]),(0x36,16,21,true,[7]),(0x48,8,8,true,[7]),(0x67,8,8,false,[8])]
    (by decide +kernel) trivial

theorem d815 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6769894804474656341201 :=
  GapBounds.node lb full 0x6769894804474656341201 1 [(0x16,0x89682912,0x244928270447264656341201),(0x27,0,0x276769894804474656341201),(0x34,0x89796959392914,0x490779482778265624341201),(0x45,0x89796959492914,0x490779482778265624341201)] [] [(0x26,16,17,true,[6])]
    (by decide +kernel) ⟨d1117 lb,d1174 lb,d1085 lb,d1085 lb,trivial⟩

theorem d814 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2747794804474656341201 :=
  GapBounds.node lb full 0x2747794804474656341201 1 [(0x23,0,0x232747794804474656341201),(0x25,0x35,0x232747794804474656341201),(0x67,0,0x672747794804474656341201),(0x79,0x8927,0x477978284804474656341201)] [] [(0x26,16,19,true,[6,7]),(0x28,9,9,false,[]),(0x29,0,0,false,[]),(0x68,7,7,true,[8]),(0x69,0,0,true,[9]),(0x89,16,17,true,[7,9])]
    (by decide +kernel) ⟨d1172 lb,d1172 lb,d1173 lb,d1151 lb,trivial⟩

theorem d813 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4729794804474656341201 :=
  GapBounds.node lb full 0x4729794804474656341201 1 [(0x27,0x8924,0x470779482778244656341201),(0x28,0,0x472829794804474656341201)] [] [(0x26,0,0,true,[6]),(0x67,19,21,true,[7]),(0x68,7,7,true,[8]),(0x78,9,9,false,[])]
    (by decide +kernel) ⟨d1101 lb,d1170 lb,trivial⟩

theorem d812 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2829794804474656341201 :=
  GapBounds.node lb full 0x2829794804474656341201 1 [(0x23,0x896857493923,0x782434480447264656341201),(0x25,0x89796859473723,0x782434480447264656341201),(0x34,0x896857,0x297834480447264656341201),(0x45,0x8968574737,0x297834480447264656341201),(0x47,0,0x472829794804474656341201),(0x68,0,0x682829794804474656341201)] [] [(0x26,19,21,true,[6])]
    (by decide +kernel) ⟨d1130 lb,d1130 lb,d1137 lb,d1137 lb,d1170 lb,d1171 lb,trivial⟩

theorem d811 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4779784804474656341201 :=
  GapBounds.node lb full 0x4779784804474656341201 1 [(0x26,0x894727,0x288949044827264656341201),(0x28,0x24,0x487807792778244656341201),(0x37,0x8947372917,0x791449344804474656341201),(0x57,0x8947352917,0x791449344804474656341201),(0x68,0x574535,0x377968784804474656341201)] [] [(0x27,16,17,true,[7,8]),(0x29,16,17,true,[8,9]),(0x67,16,19,true,[2,7]),(0x69,0,0,true,[9]),(0x79,0,0,false,[]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1110 lb,d1104 lb,d1155 lb,d1155 lb,d1169 lb,trivial⟩

theorem d810 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3779784804474656341201 :=
  GapBounds.node lb full 0x3779784804474656341201 1 [(0x26,0x89573727,0x288949044827264656341201),(0x28,0x473424,0x487807792778265624341201),(0x45,0x45,0x577978344804474656341201),(0x47,0x8947372917,0x791449344804474656341201),(0x68,0,0x377968784804474656341201)] [] [(0x27,16,17,true,[7,8]),(0x29,3,3,true,[9]),(0x67,7,7,false,[]),(0x69,0,0,true,[9]),(0x78,3,3,false,[]),(0x79,3,3,false,[]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1110 lb,d1089 lb,d1167 lb,d1155 lb,d1169 lb,trivial⟩

theorem d809 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1779784804474656341201 :=
  GapBounds.node lb full 0x1779784804474656341201 2 [(0x26,0x892712,0x288949044827264656341201),(0x28,0x472412,0x487807792778244656341201),(0x34,0,0x177978344804474656341201),(0x45,0x4535,0x177978344804474656341201),(0x68,0,0x177968784804474656341201)] [] [(0x27,9,9,false,[]),(0x29,16,17,true,[8,9]),(0x67,0,0,true,[7]),(0x69,0,0,true,[9]),(0x78,2,2,false,[]),(0x79,2,2,false,[]),(0x89,2,2,true,[9])]
    (by decide +kernel) ⟨d1110 lb,d1104 lb,d1166 lb,d1166 lb,d1168 lb,trivial⟩

theorem d808 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7968784804474656341201 :=
  GapBounds.node lb full 0x7968784804474656341201 1 [(0x17,0,0x177968784804474656341201),(0x26,0x8978681202,0x676949482778244656341201),(0x34,0x68472817,0x784934480447264656341201),(0x37,0,0x377968784804474656341201),(0x45,0x6847372817,0x784934480447264656341201),(0x47,0x574535,0x377968784804474656341201),(0x57,0x35,0x377968784804474656341201)] [] [(0x29,16,17,true,[9]),(0x69,19,21,true,[9])]
    (by decide +kernel) ⟨d1168 lb,d1100 lb,d1134 lb,d1169 lb,d1134 lb,d1169 lb,d1169 lb,trivial⟩

theorem d807 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7928784804474656341201 :=
  GapBounds.node lb full 0x7928784804474656341201 1 [(0x17,0x472412,0x487807792778244656341201),(0x26,0x8978681202,0x676949482778244656341201),(0x34,0x7949291202,0x473449482778244656341201),(0x37,0x473424,0x487807792778265624341201),(0x45,0x79594535291202,0x473449482778244656341201),(0x47,0x24,0x487807792778244656341201),(0x57,0x57473524,0x487807792778265624341201)] [] [(0x29,16,17,true,[9]),(0x69,0,0,true,[9])]
    (by decide +kernel) ⟨d1104 lb,d1100 lb,d1099 lb,d1089 lb,d1099 lb,d1104 lb,d1089 lb,trivial⟩

theorem d806 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7978344804474656341201 :=
  GapBounds.node lb full 0x7978344804474656341201 1 [(0x17,0,0x177978344804474656341201),(0x26,0,0x797834480447264656341201),(0x28,0x7949291202,0x473449482778244656341201),(0x47,0x8947372917,0x791449344804474656341201),(0x49,0,0x797849344804474656341201),(0x57,0,0x577978344804474656341201),(0x68,0x68472817,0x784934480447264656341201)] [] [(0x24,16,17,true,[4,8]),(0x29,3,3,true,[9]),(0x46,0,0,false,[]),(0x48,3,3,false,[]),(0x69,0,0,true,[9]),(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1166 lb,d1139 lb,d1099 lb,d1155 lb,d1158 lb,d1167 lb,d1134 lb,trivial⟩

theorem d805 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6878344804474656341201 :=
  GapBounds.node lb full 0x6878344804474656341201 1 [(0x26,0x897868341202,0x694549482778265624341201),(0x47,0,0x684778344804474656341201),(0x49,0x68572817,0x784934480447264656341201),(0x79,0x68472817,0x784934480447264656341201)] [] [(0x24,16,17,true,[4]),(0x27,16,17,true,[7]),(0x29,16,17,true,[9]),(0x46,19,21,true,[6]),(0x67,7,7,false,[]),(0x69,19,21,true,[9])]
    (by decide +kernel) ⟨d1082 lb,d1165 lb,d1134 lb,d1134 lb,trivial⟩

theorem d804 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4778344804474656341201 :=
  GapBounds.node lb full 0x4778344804474656341201 1 [(0x14,0,0x144778344804474656341201),(0x26,0,0x477834480447264656341201),(0x28,0x291202,0x473449482778244656341201),(0x45,0,0x454778344804474656341201),(0x49,0x8947372917,0x791449344804474656341201),(0x68,0,0x684778344804474656341201),(0x79,0x47,0x797849344804474656341201)] [] [(0x24,0,0,false,[2]),(0x27,16,17,true,[7,8]),(0x29,16,17,true,[8,9]),(0x46,0,0,false,[]),(0x67,19,21,true,[7,8]),(0x69,19,21,true,[8,9]),(0x78,3,3,false,[]),(0x89,16,17,true,[2,9])]
    (by decide +kernel) ⟨d1163 lb,d1138 lb,d1099 lb,d1164 lb,d1155 lb,d1165 lb,d1158 lb,trivial⟩

theorem d803 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2878344804474656341201 :=
  GapBounds.node lb full 0x2878344804474656341201 1 [(0x26,0x897868341202,0x694549482778265624341201),(0x47,0x291202,0x473449482778244656341201),(0x49,0x6857,0x784934480447264656341201),(0x79,0x7949291202,0x473449482778244656341201)] [] [(0x24,16,17,true,[4]),(0x27,16,17,true,[7]),(0x29,16,17,true,[9]),(0x46,0,0,false,[]),(0x67,7,7,false,[]),(0x69,19,21,true,[9])]
    (by decide +kernel) ⟨d1082 lb,d1099 lb,d1134 lb,d1099 lb,trivial⟩

theorem d802 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8949344804474656341201 :=
  GapBounds.node lb full 0x8949344804474656341201 1 [(0x14,0x78,0x791449344804474656341201),(0x26,0x78,0x794934480447264656341201),(0x29,0,0x298949344804474656341201),(0x45,0,0x894549344804474656341201),(0x69,0,0x698949344804474656341201),(0x78,0,0x797849344804474656341201)] [] [(0x27,8,8,true,[7]),(0x28,16,17,true,[8,9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x79,16,17,true,[2,9])]
    (by decide +kernel) ⟨d1155 lb,d1135 lb,d1161 lb,d1157 lb,d1162 lb,d1158 lb,trivial⟩

theorem d801 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7949344804474656341201 :=
  GapBounds.node lb full 0x7949344804474656341201 1 [(0x14,0,0x791449344804474656341201),(0x26,0,0x794934480447264656341201),(0x29,0,0x297949344804474656341201),(0x45,0x8945352615,0x781449344804474656341201),(0x69,0,0x697949344804474656341201),(0x78,0,0x797849344804474656341201)] [] [(0x27,16,25,true,[7,9]),(0x28,16,25,true,[8,9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x89,19,20,true,[6,9])]
    (by decide +kernel) ⟨d1155 lb,d1135 lb,d1159 lb,d1154 lb,d1160 lb,d1158 lb,trivial⟩

theorem d800 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7849344804474656341201 :=
  GapBounds.node lb full 0x7849344804474656341201 1 [(0x14,0,0x781449344804474656341201),(0x26,0,0x784934480447264656341201),(0x28,0x6857,0x784934480447264656341201),(0x45,0x45352615,0x781449344804474656341201),(0x47,0x685745352615,0x781449344804474656341201),(0x68,0x68572817,0x784934480447264656341201),(0x79,0,0x797849344804474656341201)] [] [(0x27,16,17,true,[7,8]),(0x29,16,17,true,[8,9]),(0x67,7,7,false,[]),(0x69,7,7,true,[9]),(0x89,16,17,true,[2,9])]
    (by decide +kernel) ⟨d1154 lb,d1134 lb,d1134 lb,d1154 lb,d1154 lb,d1134 lb,d1158 lb,trivial⟩

theorem d799 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4549344804474656341201 :=
  GapBounds.node lb full 0x4549344804474656341201 1 [(0x26,0x3424,0x252434480447264656341201),(0x57,0,0x574549344804474656341201),(0x58,0x7945352615,0x481447344804474656341201),(0x78,0x45352615,0x781449344804474656341201),(0x79,0x8945352615,0x781449344804474656341201),(0x89,0,0x894549344804474656341201)] [] [(0x25,16,21,true,[5,6]),(0x27,8,8,true,[7]),(0x28,16,21,true,[6,8]),(0x29,5,5,true,[9]),(0x56,0,0,false,[]),(0x59,5,5,false,[]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,7,7,true,[9])]
    (by decide +kernel) ⟨d1129 lb,d1156 lb,d1152 lb,d1154 lb,d1154 lb,d1157 lb,trivial⟩

theorem d798 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2949344804474656341201 :=
  GapBounds.node lb full 0x2949344804474656341201 1 [] [] [(0x14,16,21,true,[6,9]),(0x26,7,7,true,[6]),(0x27,16,25,true,[7,9]),(0x28,16,17,true,[8,9]),(0x45,5,5,true,[9]),(0x67,7,7,false,[]),(0x68,7,7,true,[8]),(0x69,5,5,false,[5]),(0x78,16,17,true,[8,9]),(0x79,5,5,false,[5]),(0x89,5,5,false,[5])]
    (by decide +kernel) trivial

theorem d797 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1449344804474656341201 :=
  GapBounds.node lb full 0x1449344804474656341201 2 [(0x26,0x2412,0x252434480447264656341201),(0x47,0x8978,0x481447344804474656341201),(0x48,0x79,0x481447344804474656341201),(0x78,0,0x781449344804474656341201),(0x79,0,0x791449344804474656341201),(0x89,0x78,0x791449344804474656341201)] [] [(0x24,3,3,false,[]),(0x27,8,8,true,[7]),(0x28,16,21,true,[6,8]),(0x29,16,21,true,[6,9]),(0x46,7,7,true,[6]),(0x49,2,2,false,[]),(0x67,7,7,false,[]),(0x68,2,2,true,[8]),(0x69,2,2,true,[9])]
    (by decide +kernel) ⟨d1129 lb,d1152 lb,d1152 lb,d1154 lb,d1155 lb,d1155 lb,trivial⟩

theorem d796 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8947344804474656341201 :=
  GapBounds.node lb full 0x8947344804474656341201 1 [(0x14,0,0x891447344804474656341201),(0x26,0,0x894734480447264656341201),(0x48,0x48382918,0x891447344804474656341201),(0x69,0x692918,0x894734480447264656341201)] [] [(0x24,16,17,true,[4,9]),(0x27,8,8,true,[7]),(0x29,3,3,true,[9]),(0x46,0,0,false,[]),(0x49,3,3,false,[]),(0x67,0,21,true,[7]),(0x79,16,17,true,[2,9])]
    (by decide +kernel) ⟨d1153 lb,d1132 lb,d1153 lb,d1132 lb,trivial⟩

theorem d795 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x1447344804474656341201 :=
  GapBounds.node lb full 0x1447344804474656341201 2 [(0x26,0,0x144734480447264656341201),(0x48,0,0x481447344804474656341201),(0x49,0x89,0x481447344804474656341201),(0x89,0,0x891447344804474656341201)] [] [(0x24,3,4,false,[]),(0x27,8,8,true,[7]),(0x28,18,21,true,[6,8]),(0x29,18,21,true,[6,9]),(0x46,0,21,true,[6]),(0x47,2,2,false,[]),(0x67,2,2,true,[7]),(0x68,2,2,true,[8]),(0x69,0,21,true,[9]),(0x78,19,21,true,[6,8]),(0x79,19,21,true,[6,9])]
    (by decide +kernel) ⟨d1131 lb,d1152 lb,d1152 lb,d1153 lb,trivial⟩

theorem d794 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8979284804474656341201 :=
  GapBounds.node lb full 0x8979284804474656341201 1 [(0x34,0,0x897934284804474656341201),(0x45,0x4535,0x897934284804474656341201)] [(0x47,0,0x4729794804474656341201)] [(0x26,7,7,true,[6]),(0x28,16,17,true,[8]),(0x68,0,0,true,[8])]
    (by decide +kernel) ⟨d1147 lb,d1147 lb,trivial⟩

theorem d793 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4779284804474656341201 :=
  GapBounds.node lb full 0x4779284804474656341201 1 [(0x68,0,0x477968284804474656341201)] [(0x89,0,0x4729794804474656341201)] [(0x26,7,7,true,[6]),(0x27,16,17,true,[7,8]),(0x29,16,17,true,[8,9]),(0x67,16,19,true,[7,8]),(0x69,0,0,true,[9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1148 lb,trivial⟩

theorem d792 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7978284804474656341201 :=
  GapBounds.node lb full 0x7978284804474656341201 1 [(0x34,0,0x347978284804474656341201),(0x37,0,0x377978284804474656341201),(0x45,0x4535,0x347978284804474656341201),(0x47,0,0x477978284804474656341201),(0x57,0x35,0x377978284804474656341201)] [] [(0x26,7,7,true,[6]),(0x29,16,17,true,[9]),(0x69,0,0,true,[9])]
    (by decide +kernel) ⟨d1149 lb,d1150 lb,d1149 lb,d1151 lb,d1150 lb,trivial⟩

theorem d791 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7968284804474656341201 :=
  GapBounds.node lb full 0x7968284804474656341201 1 [(0x34,0,0x796834284804474656341201),(0x45,0x4535,0x796834284804474656341201),(0x47,0,0x477968284804474656341201)] [] [(0x26,16,17,true,[6]),(0x29,16,17,true,[9]),(0x69,0,0,true,[9])]
    (by decide +kernel) ⟨d1146 lb,d1146 lb,d1148 lb,trivial⟩

theorem d790 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7934284804474656341201 :=
  GapBounds.node lb full 0x7934284804474656341201 1 [(0x68,0,0x796834284804474656341201),(0x89,0,0x897934284804474656341201)] [] [(0x24,16,17,true,[4,8]),(0x26,7,7,true,[6]),(0x29,16,17,true,[8,9]),(0x46,0,0,false,[]),(0x49,18,21,true,[6,8]),(0x69,0,0,true,[9])]
    (by decide +kernel) ⟨d1146 lb,d1147 lb,trivial⟩

theorem d789 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6834284804474656341201 :=
  GapBounds.node lb full 0x6834284804474656341201 1 [(0x49,0,0x496834284804474656341201),(0x79,0,0x796834284804474656341201)] [] [(0x24,16,17,true,[4]),(0x26,16,17,true,[6]),(0x27,16,17,true,[7]),(0x29,16,17,true,[9]),(0x46,0,17,false,[]),(0x47,18,21,true,[6]),(0x67,16,19,true,[7]),(0x69,16,19,true,[9])]
    (by decide +kernel) ⟨d1145 lb,d1146 lb,trivial⟩

theorem d788 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8923242704474656341201 :=
  GapBounds.node lb full 0x8923242704474656341201 1 [] [] [(0x34,3,3,false,[]),(0x36,0,0,false,[]),(0x39,16,24,true,[7,9]),(0x46,8,8,true,[6,7]),(0x49,16,17,true,[7,9]),(0x67,8,8,false,[8]),(0x69,0,0,true,[9]),(0x79,8,8,false,[8])]
    (by decide +kernel) trivial

theorem d787 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6723242704474656341201 :=
  GapBounds.node lb full 0x6723242704474656341201 1 [] [] [(0x34,3,3,false,[]),(0x36,0,17,false,[]),(0x38,8,8,false,[3]),(0x39,9,9,false,[3]),(0x46,16,17,true,[6]),(0x48,8,8,false,[4]),(0x49,9,9,false,[4]),(0x68,8,8,false,[6]),(0x69,9,9,false,[6]),(0x89,8,8,false,[8])]
    (by decide +kernel) trivial

theorem d786 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3823242704474656341201 :=
  GapBounds.node lb full 0x3823242704474656341201 1 [] [] [(0x13,8,8,true,[7]),(0x35,8,8,true,[7]),(0x46,8,8,true,[6,7]),(0x48,16,17,true,[7,8]),(0x49,16,17,true,[7,9]),(0x67,8,8,false,[3]),(0x68,16,19,true,[7,8]),(0x69,16,19,true,[7,9]),(0x78,8,8,false,[3]),(0x79,8,8,false,[3]),(0x89,16,24,true,[7,9])]
    (by decide +kernel) trivial

theorem d785 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x427798947264656341201 :=
  GapBounds.node lb full 0x427798947264656341201 1 [(0x12,0x8978695846362412,0x33559232779896745341201),(0x23,0x89786958463614,0x33559232779896745341201),(0x24,0x89786958463614,0x33559232779896745341201),(0x25,0x89786958463614,0x33559232779896745341201),(0x28,0x89786958463614,0x33559232779896745341201),(0x79,0x5745,0x798924270447264656341201)] [] [(0x47,16,19,true,[7]),(0x49,0,0,false,[])]
    (by decide +kernel) ⟨d1098 lb,d1098 lb,d1098 lb,d1098 lb,d1098 lb,d1116 lb,trivial⟩

theorem d784 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x227798947264656341201 :=
  GapBounds.node lb full 0x227798947264656341201 1 [(0x14,0x8978695846362412,0x33559232779896745341201),(0x24,0x89786958463614,0x33559232779896745341201),(0x48,0x24,0x892449044827264656341201)] [(0x79,0x8979572312,0x7848270447264656341201)] [(0x27,0,0,false,[]),(0x29,0,0,false,[])]
    (by decide +kernel) ⟨d1098 lb,d1098 lb,d1108 lb,trivial⟩

theorem d783 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7879488947264656341201 :=
  GapBounds.node lb full 0x7879488947264656341201 0 [(7,0x4727,0x892449044827264656341201),(0x17,0x472701,0x892449044827264656341201),(0x27,0x241401,0x892449044827264656341201),(0x28,0,0x287879488947264656341201),(0x29,0x78584737251301,0x798924270447264656341201),(0x37,0x574734271401,0x892449044827264656341201),(0x57,0x57271401,0x892449044827264656341201)] [] []
    (by decide +kernel) ⟨d1108 lb,d1108 lb,d1108 lb,d1144 lb,d1116 lb,d1108 lb,d1108 lb,trivial⟩

theorem d782 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7928488947264656341201 :=
  GapBounds.node lb full 0x7928488947264656341201 0 [(2,0x7824,0x892449044827264656341201),(0x12,0x782401,0x892449044827264656341201),(0x23,0x78241401,0x892449044827264656341201),(0x25,0x78241401,0x892449044827264656341201),(0x27,0x78241401,0x892449044827264656341201),(0x89,0x785745351301,0x798924270447264656341201)] [] [(0x78,16,19,true,[8])]
    (by decide +kernel) ⟨d1108 lb,d1108 lb,d1108 lb,d1108 lb,d1108 lb,d1116 lb,trivial⟩

theorem d781 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4827298947264656341201 :=
  GapBounds.node lb full 0x4827298947264656341201 0 [(2,0x1202,0x484724298947264656341201),(0x12,0x12,0x484724298947264656341201),(0x23,0,0x484724298947264656341201),(0x25,0,0x484724298947264656341201),(0x28,0,0x484724298947264656341201),(0x79,0x5745351301,0x798924270447264656341201)] [] [(0x78,8,8,false,[]),(0x89,7,7,false,[])]
    (by decide +kernel) ⟨d1143 lb,d1143 lb,d1143 lb,d1143 lb,d1143 lb,d1116 lb,trivial⟩

theorem d780 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4724298947264656341201 :=
  GapBounds.node lb full 0x4724298947264656341201 0 [(0x48,0,0x484724298947264656341201)] [(4,0x89493423,0x3428480447264656341201),(0x14,0x8949342301,0x3428480447264656341201),(0x79,0x8979571302,0x7848270447264656341201)] [(0x49,7,7,false,[])]
    (by decide +kernel) ⟨d1143 lb,trivial⟩

theorem d779 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7989282747264656341201 :=
  GapBounds.node lb full 0x7989282747264656341201 0 [(4,0x5745,0x798924270447264656341201),(0x14,0x574501,0x798924270447264656341201),(0x48,0x5745351301,0x798924270447264656341201)] [(2,0x8979572312,0x7848270447264656341201),(0x12,0x897957231202,0x7848270447264656341201),(0x23,0x8979571302,0x7848270447264656341201),(0x24,0x8979571302,0x7848270447264656341201),(0x25,0x8979571302,0x7848270447264656341201),(0x28,0x8979571302,0x7848270447264656341201)] []
    (by decide +kernel) ⟨d1116 lb,d1116 lb,d1116 lb,trivial⟩

theorem d778 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4889282747264656341201 :=
  GapBounds.node lb full 0x4889282747264656341201 0 [(2,0,0x488902282747264656341201),(0x12,1,0x488902282747264656341201),(0x23,0x1201,0x488902282747264656341201),(0x25,0x1201,0x488902282747264656341201),(0x28,0x1201,0x488902282747264656341201),(0x79,0x5745351301,0x798924270447264656341201)] [] [(0x78,8,8,false,[2]),(0x89,7,7,false,[])]
    (by decide +kernel) ⟨d1142 lb,d1142 lb,d1142 lb,d1142 lb,d1142 lb,d1116 lb,trivial⟩

theorem d777 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8902282747264656341201 :=
  GapBounds.node lb full 0x8902282747264656341201 1 [(0x14,0x4712,0x890779277846265624341201),(0x24,0x47,0x890779277846265624341201),(0x48,0,0x488902282747264656341201)] [(0x79,0x8979572312,0x7848270447264656341201)] [(0x27,0,0,false,[]),(0x29,0,0,false,[])]
    (by decide +kernel) ⟨d1080 lb,d1080 lb,d1142 lb,trivial⟩

theorem d776 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2729890447264656341201 :=
  GapBounds.node lb full 0x2729890447264656341201 1 [(0x79,0x5745,0x798924270447264656341201)] [(0x12,0x8949342313,0x3428480447264656341201),(0x23,0x89493423,0x3428480447264656341201),(0x24,0x89493423,0x3428480447264656341201),(0x25,0x89493423,0x3428480447264656341201),(0x28,0x89493423,0x3428480447264656341201)] [(0x47,0,0,false,[]),(0x49,7,7,false,[])]
    (by decide +kernel) ⟨d1116 lb,trivial⟩

theorem d775 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4779480447264656341201 :=
  GapBounds.node lb full 0x4779480447264656341201 1 [(0x27,0,0x274779480447264656341201),(0x28,0,0x477928480447264656341201)] [] [(0x29,0,0,true,[9]),(0x78,9,9,false,[]),(0x79,0,0,false,[]),(0x89,19,21,true,[9])]
    (by decide +kernel) ⟨d1141 lb,d1128 lb,trivial⟩

theorem d774 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7978480447264656341201 :=
  GapBounds.node lb full 0x7978480447264656341201 1 [(0x17,0x892712,0x288949044827264656341201),(0x27,0x89,0x288949044827264656341201),(0x28,0x8978681202,0x676949482778244656341201),(0x29,0,0x297978480447264656341201),(0x34,0,0x797834480447264656341201),(0x37,0x89573727,0x288949044827264656341201),(0x45,0x4535,0x797834480447264656341201),(0x47,0x894727,0x288949044827264656341201),(0x57,0x895727,0x288949044827264656341201)] [] [(0x89,9,9,false,[7])]
    (by decide +kernel) ⟨d1110 lb,d1110 lb,d1100 lb,d1140 lb,d1139 lb,d1110 lb,d1139 lb,d1110 lb,d1110 lb,trivial⟩

theorem d773 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2778480447264656341201 :=
  GapBounds.node lb full 0x2778480447264656341201 1 [(0x12,0x8912,0x288949044827264656341201),(0x23,0x89,0x288949044827264656341201),(0x24,0x89,0x288949044827264656341201),(0x25,0x89,0x288949044827264656341201),(0x29,0x89,0x288949044827264656341201),(0x34,0,0x277834480447264656341201),(0x45,0x4535,0x277834480447264656341201),(0x78,0x8968261202,0x676949482778244656341201)] [] [(0x79,16,19,true,[9]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1110 lb,d1110 lb,d1110 lb,d1110 lb,d1110 lb,d1136 lb,d1136 lb,d1100 lb,trivial⟩

theorem d772 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8934480447264656341201 :=
  GapBounds.node lb full 0x8934480447264656341201 1 [(0x24,0x8979,0x782434480447264656341201),(0x27,0x7868473525,0x490779482778265624341201),(0x47,0,0x894734480447264656341201)] [] [(0x29,3,3,true,[9]),(0x49,3,3,false,[]),(0x79,16,17,true,[9])]
    (by decide +kernel) ⟨d1130 lb,d1085 lb,d1132 lb,trivial⟩

theorem d771 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7934480447264656341201 :=
  GapBounds.node lb full 0x7934480447264656341201 1 [(0x24,0x89,0x782434480447264656341201),(0x28,0,0x793428480447264656341201)] [] [(0x29,0,0,true,[9]),(0x48,3,3,false,[]),(0x49,19,21,true,[9]),(0x89,19,21,true,[9])]
    (by decide +kernel) ⟨d1130 lb,d1127 lb,trivial⟩

theorem d770 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7834480447264656341201 :=
  GapBounds.node lb full 0x7834480447264656341201 1 [(0x24,0,0x782434480447264656341201),(0x27,0,0x277834480447264656341201),(0x28,0x897868341202,0x694549482778265624341201),(0x29,0,0x297834480447264656341201),(0x47,0,0x477834480447264656341201),(0x49,0,0x784934480447264656341201),(0x79,0,0x797834480447264656341201)] [] [(0x48,3,3,false,[]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1130 lb,d1136 lb,d1082 lb,d1137 lb,d1138 lb,d1134 lb,d1139 lb,trivial⟩

theorem d769 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4934480447264656341201 :=
  GapBounds.node lb full 0x4934480447264656341201 1 [(0x14,0x2412,0x252434480447264656341201),(0x27,0,0x493448270447264656341201),(0x28,0x78,0x493448270447264656341201),(0x29,0,0x294934480447264656341201),(0x45,0x3424,0x252434480447264656341201),(0x78,0,0x784934480447264656341201),(0x79,0,0x794934480447264656341201),(0x89,0x78,0x794934480447264656341201)] [] []
    (by decide +kernel) ⟨d1129 lb,d1120 lb,d1120 lb,d1133 lb,d1129 lb,d1134 lb,d1135 lb,d1135 lb,trivial⟩

theorem d768 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4734480447264656341201 :=
  GapBounds.node lb full 0x4734480447264656341201 1 [(0x14,0,0x144734480447264656341201),(0x89,0,0x894734480447264656341201)] [] [(0x24,3,3,false,[2]),(0x27,18,21,true,[7]),(0x28,18,21,true,[8]),(0x29,18,21,true,[9]),(0x48,3,3,false,[]),(0x49,3,3,false,[4]),(0x78,19,21,true,[8]),(0x79,19,21,true,[9])]
    (by decide +kernel) ⟨d1131 lb,d1132 lb,trivial⟩

theorem d767 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2434480447264656341201 :=
  GapBounds.node lb full 0x2434480447264656341201 1 [(0x25,0,0x252434480447264656341201),(0x78,0,0x782434480447264656341201),(0x79,0x89,0x782434480447264656341201),(0x89,0x8979,0x782434480447264656341201)] [] [(0x27,3,3,false,[2]),(0x28,3,3,false,[]),(0x29,3,3,false,[2]),(0x47,16,19,true,[7]),(0x48,16,19,true,[8]),(0x49,16,19,true,[9])]
    (by decide +kernel) ⟨d1129 lb,d1130 lb,d1130 lb,d1130 lb,trivial⟩

theorem d766 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7928480447264656341201 :=
  GapBounds.node lb full 0x7928480447264656341201 1 [(0x27,0x7912,0x122728480447264656341201),(0x34,0,0x793428480447264656341201),(0x45,0x34,0x793428480447264656341201),(0x47,0,0x477928480447264656341201),(0x89,0x7828,0x798949044827264656341201)] [] [(0x29,19,21,true,[9])]
    (by decide +kernel) ⟨d1122 lb,d1127 lb,d1127 lb,d1128 lb,d1111 lb,trivial⟩

theorem d765 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3428480447264656341201 :=
  GapBounds.node lb full 0x3428480447264656341201 1 [(0x24,0,0x243428480447264656341201),(0x27,0,0x342728480447264656341201),(0x29,0,0x342928480447264656341201),(0x49,0x78,0x493448270447264656341201),(0x78,0x897868341202,0x694549482778265624341201),(0x79,0,0x793428480447264656341201)] [] [(0x47,18,21,true,[8]),(0x48,3,3,false,[]),(0x89,3,3,true,[9])]
    (by decide +kernel) ⟨d1126 lb,d1123 lb,d1124 lb,d1120 lb,d1082 lb,d1127 lb,trivial⟩

theorem d764 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2928480447264656341201 :=
  GapBounds.node lb full 0x2928480447264656341201 1 [(0x12,0,0x122728480447264656341201),(0x23,0x12,0x122728480447264656341201),(0x24,0x12,0x122728480447264656341201),(0x25,0x12,0x122728480447264656341201),(0x27,0x12,0x122728480447264656341201),(0x34,0,0x342928480447264656341201),(0x45,0x34,0x342928480447264656341201),(0x78,0x897868261202,0x676949482778244656341201),(0x79,0,0x792928480447264656341201)] [] [(0x89,9,9,false,[2])]
    (by decide +kernel) ⟨d1122 lb,d1122 lb,d1122 lb,d1122 lb,d1122 lb,d1124 lb,d1124 lb,d1100 lb,d1125 lb,trivial⟩

theorem d763 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2728480447264656341201 :=
  GapBounds.node lb full 0x2728480447264656341201 1 [(0x12,0,0x122728480447264656341201),(0x23,0x12,0x122728480447264656341201),(0x24,0x12,0x122728480447264656341201),(0x25,0x12,0x122728480447264656341201),(0x29,0x12,0x122728480447264656341201),(0x34,0,0x342728480447264656341201),(0x45,0x34,0x342728480447264656341201),(0x78,0x8968261202,0x676949482778244656341201)] [] [(0x79,19,21,true,[9]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1122 lb,d1122 lb,d1122 lb,d1122 lb,d1122 lb,d1123 lb,d1123 lb,d1100 lb,trivial⟩

theorem d762 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8948270447264656341201 :=
  GapBounds.node lb full 0x8948270447264656341201 1 [(0x24,0x47,0x890779277846265624341201),(0x28,0x8947,0x780779277846265624341201),(0x34,0x7868473525,0x490779482778265624341201),(0x45,0x7868574525,0x490779482778265624341201),(0x79,0,0x798949044827264656341201)] [] [(0x29,16,17,true,[9])]
    (by decide +kernel) ⟨d1080 lb,d1079 lb,d1085 lb,d1085 lb,d1111 lb,trivial⟩

theorem d761 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7848270447264656341201 :=
  GapBounds.node lb full 0x7848270447264656341201 1 [(0x24,0x89786834241202,0x694549482778265624341201),(0x27,0x8968261202,0x676949482778244656341201),(0x29,0x897868261202,0x676949482778244656341201),(0x34,0x897868341202,0x694549482778265624341201),(0x45,0x8978681202,0x694549482778265624341201),(0x79,0,0x797848270447264656341201)] [] []
    (by decide +kernel) ⟨d1082 lb,d1100 lb,d1100 lb,d1082 lb,d1082 lb,d1121 lb,trivial⟩

theorem d760 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3448270447264656341201 :=
  GapBounds.node lb full 0x3448270447264656341201 1 [(0x28,0,0x344824270447264656341201),(0x29,0x89,0x344928270447264656341201),(0x49,0,0x493448270447264656341201),(0x78,0x897868341202,0x694549482778265624341201),(0x89,0x7868473525,0x490779482778265624341201)] [] [(0x24,3,3,false,[2]),(0x47,8,8,false,[]),(0x48,3,3,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1113 lb,d1118 lb,d1120 lb,d1082 lb,d1085 lb,trivial⟩

theorem d759 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2448270447264656341201 :=
  GapBounds.node lb full 0x2448270447264656341201 1 [(0x48,0x47,0x780779277846265624341201),(0x49,0,0x492448270447264656341201),(0x78,0x89786834241202,0x694549482778265624341201),(0x89,0x47,0x890779277846265624341201)] [] [(0x47,0,0,false,[]),(0x79,0,0,true,[9])]
    (by decide +kernel) ⟨d1079 lb,d1119 lb,d1082 lb,d1080 lb,trivial⟩

theorem d758 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8928270447264656341201 :=
  GapBounds.node lb full 0x8928270447264656341201 1 [(0x12,0x4712,0x890779277846265624341201),(0x23,0x47,0x890779277846265624341201),(0x24,0x47,0x890779277846265624341201),(0x25,0x47,0x890779277846265624341201),(0x28,0x47,0x890779277846265624341201),(0x79,0x5745,0x798924270447264656341201)] [] [(0x47,0,0,false,[]),(0x49,16,24,true,[9])]
    (by decide +kernel) ⟨d1080 lb,d1080 lb,d1080 lb,d1080 lb,d1080 lb,d1116 lb,trivial⟩

theorem d757 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4928270447264656341201 :=
  GapBounds.node lb full 0x4928270447264656341201 1 [(0x12,0x894712,0x780779277846265624341201),(0x23,0x8947,0x780779277846265624341201),(0x24,0,0x244928270447264656341201),(0x25,0x8947,0x780779277846265624341201),(0x29,0x8947,0x780779277846265624341201),(0x34,0,0x344928270447264656341201),(0x45,0x4535,0x344928270447264656341201),(0x79,0x7868261202,0x676949482778244656341201),(0x89,0,0x498924270447264656341201)] [] [(0x78,0,0,true,[8])]
    (by decide +kernel) ⟨d1079 lb,d1079 lb,d1117 lb,d1079 lb,d1079 lb,d1118 lb,d1118 lb,d1100 lb,d1115 lb,trivial⟩

theorem d756 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8924270447264656341201 :=
  GapBounds.node lb full 0x8924270447264656341201 1 [(0x12,0x4712,0x890779277846265624341201),(0x23,0x47,0x890779277846265624341201),(0x25,0x47,0x890779277846265624341201),(0x28,0,0x288924270447264656341201),(0x29,0x47,0x890779277846265624341201),(0x49,0,0x498924270447264656341201),(0x79,0,0x798924270447264656341201)] [] [(0x47,0,0,false,[])]
    (by decide +kernel) ⟨d1080 lb,d1080 lb,d1080 lb,d1114 lb,d1080 lb,d1115 lb,d1116 lb,trivial⟩

theorem d755 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4824270447264656341201 :=
  GapBounds.node lb full 0x4824270447264656341201 1 [(0x12,0x4712,0x780779277846265624341201),(0x23,0x47,0x780779277846265624341201),(0x24,0x47,0x780779277846265624341201),(0x25,0x47,0x780779277846265624341201),(0x29,0x47,0x780779277846265624341201),(0x34,0,0x344824270447264656341201),(0x45,0x4535,0x344824270447264656341201),(0x78,0x8968261202,0x676949482778244656341201)] [] [(0x79,0,0,true,[9]),(0x89,16,17,true,[9])]
    (by decide +kernel) ⟨d1079 lb,d1079 lb,d1079 lb,d1079 lb,d1079 lb,d1113 lb,d1113 lb,d1100 lb,trivial⟩

theorem d754 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2889240447264656341201 :=
  GapBounds.node lb full 0x2889240447264656341201 1 [(0x78,0x47,0x482449044827264656341201),(0x79,0x89786958453614,0x33559232779896745341201)] [] [(0x47,8,8,true,[7]),(0x48,8,8,false,[]),(0x49,16,19,true,[9]),(0x89,0,7,false,[])]
    (by decide +kernel) ⟨d1107 lb,d1098 lb,trivial⟩

theorem d753 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8949244827264656341201 :=
  GapBounds.node lb full 0x8949244827264656341201 0 [(4,0,0x892449044827264656341201),(0x14,1,0x892449044827264656341201),(0x34,0x34241401,0x892449044827264656341201),(0x45,0x241401,0x892449044827264656341201),(0x79,0x47,0x498979277846265624341201)] [] [(0x78,16,19,true,[8])]
    (by decide +kernel) ⟨d1108 lb,d1108 lb,d1108 lb,d1108 lb,d1081 lb,trivial⟩

theorem d752 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x449244827264656341201 :=
  GapBounds.node lb full 0x449244827264656341201 1 [(0x48,0x89,0x288949044827264656341201),(0x89,0,0x892449044827264656341201)] [] [(0x47,16,19,true,[7]),(0x49,0,0,false,[]),(0x78,0,0,true,[8]),(0x79,16,19,true,[9])]
    (by decide +kernel) ⟨d1110 lb,d1108 lb,trivial⟩

theorem d751 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2889044827264656341201 :=
  GapBounds.node lb full 0x2889044827264656341201 1 [(0x48,0,0x482889044827264656341201),(0x79,0x786834241202,0x694549482778265624341201)] [] [(0x47,16,19,true,[7]),(0x49,0,0,false,[]),(0x78,9,9,false,[]),(0x89,7,7,false,[])]
    (by decide +kernel) ⟨d1112 lb,d1082 lb,trivial⟩

theorem d750 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8949044827264656341201 :=
  GapBounds.node lb full 0x8949044827264656341201 1 [(0x24,0,0x892449044827264656341201),(0x28,0,0x288949044827264656341201),(0x34,0,0x893449044827264656341201),(0x45,0x4535,0x893449044827264656341201),(0x79,0,0x798949044827264656341201)] [] [(0x78,16,19,true,[8])]
    (by decide +kernel) ⟨d1108 lb,d1110 lb,d1109 lb,d1109 lb,d1111 lb,trivial⟩

theorem d749 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3449044827264656341201 :=
  GapBounds.node lb full 0x3449044827264656341201 1 [(0x89,0,0x893449044827264656341201)] [] [(0x47,16,19,true,[7]),(0x48,18,21,true,[7]),(0x49,3,3,false,[]),(0x78,0,0,true,[8]),(0x79,3,3,true,[9])]
    (by decide +kernel) ⟨d1109 lb,trivial⟩

theorem d748 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x2449044827264656341201 :=
  GapBounds.node lb full 0x2449044827264656341201 1 [(0x48,0,0x482449044827264656341201),(0x89,0,0x892449044827264656341201)] [] [(0x47,9,9,false,[]),(0x49,7,7,false,[]),(0x78,0,0,true,[8]),(0x79,16,19,true,[9])]
    (by decide +kernel) ⟨d1107 lb,d1108 lb,trivial⟩

theorem d747 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6989792778244656341201 :=
  GapBounds.node lb full 0x6989792778244656341201 0 [(7,0,0x698907792778244656341201),(0x17,1,0x698907792778244656341201),(0x37,0x231301,0x698907792778265624341201),(0x46,0,0x498979277846265624341201),(0x48,0,0x694979482778244656341201),(0x57,0x35231301,0x698907792778265624341201)] [] [(0x68,16,19,true,[4])]
    (by decide +kernel) ⟨d1106 lb,d1106 lb,d1093 lb,d1081 lb,d1103 lb,d1093 lb,trivial⟩

theorem d746 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4989792778244656341201 :=
  GapBounds.node lb full 0x4989792778244656341201 0 [(0x37,0,0x498937792778265624341201),(0x46,0,0x498979277846265624341201),(0x57,0x35,0x498937792778265624341201)] [(7,0x68573512,0x3906691668785614132301),(0x17,0x6857351202,0x3906691668785614132301)] [(0x48,16,16,false,[]),(0x68,16,19,true,[8])]
    (by decide +kernel) ⟨d1095 lb,d1081 lb,d1095 lb,trivial⟩

theorem d745 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8907792778244656341201 :=
  GapBounds.node lb full 0x8907792778244656341201 1 [(0x46,0,0x890779277846265624341201),(0x48,0x79,0x470779482778244656341201),(0x69,0,0x698907792778244656341201),(0x78,0x463515,0x788907792778265624341201)] [(0x49,0x68573512,0x3906691668785614132301)] [(0x67,16,19,true,[4,7]),(0x68,0,0,true,[8]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1080 lb,d1101 lb,d1106 lb,d1094 lb,trivial⟩

theorem d744 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7807792778244656341201 :=
  GapBounds.node lb full 0x7807792778244656341201 1 [(0x37,0,0x377807792778265624341201),(0x46,0,0x780779277846265624341201),(0x48,0,0x487807792778244656341201),(0x49,0x897949,0x470779482778244656341201),(0x57,0x35,0x377807792778265624341201),(0x68,0,0x687807792778244656341201)] [] [(0x67,16,19,true,[4,7]),(0x69,0,0,true,[9]),(0x79,0,0,false,[]),(0x89,16,17,true,[4,9])]
    (by decide +kernel) ⟨d1088 lb,d1079 lb,d1104 lb,d1101 lb,d1088 lb,d1105 lb,trivial⟩

theorem d743 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4979482778244656341201 :=
  GapBounds.node lb full 0x4979482778244656341201 0 [(7,0x79,0x470779482778244656341201),(0x17,0x7901,0x470779482778244656341201),(0x34,0,0x344979482778244656341201),(0x37,0x37271701,0x490779482778265624341201),(0x45,0x4535,0x344979482778244656341201),(0x57,0x5735271701,0x490779482778265624341201),(0x69,0,0x694979482778244656341201)] [] [(0x46,16,19,true,[6])]
    (by decide +kernel) ⟨d1101 lb,d1101 lb,d1102 lb,d1085 lb,d1102 lb,d1085 lb,d1103 lb,trivial⟩

theorem d742 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x779482778244656341201 :=
  GapBounds.node lb full 0x779482778244656341201 1 [(0x47,0,0x470779482778244656341201),(0x49,0x79,0x470779482778244656341201)] [] [(0x46,0,0,true,[6]),(0x67,16,19,true,[7]),(0x69,0,0,true,[9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1101 lb,d1101 lb,trivial⟩

theorem d741 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6949482778244656341201 :=
  GapBounds.node lb full 0x6949482778244656341201 0 [(0x34,0x34,0x694549482778265624341201),(0x45,0,0x694549482778265624341201),(0x67,0,0x676949482778244656341201)] [] []
    (by decide +kernel) ⟨d1082 lb,d1082 lb,d1100 lb,trivial⟩

theorem d740 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3449482778244656341201 :=
  GapBounds.node lb full 0x3449482778244656341201 0 [(0x47,0,0x473449482778244656341201),(0x69,0x34,0x694549482778265624341201)] [] [(0x46,9,9,false,[]),(0x49,3,3,false,[]),(0x67,7,7,false,[]),(0x79,16,23,true,[9])]
    (by decide +kernel) ⟨d1099 lb,d1082 lb,trivial⟩

theorem d739 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3559232779896745341201 :=
  GapBounds.node lb full 0x3559232779896745341201 0 [(3,0,0x33559232779896745341201),(0x13,1,0x33559232779896745341201)] [(0x57,0x78341503,0x6949482778244656341201)] []
    (by decide +kernel) ⟨d1098 lb,d1098 lb,trivial⟩

theorem d738 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8925296968785624341201 :=
  GapBounds.node lb full 0x8925296968785624341201 0 [] [] [(6,16,19,true,[4]),(0x16,16,19,true,[4]),(0x36,16,19,true,[4]),(0x48,16,19,false,[6]),(0x58,16,23,true,[4])]
    (by decide +kernel) trivial

theorem d737 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6989792778265624341201 :=
  GapBounds.node lb full 0x6989792778265624341201 0 [(7,0,0x698907792778265624341201),(0x17,1,0x698907792778265624341201),(0x37,0x231301,0x698907792778265624341201),(0x46,0,0x498979277846265624341201),(0x48,0,0x694979482778265624341201),(0x57,0,0x698957792778265624341201)] [] [(0x68,16,19,true,[4])]
    (by decide +kernel) ⟨d1093 lb,d1093 lb,d1093 lb,d1081 lb,d1087 lb,d1097 lb,trivial⟩

theorem d736 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4989792778265624341201 :=
  GapBounds.node lb full 0x4989792778265624341201 0 [(7,0,0x498907792778265624341201),(0x17,1,0x498907792778265624341201),(0x37,0,0x498937792778265624341201),(0x46,0,0x498979277846265624341201),(0x57,0,0x498957792778265624341201)] [] [(0x48,16,16,false,[]),(0x68,16,19,true,[8])]
    (by decide +kernel) ⟨d1092 lb,d1092 lb,d1095 lb,d1081 lb,d1096 lb,trivial⟩

theorem d735 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8957792778265624341201 :=
  GapBounds.node lb full 0x8957792778265624341201 0 [(0x46,0x57271701,0x890779277846265624341201),(0x47,0x675745271701,0x890779277846265624341201),(0x48,0x685748271701,0x890779277846265624341201),(0x49,0,0x498957792778265624341201),(0x69,0,0x698957792778265624341201)] [] [(0x67,7,7,false,[]),(0x68,16,19,true,[4,8]),(0x78,5,6,true,[4]),(0x79,5,5,false,[])]
    (by decide +kernel) ⟨d1080 lb,d1080 lb,d1080 lb,d1096 lb,d1097 lb,trivial⟩

theorem d734 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8937792778265624341201 :=
  GapBounds.node lb full 0x8937792778265624341201 0 [(0x46,0x5737271701,0x890779277846265624341201),(0x48,0x37271701,0x490779482778265624341201),(0x49,0,0x498937792778265624341201),(0x69,0x231301,0x698907792778265624341201)] [] [(0x67,16,19,true,[4,7]),(0x68,16,19,true,[4,8]),(0x78,3,4,false,[]),(0x79,3,3,false,[])]
    (by decide +kernel) ⟨d1080 lb,d1085 lb,d1095 lb,d1093 lb,trivial⟩

theorem d733 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8907792778265624341201 :=
  GapBounds.node lb full 0x8907792778265624341201 1 [(0x46,0,0x890779277846265624341201),(0x48,0,0x490779482778265624341201),(0x49,0,0x498907792778265624341201),(0x69,0,0x698907792778265624341201),(0x78,0,0x788907792778265624341201)] [] [(0x67,16,19,true,[4,7]),(0x68,0,0,true,[8]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1080 lb,d1085 lb,d1092 lb,d1093 lb,d1094 lb,trivial⟩

theorem d732 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x7807792778265624341201 :=
  GapBounds.node lb full 0x7807792778265624341201 1 [(0x37,0,0x377807792778265624341201),(0x46,0,0x780779277846265624341201),(0x48,0,0x487807792778265624341201),(0x49,0x897949,0x470779482778265624341201),(0x57,0,0x577807792778265624341201),(0x68,0,0x687807792778265624341201)] [] [(0x67,16,19,true,[4,7]),(0x69,0,0,true,[9]),(0x79,0,0,false,[]),(0x89,16,17,true,[4,9])]
    (by decide +kernel) ⟨d1088 lb,d1079 lb,d1089 lb,d1084 lb,d1090 lb,d1091 lb,trivial⟩

theorem d731 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4979482778265624341201 :=
  GapBounds.node lb full 0x4979482778265624341201 0 [(7,0,0x490779482778265624341201),(0x17,1,0x490779482778265624341201),(0x37,0x37271701,0x490779482778265624341201),(0x45,0,0x454979482778265624341201),(0x57,0x685748271701,0x890779277846265624341201),(0x69,0,0x694979482778265624341201)] [] [(0x46,16,19,true,[6])]
    (by decide +kernel) ⟨d1085 lb,d1085 lb,d1085 lb,d1086 lb,d1080 lb,d1087 lb,trivial⟩

theorem d730 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x779482778265624341201 :=
  GapBounds.node lb full 0x779482778265624341201 1 [(0x47,0,0x470779482778265624341201),(0x49,0,0x490779482778265624341201)] [] [(0x46,0,0,true,[6]),(0x67,16,19,true,[7]),(0x69,0,0,true,[9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1084 lb,d1085 lb,trivial⟩

theorem d729 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x6949482778265624341201 :=
  GapBounds.node lb full 0x6949482778265624341201 0 [(0x45,0,0x694549482778265624341201),(0x67,0,0x676949482778265624341201)] [] []
    (by decide +kernel) ⟨d1082 lb,d1083 lb,trivial⟩

theorem d728 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4549482778265624341201 :=
  GapBounds.node lb full 0x4549482778265624341201 0 [(0x69,0,0x694549482778265624341201)] [] [(0x56,9,9,false,[]),(0x57,5,7,false,[5]),(0x59,5,5,false,[]),(0x67,7,7,false,[]),(0x79,5,6,false,[])]
    (by decide +kernel) ⟨d1082 lb,trivial⟩

theorem d727 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x8979277846265624341201 :=
  GapBounds.node lb full 0x8979277846265624341201 0 [(7,0,0x890779277846265624341201),(0x17,1,0x890779277846265624341201),(0x37,0x5737271701,0x890779277846265624341201),(0x49,0,0x498979277846265624341201),(0x57,0x57271701,0x890779277846265624341201)] [] [(0x48,16,19,true,[8])]
    (by decide +kernel) ⟨d1080 lb,d1080 lb,d1080 lb,d1081 lb,d1080 lb,trivial⟩

theorem d726 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x779277846265624341201 :=
  GapBounds.node lb full 0x779277846265624341201 1 [(0x78,0,0x780779277846265624341201),(0x89,0,0x890779277846265624341201)] [] [(0x47,16,19,true,[7]),(0x48,0,0,true,[8]),(0x49,0,0,true,[9]),(0x79,0,0,false,[])]
    (by decide +kernel) ⟨d1079 lb,d1080 lb,trivial⟩

theorem d725 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5659798926672524341201 :=
  GapBounds.node lb full 0x5659798926672524341201 0 [] [] [(5,5,6,true,[4]),(0x15,5,6,true,[4]),(0x35,5,6,true,[4]),(0x46,5,6,false,[5]),(0x47,5,6,false,[5]),(0x57,5,5,false,[5]),(0x58,5,6,true,[4]),(0x67,16,19,true,[4])]
    (by decide +kernel) trivial

theorem d724 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x5949894726672524341201 :=
  GapBounds.node lb full 0x5949894726672524341201 0 [] [] [(0x45,16,19,false,[]),(0x46,6,6,false,[4]),(0x56,5,6,false,[5])]
    (by decide +kernel) trivial

theorem d723 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x3435380558576745231201 :=
  GapBounds.node lb full 0x3435380558576745231201 1 [(0x49,0,0x493435380558576745231201)] [] [(0x45,4,4,false,[]),(0x47,0,0,false,[]),(0x57,16,17,true,[7]),(0x59,16,17,true,[9]),(0x79,16,20,true,[9])]
    (by decide +kernel) ⟨d1078 lb,trivial⟩

theorem d722 (lb : Valid 10 4 19 ten) : Excludes 10 4 19 0x4559055837576745231201 :=
  GapBounds.node lb full 0x4559055837576745231201 1 [] [] [(0x35,0,17,false,[]),(0x38,16,20,true,[8]),(0x39,16,17,true,[9]),(0x58,18,22,true,[3]),(0x59,4,4,false,[]),(0x89,16,17,true,[9])]
    (by decide +kernel) trivial

#print axioms d722
end Order10
