import PathCharges

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Order9
open Packed

private def pairs : List Nat := [1,2,3,4,5,6,7,8,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x23,0x24,0x25,0x26,0x27,0x28,0x34,0x35,0x36,0x37,0x38,0x45,0x46,0x47,0x48,0x56,0x57,0x58,0x67,0x68,0x78]
private theorem full : Complete 9 pairs := by decide +kernel

private theorem d113 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x448476757155614132301 :=
  node lb full 0x448476757155614132301 2 [] [] [(0x25,4,5,true,[3]),(0x36,4,5,false,[5]),(0x38,4,5,false,[5]),(0x45,4,5,true,[3]),(0x46,21,22,true,[6]),(0x48,0,0,false,[]),(0x68,0,0,true,[8])]
    (by decide +kernel) trivial

private theorem d112 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x6804232827474656341201 :=
  node lb full 0x6804232827474656341201 1 [] [] [(0x34,16,21,false,[3]),(0x36,16,21,false,[]),(0x46,0,7,false,[4])]
    (by decide +kernel) trivial

private theorem d111 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x3404232827474656341201 :=
  node lb full 0x3404232827474656341201 1 [] [] [(0x13,16,21,true,[6]),(0x35,16,21,true,[6]),(0x38,0,0,false,[3]),(0x46,16,21,false,[3]),(0x48,19,19,true,[6,8]),(0x68,16,21,false,[3])]
    (by decide +kernel) trivial

private theorem d110 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x58786816671545132301 :=
  node lb full 0x58786816671545132301 0 [] [] [(6,6,8,true,[3]),(0x26,6,8,true,[3]),(0x35,6,7,false,[7]),(0x37,6,7,false,[3]),(0x46,6,8,true,[3]),(0x57,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d109 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x38786816671545132301 :=
  node lb full 0x38786816671545132301 0 [] [] [(6,6,8,true,[5]),(0x26,6,8,true,[5]),(0x35,6,7,false,[7]),(0x37,16,16,false,[]),(0x46,6,8,true,[5]),(0x57,6,7,false,[5])]
    (by decide +kernel) trivial

private theorem d108 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x58685716671545132301 :=
  node lb full 0x58685716671545132301 0 [] [] [(5,6,7,true,[3]),(6,6,8,true,[3]),(0x25,6,7,true,[3]),(0x26,6,8,true,[3]),(0x35,6,7,false,[3]),(0x38,6,7,false,[5]),(0x46,6,8,true,[3])]
    (by decide +kernel) trivial

private theorem d107 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x38683716671545132301 :=
  node lb full 0x38683716671545132301 0 [] [] [(6,6,8,true,[5]),(0x26,6,8,true,[5]),(0x34,6,7,true,[5]),(0x35,6,7,false,[3]),(0x46,6,8,true,[5]),(0x58,6,7,false,[3])]
    (by decide +kernel) trivial

private theorem d106 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x78681667351545132301 :=
  node lb full 0x78681667351545132301 0 [] [] [(6,6,8,true,[3]),(0x26,6,8,true,[3]),(0x37,6,7,false,[3]),(0x38,6,7,false,[7]),(0x46,6,8,true,[3])]
    (by decide +kernel) trivial

private theorem d105 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x48476757155614132301 :=
  node lb full 0x48476757155614132301 0 [(4,0,0x448476757155614132301),(0x24,0x1202,0x448476757155614132301)] [] [(5,4,5,true,[3]),(0x25,4,5,true,[3]),(0x36,4,5,false,[5]),(0x38,4,5,false,[5]),(0x45,4,5,true,[3]),(0x68,20,20,true,[8])]
    (by decide +kernel) ⟨d113 lb,d113 lb,trivial⟩

private theorem d104 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x48473736155614132301 :=
  node lb full 0x48473736155614132301 0 [(4,0x786712,0x6804232827474656341201),(0x24,0x786701,0x6804232827474656341201),(0x34,0x78672301,0x6804232827474656341201),(0x45,0x7867342301,0x6804232827474656341201)] [] [(0x58,4,5,false,[5])]
    (by decide +kernel) ⟨d112 lb,d112 lb,d112 lb,d112 lb,trivial⟩

private theorem d103 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x68232827474656341201 :=
  node lb full 0x68232827474656341201 0 [(4,0,0x6804232827474656341201),(0x14,1,0x6804232827474656341201)] [] [(0x36,16,21,false,[])]
    (by decide +kernel) ⟨d112 lb,d112 lb,trivial⟩

private theorem d102 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x4232827474656341201 :=
  node lb full 0x4232827474656341201 1 [(0x34,0,0x3404232827474656341201),(0x68,0,0x6804232827474656341201)] [] [(0x38,3,3,false,[]),(0x48,16,23,true,[8])]
    (by decide +kernel) ⟨d111 lb,d112 lb,trivial⟩

private theorem d101 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x55857671545132301 :=
  node lb full 0x55857671545132301 1 [] [] [(0x15,0,0,false,[1]),(0x16,6,7,true,[3]),(0x18,0,1,false,[1]),(0x38,6,7,false,[6]),(0x58,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d100 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x343837671545132301 :=
  node lb full 0x343837671545132301 0 [] [] [(0x14,4,4,false,[1]),(0x16,6,7,true,[5]),(0x18,0,1,false,[0,1]),(0x48,4,4,false,[]),(0x58,6,7,false,[6])]
    (by decide +kernel) trivial

private theorem d99 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x133837671545132301 :=
  node lb full 0x133837671545132301 0 [] [] [(0x38,0,1,false,[0]),(0x58,6,7,false,[6])]
    (by decide +kernel) trivial

private theorem d98 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x786816671545132301 :=
  node lb full 0x786816671545132301 0 [(0x35,0,0x78681667351545132301),(0x37,0,0x38683716671545132301),(0x38,0,0x38786816671545132301),(0x57,0,0x58685716671545132301),(0x58,0,0x58786816671545132301)] [] [(6,6,8,true,[3,5]),(0x26,6,8,true,[3,5]),(0x46,6,8,true,[3,5])]
    (by decide +kernel) ⟨d106 lb,d107 lb,d109 lb,d108 lb,d110 lb,trivial⟩

private theorem d97 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x586816671545132301 :=
  node lb full 0x586816671545132301 0 [(0x57,0x78,0x58685716671545132301)] [] [(6,6,8,true,[3]),(0x26,6,8,true,[3]),(0x35,6,8,false,[6]),(0x37,6,8,false,[6]),(0x46,6,8,true,[3])]
    (by decide +kernel) ⟨d108 lb,trivial⟩

private theorem d96 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x386816671545132301 :=
  node lb full 0x386816671545132301 0 [(0x37,0x78,0x38683716671545132301)] [] [(6,6,8,true,[5]),(0x26,6,8,true,[5]),(0x35,6,8,false,[6]),(0x46,6,8,true,[5]),(0x57,6,8,false,[6])]
    (by decide +kernel) ⟨d107 lb,trivial⟩

private theorem d95 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x685716671545132301 :=
  node lb full 0x685716671545132301 0 [(0x58,0,0x58685716671545132301)] [] [(6,6,8,true,[3]),(0x26,6,8,true,[3]),(0x35,6,8,false,[6]),(0x38,6,8,false,[6]),(0x46,6,8,true,[3])]
    (by decide +kernel) ⟨d108 lb,trivial⟩

private theorem d94 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x683716671545132301 :=
  node lb full 0x683716671545132301 0 [(0x38,0,0x38683716671545132301)] [] [(6,6,8,true,[5]),(0x26,6,8,true,[5]),(0x35,6,8,false,[6]),(0x46,6,8,true,[5]),(0x58,6,8,false,[6])]
    (by decide +kernel) ⟨d107 lb,trivial⟩

private theorem d93 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x383716671545132301 :=
  node lb full 0x383716671545132301 0 [] [] [(0x34,6,7,true,[5]),(0x58,6,7,false,[3]),(0x68,4,5,false,[4])]
    (by decide +kernel) trivial

private theorem d92 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x681667351545132301 :=
  node lb full 0x681667351545132301 0 [(0x78,0,0x78681667351545132301)] [] [(6,6,8,true,[3]),(0x26,6,8,true,[3]),(0x37,6,8,false,[6]),(0x38,6,8,false,[6]),(0x46,6,8,true,[3])]
    (by decide +kernel) ⟨d106 lb,trivial⟩

private theorem d91 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x484737365614132301 :=
  node lb full 0x484737365614132301 0 [(4,0x786745231402,0x68232827474656341201),(0x13,0,0x48473736155614132301),(0x14,0x7867251203,0x68232827474656341201),(0x15,0,0x48473736155614132301),(0x24,0x7867451403,0x68232827474656341201),(0x34,0x78674535251403,0x68232827474656341201),(0x45,0x786745251403,0x68232827474656341201)] [] []
    (by decide +kernel) ⟨d103 lb,d104 lb,d103 lb,d104 lb,d103 lb,d103 lb,d103 lb,trivial⟩

private theorem d90 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x476757155614132301 :=
  node lb full 0x476757155614132301 0 [(0x48,0,0x48476757155614132301)] [] [(5,4,5,true,[3]),(0x25,4,5,true,[3]),(0x36,4,5,false,[5]),(0x46,16,18,true,[3]),(0x68,21,22,true,[8])]
    (by decide +kernel) ⟨d105 lb,trivial⟩

private theorem d89 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x473736155614132301 :=
  node lb full 0x473736155614132301 0 [(0x48,0,0x48473736155614132301)] [] [(0x45,4,5,false,[4]),(0x58,4,5,false,[5])]
    (by decide +kernel) ⟨d104 lb,trivial⟩

private theorem d88 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x680448784656341201 :=
  node lb full 0x680448784656341201 1 [] [] [(0x26,0,1,false,[1]),(0x46,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d87 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x280448784656341201 :=
  node lb full 0x280448784656341201 1 [] [] [(0x24,16,23,true,[4]),(0x26,0,1,false,[1])]
    (by decide +kernel) trivial

private theorem d86 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x682827474656341201 :=
  node lb full 0x682827474656341201 0 [(4,0x4534241302,0x68232827474656341201),(0x14,0x45241203,0x68232827474656341201),(0x23,0,0x68232827474656341201),(0x25,0,0x68232827474656341201)] [(0x24,0x786812,0x473736155614132301)] []
    (by decide +kernel) ⟨d103 lb,d103 lb,d103 lb,d103 lb,trivial⟩

private theorem d85 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x242827474656341201 :=
  node lb full 0x242827474656341201 0 [] [(0x68,0x786812,0x473736155614132301)] [(0x48,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d84 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x232827474656341201 :=
  node lb full 0x232827474656341201 0 [(4,0,0x4232827474656341201),(0x14,1,0x4232827474656341201),(0x68,0,0x68232827474656341201)] [] [(0x38,3,3,false,[])]
    (by decide +kernel) ⟨d102 lb,d102 lb,d103 lb,trivial⟩

private theorem d83 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x242704474656341201 :=
  node lb full 0x242704474656341201 1 [] [] [(0x23,0,7,true,[6]),(0x25,0,7,true,[6]),(0x28,0,0,false,[2]),(0x46,0,7,false,[2]),(0x48,16,17,true,[8])]
    (by decide +kernel) trivial

private theorem d82 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x44878264656341201 :=
  node lb full 0x44878264656341201 1 [] [] [(0x24,16,19,true,[4]),(0x28,0,1,false,[1])]
    (by decide +kernel) trivial

private theorem d81 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x115576745132301 :=
  node lb full 0x115576745132301 1 [] [] [(0x15,0,0,false,[]),(0x18,0,0,false,[1]),(0x35,4,5,false,[4]),(0x37,0,1,false,[1]),(0x57,0,1,false,[1]),(0x58,16,18,true,[3,8])]
    (by decide +kernel) trivial

private theorem d80 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x3778363545132301 :=
  node lb full 0x3778363545132301 0 [(0x18,0x78685746,0x343837671545132301)] [] [(0x16,7,7,true,[6]),(0x17,6,7,false,[1]),(0x67,7,7,false,[]),(0x68,16,20,true,[8]),(0x78,6,6,false,[])]
    (by decide +kernel) ⟨d100 lb,trivial⟩

private theorem d79 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x5857671545132301 :=
  node lb full 0x5857671545132301 0 [(5,0,0x55857671545132301),(0x15,0x4636251203,0x242827474656341201),(0x16,0x684636251303,0x242704474656341201),(0x25,2,0x55857671545132301)] [] [(0x18,0,1,false,[0,1]),(0x38,6,7,false,[5,6])]
    (by decide +kernel) ⟨d101 lb,d85 lb,d83 lb,d101 lb,trivial⟩

private theorem d78 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x3837671545132301 :=
  node lb full 0x3837671545132301 0 [(0x13,0,0x133837671545132301),(0x16,0,0x383716671545132301),(0x34,0,0x343837671545132301)] [] [(0x18,0,1,false,[0,1]),(0x58,6,7,false,[3,6])]
    (by decide +kernel) ⟨d99 lb,d93 lb,d100 lb,trivial⟩

private theorem d77 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x6816671545132301 :=
  node lb full 0x6816671545132301 0 [(0x35,0,0x681667351545132301),(0x37,0,0x683716671545132301),(0x38,0,0x386816671545132301),(0x57,0,0x685716671545132301),(0x58,0,0x586816671545132301),(0x78,0,0x786816671545132301)] [] [(6,6,8,true,[3,5]),(0x26,6,8,true,[3,5]),(0x46,6,8,true,[3,5])]
    (by decide +kernel) ⟨d92 lb,d94 lb,d96 lb,d95 lb,d97 lb,d98 lb,trivial⟩

private theorem d76 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x5716671545132301 :=
  node lb full 0x5716671545132301 0 [(0x35,0x56,0x473736155614132301),(0x56,0x4636251303,0x242704474656341201),(0x58,0x684636251303,0x242704474656341201),(0x68,0,0x685716671545132301)] [] []
    (by decide +kernel) ⟨d89 lb,d83 lb,d83 lb,d95 lb,trivial⟩

private theorem d75 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x3716671545132301 :=
  node lb full 0x3716671545132301 0 [(0x35,0x56,0x473736155614132301),(0x38,0,0x383716671545132301),(0x68,0,0x683716671545132301)] [] [(0x36,4,5,false,[4])]
    (by decide +kernel) ⟨d89 lb,d93 lb,d94 lb,trivial⟩

private theorem d74 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x3767351545132301 :=
  node lb full 0x3767351545132301 0 [(0x16,0x56,0x473736155614132301)] [] [(0x13,0,1,false,[0,1]),(0x18,0,1,false,[0,1]),(0x38,6,7,false,[3,6])]
    (by decide +kernel) ⟨d89 lb,trivial⟩

private theorem d73 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x1667351545132301 :=
  node lb full 0x1667351545132301 0 [(0x37,0x56,0x473736155614132301),(0x68,0,0x681667351545132301),(0x78,0x67584736251303,0x680448784656341201)] [] [(0x36,6,6,false,[]),(0x38,6,6,true,[8]),(0x67,0,1,false,[0])]
    (by decide +kernel) ⟨d89 lb,d92 lb,d88 lb,trivial⟩

private theorem d72 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x1668785614132301 :=
  node lb full 0x1668785614132301 0 [(0x36,0x685747342701,0x280448784656341201)] [] [(0x38,0,1,false,[0]),(0x46,16,18,true,[3,6]),(0x48,0,1,false,[0])]
    (by decide +kernel) ⟨d87 lb,trivial⟩

private theorem d71 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x3878365614132301 :=
  node lb full 0x3878365614132301 0 [(0x13,0x685747342701,0x280448784656341201),(0x15,0x6857472701,0x280448784656341201),(0x17,0x68472701,0x280448784656341201)] [] [(0x34,16,18,true,[4]),(0x48,0,1,false,[0,1])]
    (by decide +kernel) ⟨d87 lb,d87 lb,d87 lb,trivial⟩

private theorem d70 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x4737365614132301 :=
  node lb full 0x4737365614132301 0 [(0x13,0,0x473736155614132301),(0x15,0,0x473736155614132301),(0x48,0,0x484737365614132301)] [] []
    (by decide +kernel) ⟨d89 lb,d89 lb,d91 lb,trivial⟩

private theorem d69 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x1337365614132301 :=
  node lb full 0x1337365614132301 0 [(0x47,0,0x473736155614132301)] [] [(0x34,7,7,false,[]),(0x37,4,4,false,[]),(0x38,4,7,false,[3]),(0x48,16,18,true,[8]),(0x78,16,21,true,[8])]
    (by decide +kernel) ⟨d89 lb,trivial⟩

private theorem d68 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x6878155614132301 :=
  node lb full 0x6878155614132301 0 [(0x36,0x6857472701,0x280448784656341201)] [] [(0x38,0,1,false,[0]),(0x45,5,5,false,[]),(0x46,16,18,true,[3,6]),(0x48,0,1,false,[0]),(0x56,5,5,false,[5])]
    (by decide +kernel) ⟨d87 lb,trivial⟩

private theorem d67 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x3878155614132301 :=
  node lb full 0x3878155614132301 0 [(0x36,0x57472701,0x280448784656341201)] [] [(0x34,5,5,true,[4]),(0x35,4,5,false,[3]),(0x45,5,5,false,[]),(0x46,16,18,true,[6]),(0x56,4,4,false,[])]
    (by decide +kernel) ⟨d87 lb,trivial⟩

private theorem d66 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x7857155614132301 :=
  node lb full 0x7857155614132301 0 [(0x48,0x78,0x476757155614132301)] [] [(5,4,5,true,[3]),(0x25,4,5,true,[3]),(0x36,4,5,false,[5]),(0x38,4,5,false,[5]),(0x46,16,18,true,[3,6])]
    (by decide +kernel) ⟨d90 lb,trivial⟩

private theorem d65 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x6757155614132301 :=
  node lb full 0x6757155614132301 0 [(0x47,0,0x476757155614132301)] [] [(5,4,5,true,[3]),(0x25,4,5,true,[3]),(0x36,4,5,false,[5]),(0x37,4,5,false,[5]),(0x46,16,18,true,[3,6]),(0x48,16,18,true,[3,8]),(0x68,21,22,true,[7,8])]
    (by decide +kernel) ⟨d90 lb,trivial⟩

private theorem d64 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x7836155614132301 :=
  node lb full 0x7836155614132301 0 [(0x38,0x6857472701,0x280448784656341201)] [] [(0x34,16,18,true,[4]),(0x35,16,4,false,[]),(0x45,5,5,false,[]),(0x48,5,5,true,[8]),(0x58,4,5,false,[5])]
    (by decide +kernel) ⟨d87 lb,trivial⟩

private theorem d63 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x3736155614132301 :=
  node lb full 0x3736155614132301 0 [(0x47,0,0x473736155614132301)] [] [(0x45,5,5,false,[]),(0x48,16,18,true,[8]),(0x57,4,4,false,[]),(0x58,4,5,false,[5]),(0x78,16,21,true,[8])]
    (by decide +kernel) ⟨d89 lb,trivial⟩

private theorem d62 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x6848784656341201 :=
  node lb full 0x6848784656341201 0 [(4,0,0x680448784656341201),(0x14,1,0x680448784656341201)] [] [(0x26,0,1,false,[0,1])]
    (by decide +kernel) ⟨d88 lb,d88 lb,trivial⟩

private theorem d61 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x2848784656341201 :=
  node lb full 0x2848784656341201 0 [(4,0,0x280448784656341201),(0x14,1,0x280448784656341201)] [] [(0x24,16,16,false,[]),(0x26,0,1,false,[0,1])]
    (by decide +kernel) ⟨d87 lb,d87 lb,trivial⟩

private theorem d60 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x448784656341201 :=
  node lb full 0x448784656341201 1 [(0x26,0,0x44878264656341201),(0x28,0,0x280448784656341201),(0x68,0,0x680448784656341201)] [] []
    (by decide +kernel) ⟨d82 lb,d87 lb,d88 lb,trivial⟩

private theorem d59 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x2827474656341201 :=
  node lb full 0x2827474656341201 0 [(4,0x48,0x242704474656341201),(0x14,0x4801,0x242704474656341201),(0x23,0,0x232827474656341201),(0x24,0,0x242827474656341201),(0x25,0x35,0x232827474656341201),(0x68,0,0x682827474656341201)] [] []
    (by decide +kernel) ⟨d83 lb,d83 lb,d84 lb,d85 lb,d84 lb,d86 lb,trivial⟩

private theorem d58 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x4804474656341201 :=
  node lb full 0x4804474656341201 1 [(0x27,0x4828,0x242704474656341201)] [] [(0x26,0,7,false,[4]),(0x34,0,7,true,[6]),(0x45,0,7,true,[6]),(0x68,0,7,false,[4]),(0x78,16,17,true,[2,8])]
    (by decide +kernel) ⟨d83 lb,trivial⟩

private theorem d57 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x2704474656341201 :=
  node lb full 0x2704474656341201 1 [(0x24,0,0x242704474656341201),(0x28,0x48,0x242704474656341201),(0x48,0x4828,0x242704474656341201)] [] []
    (by decide +kernel) ⟨d83 lb,d83 lb,d83 lb,trivial⟩

private theorem d56 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x4878264656341201 :=
  node lb full 0x4878264656341201 0 [(4,0,0x44878264656341201),(0x14,1,0x44878264656341201)] [] [(0x24,16,16,false,[]),(0x28,0,1,false,[0,1])]
    (by decide +kernel) ⟨d82 lb,d82 lb,trivial⟩

private theorem d55 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x447264656341201 :=
  node lb full 0x447264656341201 1 [] [] [(0x24,16,19,true,[4]),(0x27,0,0,true,[7]),(0x28,16,19,true,[8]),(0x47,0,0,false,[]),(0x48,0,7,false,[4]),(0x78,19,21,true,[8])]
    (by decide +kernel) trivial

private theorem d54 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x2878672545341201 :=
  node lb full 0x2878672545341201 0 [] [] []
    (by decide +kernel) trivial

private theorem d53 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x37576745132301 :=
  node lb full 0x37576745132301 0 [] [] [(0x13,16,16,true,[3]),(0x15,0,1,false,[0,1]),(0x18,0,1,false,[0,1]),(0x35,16,16,false,[]),(0x38,16,20,true,[8]),(0x58,4,5,false,[4,5])]
    (by decide +kernel) trivial

private theorem d52 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x15576745132301 :=
  node lb full 0x15576745132301 0 [(1,0,0x115576745132301),(0x12,1,0x115576745132301),(0x14,1,0x115576745132301),(0x16,1,0x115576745132301),(0x18,1,0x115576745132301)] [] [(0x35,4,5,false,[1,4]),(0x37,0,1,false,[0,1]),(0x57,0,1,false,[0,1]),(0x58,16,18,true,[3,8])]
    (by decide +kernel) ⟨d81 lb,d81 lb,d81 lb,d81 lb,d81 lb,trivial⟩

private theorem d51 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x37673545132301 :=
  node lb full 0x37673545132301 0 [(0x17,0x78,0x2878672545341201),(0x18,0x78675645,0x3878365614132301)] [] [(0x13,4,5,false,[1,4]),(0x38,4,5,false,[3,4])]
    (by decide +kernel) ⟨d54 lb,d71 lb,trivial⟩

private theorem d50 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x78363545132301 :=
  node lb full 0x78363545132301 0 [(0x18,0x78685746,0x3837671545132301),(0x37,0,0x3778363545132301)] [] [(0x16,16,20,true,[6]),(0x68,16,20,true,[8])]
    (by decide +kernel) ⟨d78 lb,d80 lb,trivial⟩

private theorem d49 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x57671545132301 :=
  node lb full 0x57671545132301 0 [(0x16,0,0x5716671545132301),(0x35,0,0x3767351545132301),(0x58,0,0x5857671545132301)] [] [(0x15,0,1,false,[0,1]),(0x18,0,1,false,[0,1])]
    (by decide +kernel) ⟨d76 lb,d74 lb,d79 lb,trivial⟩

private theorem d48 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x37671545132301 :=
  node lb full 0x37671545132301 0 [(0x16,0,0x3716671545132301),(0x35,0,0x3767351545132301),(0x38,0,0x3837671545132301)] [] [(0x13,0,1,false,[0,1]),(0x18,0,1,false,[0,1])]
    (by decide +kernel) ⟨d75 lb,d74 lb,d78 lb,trivial⟩

private theorem d47 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x16671545132301 :=
  node lb full 0x16671545132301 0 [(0x35,0,0x1667351545132301),(0x37,0,0x3716671545132301),(0x57,0,0x5716671545132301),(0x68,0,0x6816671545132301),(0x78,0x67584736251303,0x448784656341201)] [] [(0x67,0,1,false,[0])]
    (by decide +kernel) ⟨d73 lb,d75 lb,d76 lb,d77 lb,d60 lb,trivial⟩

private theorem d46 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x67351545132301 :=
  node lb full 0x67351545132301 0 [(0x16,0,0x1667351545132301),(0x37,0,0x3767351545132301),(0x78,0x584736251403,0x6848784656341201)] [] [(0x17,0,1,false,[0,1]),(0x18,0,1,false,[0,1]),(0x38,16,18,true,[8])]
    (by decide +kernel) ⟨d73 lb,d74 lb,d62 lb,trivial⟩

private theorem d45 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x68785614132301 :=
  node lb full 0x68785614132301 0 [(0x15,0,0x6878155614132301),(0x16,0,0x1668785614132301),(0x17,0x57,0x6878155614132301),(0x36,0,0x3878365614132301)] [] [(0x38,0,1,false,[0,1]),(0x46,16,18,true,[3,6]),(0x48,0,1,false,[0,1])]
    (by decide +kernel) ⟨d68 lb,d72 lb,d68 lb,d71 lb,trivial⟩

private theorem d44 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x78365614132301 :=
  node lb full 0x78365614132301 0 [(0x15,0,0x7836155614132301),(0x17,0x6857,0x3878155614132301),(0x38,0,0x3878365614132301)] [] [(0x34,16,18,true,[4]),(0x48,16,18,true,[8])]
    (by decide +kernel) ⟨d64 lb,d67 lb,d71 lb,trivial⟩

private theorem d43 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x37365614132301 :=
  node lb full 0x37365614132301 0 [(0x13,0,0x1337365614132301),(0x15,0,0x3736155614132301),(0x47,0,0x4737365614132301)] [] [(0x48,16,18,true,[8]),(0x78,16,21,true,[8])]
    (by decide +kernel) ⟨d69 lb,d63 lb,d70 lb,trivial⟩

private theorem d42 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x78155614132301 :=
  node lb full 0x78155614132301 0 [(0x36,0,0x7836155614132301),(0x38,0,0x3878155614132301),(0x58,0,0x7857155614132301),(0x68,0,0x6878155614132301)] [] [(0x45,5,5,false,[]),(0x46,16,18,true,[3,6]),(0x48,5,5,true,[8]),(0x56,4,4,false,[])]
    (by decide +kernel) ⟨d64 lb,d67 lb,d66 lb,d68 lb,trivial⟩

private theorem d41 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x57155614132301 :=
  node lb full 0x57155614132301 0 [(0x67,0,0x6757155614132301),(0x68,0x78574736251303,0x4804474656341201),(0x78,0,0x7857155614132301)] [] [(5,4,5,true,[3]),(0x25,4,5,true,[3]),(0x36,4,5,false,[5]),(0x37,4,5,false,[5]),(0x46,16,18,true,[3,6]),(0x47,16,18,true,[3,7]),(0x48,16,18,true,[3,8])]
    (by decide +kernel) ⟨d65 lb,d58 lb,d66 lb,trivial⟩

private theorem d40 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x36155614132301 :=
  node lb full 0x36155614132301 0 [(0x37,0,0x3736155614132301),(0x38,0x78,0x3736155614132301),(0x78,0,0x7836155614132301)] [] [(0x34,16,18,true,[4]),(0x35,16,4,false,[]),(0x45,5,5,false,[]),(0x47,16,18,true,[7]),(0x48,16,18,true,[8]),(0x57,4,5,false,[5]),(0x58,4,5,false,[5])]
    (by decide +kernel) ⟨d63 lb,d63 lb,d64 lb,trivial⟩

private theorem d39 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x68784656341201 :=
  node lb full 0x68784656341201 0 [(0x46,0,0x6848784656341201)] [] []
    (by decide +kernel) ⟨d62 lb,trivial⟩

private theorem d38 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x48784656341201 :=
  node lb full 0x48784656341201 0 [(4,0,0x448784656341201),(0x14,1,0x448784656341201),(0x26,0,0x4878264656341201),(0x28,0,0x2848784656341201),(0x68,0,0x6848784656341201)] [] []
    (by decide +kernel) ⟨d60 lb,d60 lb,d56 lb,d61 lb,d62 lb,trivial⟩

private theorem d37 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x27474656341201 :=
  node lb full 0x27474656341201 0 [(4,0,0x2704474656341201),(0x14,1,0x2704474656341201),(0x28,0,0x2827474656341201)] [] []
    (by decide +kernel) ⟨d57 lb,d57 lb,d59 lb,trivial⟩

private theorem d36 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x4474656341201 :=
  node lb full 0x4474656341201 1 [(0x26,0,0x447264656341201),(0x27,0,0x2704474656341201),(0x48,0,0x4804474656341201)] [] [(0x47,0,0,false,[]),(0x78,19,21,true,[6,8])]
    (by decide +kernel) ⟨d55 lb,d57 lb,d58 lb,trivial⟩

private theorem d35 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x78264656341201 :=
  node lb full 0x78264656341201 0 [(0x48,0,0x4878264656341201)] [] [(0x24,16,16,false,[]),(0x28,16,16,true,[8])]
    (by decide +kernel) ⟨d56 lb,trivial⟩

private theorem d34 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x47264656341201 :=
  node lb full 0x47264656341201 0 [(4,0,0x447264656341201),(0x14,1,0x447264656341201)] [] [(0x27,19,19,true,[7]),(0x28,16,19,true,[8]),(0x78,19,21,true,[8])]
    (by decide +kernel) ⟨d55 lb,d55 lb,trivial⟩

private theorem d33 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x78672545341201 :=
  node lb full 0x78672545341201 0 [(0x28,0,0x2878672545341201)] [] []
    (by decide +kernel) ⟨d54 lb,trivial⟩

private theorem d32 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x576745132301 :=
  node lb full 0x576745132301 0 [(0x15,0,0x15576745132301),(0x17,0x574737261403,0x37673545132301),(0x18,0x78675645,0x68785614132301),(0x35,0,0x37673545132301),(0x37,0,0x37576745132301),(0x58,0x7867564538271605,0x68785614132301)] [] []
    (by decide +kernel) ⟨d52 lb,d51 lb,d45 lb,d51 lb,d53 lb,d45 lb,trivial⟩

private theorem d31 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x673545132301 :=
  node lb full 0x673545132301 0 [(0x13,0,0x67351545132301),(0x17,0x5746,0x37671545132301),(0x18,0x78675645,0x78365614132301),(0x37,0,0x37673545132301),(0x38,0x7867,0x78363545132301),(0x78,0x584736251403,0x68784656341201)] [] []
    (by decide +kernel) ⟨d46 lb,d48 lb,d44 lb,d51 lb,d50 lb,d39 lb,trivial⟩

private theorem d30 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x363545132301 :=
  node lb full 0x363545132301 0 [(0x17,0x675645,0x37365614132301),(0x18,0x78675645,0x37365614132301),(0x78,0,0x78363545132301)] [] [(0x16,16,20,true,[6]),(0x67,16,20,true,[7]),(0x68,16,20,true,[8])]
    (by decide +kernel) ⟨d43 lb,d43 lb,d50 lb,trivial⟩

private theorem d29 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x671545132301 :=
  node lb full 0x671545132301 0 [(0x16,0,0x16671545132301),(0x35,0,0x67351545132301),(0x37,0,0x37671545132301),(0x57,0,0x57671545132301),(0x78,0x584736251403,0x48784656341201)] [] [(0x17,0,1,false,[0,1]),(0x18,0,1,false,[0,1])]
    (by decide +kernel) ⟨d47 lb,d46 lb,d48 lb,d49 lb,d38 lb,trivial⟩

private theorem d28 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x351545132301 :=
  node lb full 0x351545132301 0 [(0x67,0,0x67351545132301),(0x68,0x78,0x67351545132301),(0x78,0x7868,0x67351545132301)] [] [(0x16,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x18,0,1,false,[0,1]),(0x36,16,18,true,[6]),(0x37,16,18,true,[7]),(0x38,16,18,true,[8])]
    (by decide +kernel) ⟨d46 lb,d46 lb,d46 lb,trivial⟩

private theorem d27 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x785614132301 :=
  node lb full 0x785614132301 0 [(0x15,0,0x78155614132301),(0x17,0x6857,0x78155614132301),(0x36,0,0x78365614132301),(0x38,0x6857,0x78365614132301),(0x68,0,0x68785614132301)] [] [(0x46,16,18,true,[3,6]),(0x48,16,18,true,[3,8])]
    (by decide +kernel) ⟨d42 lb,d42 lb,d44 lb,d44 lb,d45 lb,trivial⟩

private theorem d26 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x365614132301 :=
  node lb full 0x365614132301 0 [(0x15,0,0x36155614132301),(0x37,0,0x37365614132301),(0x38,0x78,0x37365614132301),(0x78,0,0x78365614132301)] [] [(0x34,16,18,true,[4]),(0x47,16,18,true,[7]),(0x48,16,18,true,[8])]
    (by decide +kernel) ⟨d40 lb,d43 lb,d43 lb,d44 lb,trivial⟩

private theorem d25 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x155614132301 :=
  node lb full 0x155614132301 0 [(0x36,0,0x36155614132301),(0x57,0,0x57155614132301),(0x58,0x78,0x57155614132301),(0x67,0x574736251303,0x4474656341201),(0x68,0x78574736251303,0x4474656341201),(0x78,0,0x78155614132301)] [] [(0x45,5,5,false,[]),(0x46,16,18,true,[3,6]),(0x47,16,18,true,[3,7]),(0x48,16,18,true,[3,8]),(0x56,4,4,false,[])]
    (by decide +kernel) ⟨d40 lb,d41 lb,d41 lb,d36 lb,d36 lb,d42 lb,trivial⟩

private theorem d24 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x784656341201 :=
  node lb full 0x784656341201 0 [(0x26,0,0x78264656341201),(0x48,0,0x48784656341201),(0x68,0,0x68784656341201)] [] []
    (by decide +kernel) ⟨d35 lb,d38 lb,d39 lb,trivial⟩

private theorem d23 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x474656341201 :=
  node lb full 0x474656341201 0 [(4,0,0x4474656341201),(0x14,1,0x4474656341201),(0x26,0,0x47264656341201),(0x27,0,0x27474656341201)] [] [(0x78,19,21,true,[6,8])]
    (by decide +kernel) ⟨d36 lb,d36 lb,d34 lb,d37 lb,trivial⟩

private theorem d22 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x264656341201 :=
  node lb full 0x264656341201 0 [(0x47,0,0x47264656341201),(0x48,0x78,0x47264656341201),(0x78,0,0x78264656341201)] [] [(0x24,16,16,false,[]),(0x27,16,19,true,[7]),(0x28,16,19,true,[8])]
    (by decide +kernel) ⟨d34 lb,d34 lb,d35 lb,trivial⟩

private theorem d21 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x786745341201 :=
  node lb full 0x786745341201 0 [(0x25,0,0x78672545341201),(0x28,0x584736,0x78672545341201),(0x58,0x584736281706,0x78672545341201)] [] []
    (by decide +kernel) ⟨d33 lb,d33 lb,d33 lb,trivial⟩

private theorem d20 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x672545341201 :=
  node lb full 0x672545341201 0 [(0x78,0,0x78672545341201)] [] [(0x27,16,19,true,[7]),(0x28,16,19,true,[8])]
    (by decide +kernel) ⟨d33 lb,trivial⟩

private theorem d19 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x6745132301 :=
  node lb full 0x6745132301 0 [(0x15,0,0x671545132301),(0x17,0x5746,0x671545132301),(0x18,0x78675645,0x785614132301),(0x35,0,0x673545132301),(0x37,0x5746,0x673545132301),(0x57,0,0x576745132301),(0x58,0x7867564636251403,0x784656341201),(0x78,0x584736251403,0x784656341201)] [] []
    (by decide +kernel) ⟨d29 lb,d29 lb,d27 lb,d31 lb,d31 lb,d32 lb,d24 lb,d24 lb,trivial⟩

private theorem d18 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x3545132301 :=
  node lb full 0x3545132301 0 [(0x13,0,0x351545132301),(0x16,0x5645,0x365614132301),(0x17,0x675645,0x365614132301),(0x18,0x78675645,0x365614132301),(0x36,0,0x363545132301),(0x37,0x67,0x363545132301),(0x38,0x7867,0x363545132301),(0x67,0,0x673545132301),(0x68,0x78,0x673545132301),(0x78,0x7868,0x673545132301)] [] []
    (by decide +kernel) ⟨d28 lb,d26 lb,d26 lb,d26 lb,d30 lb,d30 lb,d30 lb,d31 lb,d31 lb,d31 lb,trivial⟩

private theorem d17 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x1545132301 :=
  node lb full 0x1545132301 0 [(0x35,0,0x351545132301),(0x67,0,0x671545132301),(0x68,0x78,0x671545132301),(0x78,0x7868,0x671545132301)] [] [(0x16,0,1,false,[0,1]),(0x17,0,1,false,[0,1]),(0x18,0,1,false,[0,1])]
    (by decide +kernel) ⟨d28 lb,d29 lb,d29 lb,d29 lb,trivial⟩

private theorem d16 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x5614132301 :=
  node lb full 0x5614132301 0 [(0x15,0,0x155614132301),(0x36,0,0x365614132301),(0x67,0x67564736251403,0x474656341201),(0x68,0x7867564736251403,0x474656341201),(0x78,0,0x785614132301)] [] [(0x46,16,18,true,[3,6]),(0x47,16,18,true,[3,7]),(0x48,16,18,true,[3,8])]
    (by decide +kernel) ⟨d25 lb,d26 lb,d23 lb,d23 lb,d27 lb,trivial⟩

private theorem d15 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x7856341201 :=
  node lb full 0x7856341201 0 [(0x46,0,0x784656341201),(0x48,0x6857,0x784656341201),(0x68,0x68574837,0x784656341201)] [] []
    (by decide +kernel) ⟨d24 lb,d24 lb,d24 lb,trivial⟩

private theorem d14 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x4656341201 :=
  node lb full 0x4656341201 0 [(0x26,0,0x264656341201),(0x47,0,0x474656341201),(0x48,0x78,0x474656341201),(0x78,0,0x784656341201)] [] []
    (by decide +kernel) ⟨d22 lb,d23 lb,d23 lb,d24 lb,trivial⟩

private theorem d13 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x6745341201 :=
  node lb full 0x6745341201 0 [(0x25,0,0x672545341201),(0x78,0,0x786745341201)] [] []
    (by decide +kernel) ⟨d20 lb,d21 lb,trivial⟩

private theorem d12 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x2545341201 :=
  node lb full 0x2545341201 0 [(0x67,0,0x672545341201),(0x68,0x78,0x672545341201),(0x78,0x7868,0x672545341201)] [] [(0x26,16,19,true,[6]),(0x27,16,19,true,[7]),(0x28,16,19,true,[8])]
    (by decide +kernel) ⟨d20 lb,d20 lb,d20 lb,trivial⟩

private theorem d11 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x67452301 :=
  node lb full 0x67452301 0 [(0x13,0,0x6745132301),(0x15,0x3524,0x6745132301),(0x17,0x57463524,0x6745132301),(0x18,0x786756453423,0x7856341201),(0x35,0x35241504,0x6745132301),(0x37,0x574635241504,0x6745132301),(0x38,0x7867564534231403,0x7856341201),(0x57,0x37261504,0x6745132301),(0x58,0x7867564636251403,0x7856341201),(0x78,0x584736251403,0x7856341201)] [] []
    (by decide +kernel) ⟨d19 lb,d19 lb,d19 lb,d15 lb,d19 lb,d19 lb,d15 lb,d19 lb,d15 lb,d15 lb,trivial⟩

private theorem d10 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x45132301 :=
  node lb full 0x45132301 0 [(0x15,0,0x1545132301),(0x16,0x5645,0x5614132301),(0x17,0x675645,0x5614132301),(0x18,0x78675645,0x5614132301),(0x35,0,0x3545132301),(0x56,0x564636251403,0x4656341201),(0x57,0x67564636251403,0x4656341201),(0x58,0x7867564636251403,0x4656341201),(0x67,0,0x6745132301),(0x68,0x78,0x6745132301),(0x78,0x7868,0x6745132301)] [] []
    (by decide +kernel) ⟨d17 lb,d16 lb,d16 lb,d16 lb,d18 lb,d14 lb,d14 lb,d14 lb,d19 lb,d19 lb,d19 lb,trivial⟩

private theorem d9 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x14132301 :=
  node lb full 0x14132301 0 [(0x56,0,0x5614132301),(0x57,0x67,0x5614132301),(0x58,0x7867,0x5614132301),(0x67,0x6757,0x5614132301),(0x68,0x786757,0x5614132301),(0x78,0x6857,0x5614132301)] [] [(0x45,16,18,true,[3,5]),(0x46,16,18,true,[3,6]),(0x47,16,18,true,[3,7]),(0x48,16,18,true,[3,8])]
    (by decide +kernel) ⟨d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,d16 lb,trivial⟩

private theorem d8 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x56341201 :=
  node lb full 0x56341201 0 [(0x46,0,0x4656341201),(0x47,0x6756,0x6745341201),(0x48,0x786756,0x6745341201),(0x67,0x67564736,0x6745341201),(0x68,0x7867564736,0x6745341201),(0x78,0,0x7856341201)] [] []
    (by decide +kernel) ⟨d14 lb,d13 lb,d13 lb,d13 lb,d13 lb,d15 lb,trivial⟩

private theorem d7 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x45341201 :=
  node lb full 0x45341201 0 [(0x25,0,0x2545341201),(0x67,0,0x6745341201),(0x68,0x78,0x6745341201),(0x78,0x7868,0x6745341201)] [] []
    (by decide +kernel) ⟨d12 lb,d13 lb,d13 lb,d13 lb,trivial⟩

private theorem d6 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x452301 :=
  node lb full 0x452301 0 [(0x13,0,0x45132301),(0x15,0x3524,0x45132301),(0x16,0x56453423,0x56341201),(0x17,0x6756453423,0x56341201),(0x18,0x786756453423,0x56341201),(0x35,0x35241504,0x45132301),(0x36,0x564534231403,0x56341201),(0x37,0x67564534231403,0x56341201),(0x38,0x7867564534231403,0x56341201),(0x56,0x564636251403,0x56341201),(0x57,0x67564636251403,0x56341201),(0x58,0x7867564636251403,0x56341201),(0x67,0,0x67452301),(0x68,0x78,0x67452301),(0x78,0x7868,0x67452301)] [] []
    (by decide +kernel) ⟨d10 lb,d10 lb,d8 lb,d8 lb,d8 lb,d10 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d11 lb,d11 lb,d11 lb,trivial⟩

private theorem d5 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x132301 :=
  node lb full 0x132301 0 [(0x14,0,0x14132301),(0x15,0x45,0x14132301),(0x16,0x5645,0x14132301),(0x17,0x675645,0x14132301),(0x18,0x78675645,0x14132301),(0x45,0,0x45132301),(0x46,0x56,0x45132301),(0x47,0x6756,0x45132301),(0x48,0x786756,0x45132301),(0x56,0x5646,0x45132301),(0x57,0x675646,0x45132301),(0x58,0x78675646,0x45132301),(0x67,0x5746,0x45132301),(0x68,0x785746,0x45132301),(0x78,0x78685746,0x45132301)] [] []
    (by decide +kernel) ⟨d9 lb,d9 lb,d9 lb,d9 lb,d9 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,d10 lb,trivial⟩

private theorem d4 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x341201 :=
  node lb full 0x341201 0 [(0x45,0,0x45341201),(0x46,0x56,0x45341201),(0x47,0x6756,0x45341201),(0x48,0x786756,0x45341201),(0x56,0,0x56341201),(0x57,0x67,0x56341201),(0x58,0x7867,0x56341201),(0x67,0x6757,0x56341201),(0x68,0x786757,0x56341201),(0x78,0x6857,0x56341201)] [] []
    (by decide +kernel) ⟨d7 lb,d7 lb,d7 lb,d7 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,d8 lb,trivial⟩

private theorem d3 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x2301 :=
  node lb full 0x2301 0 [(0x13,0,0x132301),(0x14,0x3423,0x341201),(0x15,0x453423,0x341201),(0x16,0x56453423,0x341201),(0x17,0x6756453423,0x341201),(0x18,0x786756453423,0x341201),(0x34,0x34231403,0x341201),(0x35,0x4534231403,0x341201),(0x36,0x564534231403,0x341201),(0x37,0x67564534231403,0x341201),(0x38,0x7867564534231403,0x341201),(0x45,0,0x452301),(0x46,0x56,0x452301),(0x47,0x6756,0x452301),(0x48,0x786756,0x452301),(0x56,0x5646,0x452301),(0x57,0x675646,0x452301),(0x58,0x78675646,0x452301),(0x67,0x5746,0x452301),(0x68,0x785746,0x452301),(0x78,0x78685746,0x452301)] [] []
    (by decide +kernel) ⟨d5 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,d6 lb,trivial⟩

private theorem d2 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0x1201 :=
  node lb full 0x1201 0 [(0x34,0,0x341201),(0x35,0x45,0x341201),(0x36,0x5645,0x341201),(0x37,0x675645,0x341201),(0x38,0x78675645,0x341201),(0x45,0x4535,0x341201),(0x46,0x564535,0x341201),(0x47,0x67564535,0x341201),(0x48,0x7867564535,0x341201),(0x56,0x4635,0x341201),(0x57,0x674635,0x341201),(0x58,0x78674635,0x341201),(0x67,0x67574635,0x341201),(0x68,0x7867574635,0x341201),(0x78,0x68574635,0x341201)] [] []
    (by decide +kernel) ⟨d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,d4 lb,trivial⟩

private theorem d1 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 1 :=
  node lb full 1 0 [(0x12,0,0x1201),(0x13,0x23,0x1201),(0x14,0x3423,0x1201),(0x15,0x453423,0x1201),(0x16,0x56453423,0x1201),(0x17,0x6756453423,0x1201),(0x18,0x786756453423,0x1201),(0x23,0,0x2301),(0x24,0x34,0x2301),(0x25,0x4534,0x2301),(0x26,0x564534,0x2301),(0x27,0x67564534,0x2301),(0x28,0x7867564534,0x2301),(0x34,0x3424,0x2301),(0x35,0x453424,0x2301),(0x36,0x56453424,0x2301),(0x37,0x6756453424,0x2301),(0x38,0x786756453424,0x2301),(0x45,0x3524,0x2301),(0x46,0x563524,0x2301),(0x47,0x67563524,0x2301),(0x48,0x7867563524,0x2301),(0x56,0x56463524,0x2301),(0x57,0x6756463524,0x2301),(0x58,0x786756463524,0x2301),(0x67,0x57463524,0x2301),(0x68,0x7857463524,0x2301),(0x78,0x786857463524,0x2301)] [] []
    (by decide +kernel) ⟨d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d2 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,d3 lb,trivial⟩

private theorem d0 (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0 :=
  node lb full 0 0 [(1,0,1),(2,0x12,1),(3,0x2312,1),(4,0x342312,1),(5,0x45342312,1),(6,0x5645342312,1),(7,0x675645342312,1),(8,0x78675645342312,1),(0x12,0x1202,1),(0x13,0x231202,1),(0x14,0x34231202,1),(0x15,0x4534231202,1),(0x16,0x564534231202,1),(0x17,0x67564534231202,1),(0x18,0x7867564534231202,1),(0x23,0x1302,1),(0x24,0x341302,1),(0x25,0x45341302,1),(0x26,0x5645341302,1),(0x27,0x675645341302,1),(0x28,0x78675645341302,1),(0x34,0x34241302,1),(0x35,0x4534241302,1),(0x36,0x564534241302,1),(0x37,0x67564534241302,1),(0x38,0x7867564534241302,1),(0x45,0x35241302,1),(0x46,0x5635241302,1),(0x47,0x675635241302,1),(0x48,0x78675635241302,1),(0x56,0x564635241302,1),(0x57,0x67564635241302,1),(0x58,0x7867564635241302,1),(0x67,0x574635241302,1),(0x68,0x78574635241302,1),(0x78,0x7868574635241302,1)] [] []
    (by decide +kernel) ⟨d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,d1 lb,trivial⟩

theorem certificate (lb : PinCuts.Costs 9 4 16) : Excludes 9 4 16 0 := d0 lb
open LayerCuts

theorem nine (gs : Net (Fin 9)) (out : List (Fin 9)) (nd : out.Nodup)
    (len : out.length = 4) (ok : Selects gs out) : 17 ≤ gs.length := by
  have h := singleton gs out nd ok
  rw [len] at h
  have rich : Rich (Layer 4) (List.finRange 9) 4 := by
    intro b hb l _
    exact ⟨fun i => decide (i ∈ b),⟨b,hb,l,by simp⟩,by simp⟩
  have en : EnumW 9 := by decide +kernel
  exact PinCuts.m9 certificate false _ _ gs en.1 List.length_finRange rich
    (fun i hi => (hi (en.2 i)).elim) h

theorem lower27 (gs : Net (Fin 13)) (out : List (Fin 13)) (nd : out.Nodup)
    (len : out.length = 6) (ok : Selects gs out) : 27 ≤ gs.length :=
  PathBounds.fromBound 27 (PinCuts.plus27 certificate) gs out nd len ok

#print axioms certificate
#print axioms nine
#print axioms lower27

end Order9

/-!
A path-only obstruction without a size restriction would be false.
This network uses three fresh pairs and has short extreme paths.
-/
namespace Routes17
open Packed LayerCuts

def p : N 9 := [(0,1),(1,2),(3,4),(4,5),(2,5),(2,6),(7,8),(8,6),(2,7),
  (8,7),(8,4),(7,4),(7,3),(4,3),(4,1),(3,1),(3,0)]
def winners : List (W 9) := [0,1,5,6]

def fresh : N 9 → List (W 9) → N 9
  | [], _ => []
  | (a,b) :: q, used =>
    let t := fresh q (a :: b :: used)
    if a ∈ used ∨ b ∈ used then t else (a,b) :: t

theorem shape : p.length = 17 ∧ winners.Nodup ∧ winners.length = 4 ∧
    fresh p [] = [(0,1),(3,4),(7,8)] ∧
    ∀ i : W 9, (path false i p).2 = 2 ∧ (path true i p).2 ≤ 3 := by decide +kernel

theorem correct : Selects p winners := by
  have good : ∀ i j : W 9, i ∉ winners → j ∈ winners →
      source (eval (allBits 9) p) i j = 0 := by decide +kernel
  intro x i j hi hj h
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,lt,eq⟩ := encode x
  have member : View 9 (eval (allBits 9) p) (run p x) := by
    rw [evalView]
    exact ⟨x,⟨z,lt,by simp only [allBits,Nat.testBit_two_pow_sub_one,lt,decide_true],eq⟩,rfl⟩
  obtain ⟨w,l,on,e⟩ := member
  have a := (sourceBit (eval (allBits 9) p) i j w).mpr
    ⟨l,on,by rw [e]; exact h,by rw [e]; exact Bool.eq_false_iff.mpr bad⟩
  simp [good i j hi hj] at a

theorem layer : Collapses p (Layer 4) :=
  singleton p winners shape.2.1 correct

#print axioms shape
#print axioms correct
#print axioms layer
end Routes17
