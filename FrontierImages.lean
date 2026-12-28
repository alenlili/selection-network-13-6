import FrontierCases

/-! Terminal exclusions used in the thirteen-wire reduction. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace Frontier
open LastLayer Packed LayerCuts

theorem end2430 (h : Pending) : Excludes 13 6 29 0x67288b8a9a78462445022301 :=
  shadow 0x67288b8a9a78462445022301 true false 0x277a7989672445022301 0 0xbcac9c8c7c true [7]
    h.p122 (by decide +kernel)

theorem end2431 (h : Pending) : Excludes 13 6 29 0x69288b6a8a9a78462445022301 :=
  shadow 0x69288b6a8a9a78462445022301 false true 0x611545132301 0x588a698978 0xbcac9c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end2432 (h : Pending) : Excludes 13 6 29 0x8b288c6b6a8a9a78462445022301 :=
  shadow 0x8b288c6b6a8a9a78462445022301 true false 0x277a7989672445022301 0xb94b 0xbcab9b8b7b6b true [11]
    h.p122 (by decide +kernel)

theorem end2433 (h : Pending) : Excludes 13 6 29 0x68288b8a9a78462445022301 :=
  shadow 0x68288b8a9a78462445022301 true false 0x277a7989672445022301 0 0xbcac9c8c67 true [8]
    h.p122 (by decide +kernel)

theorem end2434 (h : Pending) : Excludes 13 6 29 0x68288b6a8a9a78462445022301 :=
  shadow 0x68288b6a8a9a78462445022301 false false 0x46694868785624022301 0 0xbcac9a8c7a6c5a4c2c false []
    h.p119 (by decide +kernel)

theorem end2435 : Excludes 13 6 29 0x5b288c6b6a8a9a78462445022301 :=
  shadow 0x5b288c6b6a8a9a78462445022301 false false 0xa9494868785624022301 0x6b 0xbcac9a8c7a6c5a4c2c false []
    f117 (by decide +kernel)

theorem end2436 : Excludes 13 6 29 0x264a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x264a8a688c6a166aacbc9a68785614132301 0x4a8a688c6a166aacbc9a68785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2437 : Excludes 13 6 29 0x7c288c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x7c288c6b6a8a9a78462445022301 0x288c6b6a8a9a78462445022301 0 (0x7c,25,25,false,[]) (by decide +kernel)

theorem end2439 : Excludes 13 6 29 0x7b288b8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x7b288b8a9a78462445022301 0x288b8a9a78462445022301 0 (0x7b,25,25,true,[10]) (by decide +kernel)

theorem end2440 (h : Pending) : Excludes 13 6 29 0x6c288c6b6a8a9a78462445022301 :=
  shadow 0x6c288c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x27b94b 0xac9c8c7c6c false [6]
    h.p88 (by decide +kernel)

theorem end2443 : Excludes 13 6 29 0x7b288b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x7b288b6a8a9a78462445022301 0x288b6a8a9a78462445022301 0 (0x7b,25,25,false,[]) (by decide +kernel)

theorem end2444 : Excludes 13 6 29 0x5c288c6b6a8a9a78462445022301 :=
  shadow 0x5c288c6b6a8a9a78462445022301 false false 0x5414132301 0xaba38a688967 0xac9c8a7a6a48392c1706 false []
    f12 (by decide +kernel)

theorem end2445 (h : Pending) : Excludes 13 6 29 0x46277bab7989672445022301 :=
  shadow 0x46277bab7989672445022301 false true 0x6376735452301 0x566989 0xbc9c8a67574735251a0c false [0]
    h.p48 (by decide +kernel)

theorem end2446 (h : Pending) : Excludes 13 6 29 0x4a277bab7989672445022301 :=
  shadow 0x4a277bab7989672445022301 false false 0x7a7989672445022301 0x27 0xbcac4c false [4]
    h.p88 (by decide +kernel)

theorem end2447 (h : Pending) : Excludes 13 6 29 0x4c277bab7989672445022301 :=
  shadow 0x4c277bab7989672445022301 false true 0x7a7989672445022301 0x94 0xbcab9c8b7a6b584a36291b0c false [0]
    h.p88 (by decide +kernel)

theorem end2448 (h : Pending) : Excludes 13 6 29 0x47277bab7989672445022301 :=
  shadow 0x47277bab7989672445022301 false true 0x477989672445022301 0 0xbc5a47382c1609 false []
    h.p92 (by decide +kernel)

theorem end2449 : Excludes 13 6 29 0xbc288b8a9a78462445022301 :=
  shadow 0xbc288b8a9a78462445022301 false false 0x5414132301 0x618a688967 0xbcac9a8b7c6a594837261b0c false [0]
    f12 (by decide +kernel)

theorem end2451 (h : Pending) : Excludes 13 6 29 0x4b288b8a9a78462445022301 :=
  shadow 0x4b288b8a9a78462445022301 false false 0x7a7989672445022301 0x27 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end2452 (h : Pending) : Excludes 13 6 29 0x4c288c6b6a8a9a78462445022301 :=
  shadow 0x4c288c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x274b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end2455 (h : Pending) : Excludes 13 6 29 0x46277a7989672445022301 :=
  shadow 0x46277a7989672445022301 false true 0x6376735452301 0x5668 0xbcac9c896757473525190c false [0]
    h.p48 (by decide +kernel)

theorem end2457 : Excludes 13 6 29 0xbc288b6a8a9a78462445022301 :=
  shadow 0xbc288b6a8a9a78462445022301 false false 0x5414132301 0x61a38a688967 0xbcac9a8b7c6a594837261b0c false [0]
    f12 (by decide +kernel)

theorem end2458 (h : Pending) : Excludes 13 6 29 0x47277a7989672445022301 :=
  shadow 0x47277a7989672445022301 false true 0x4668785624022301 0 0xbcac8979695946372c1508 false []
    h.p75 (by decide +kernel)

theorem end2459 (h : Pending) : Excludes 13 6 29 0x4b288b6a8a9a78462445022301 :=
  shadow 0x4b288b6a8a9a78462445022301 false false 0x7a7989672445022301 0x2749 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end2461 (h : Pending) : Excludes 13 6 29 0x3c277bab7989672445022301 :=
  shadow 0x3c277bab7989672445022301 false false 0xab89376735452301 0x308 0xbcac7a6c59483a2c0c false [0]
    h.p67 (by decide +kernel)

theorem end2462 (h : Pending) : Excludes 13 6 29 0x3c077bab7989672445022301 :=
  shadow 0x3c077bab7989672445022301 false false 0xab89376735452301 8 0xbcac7a6c59483a2c0c false []
    h.p67 (by decide +kernel)

theorem end2463 (h : Pending) : Excludes 13 6 29 0x8cab188916671545132301 :=
  shadow 0x8cab188916671545132301 false false 0x201 0x9a4878465634 0xbcac9c8b7b67584736251c03 false []
    h.p0 (by decide +kernel)

theorem end2464 : Excludes 13 6 29 0x3b344a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b344a6a36166a3cacbc9a3868785614132301 0x344a6a36166a3cacbc9a3868785614132301 0 (0x3b,20,20,true,[4]) (by decide +kernel)

theorem end2465 (h : Pending) : Excludes 13 6 29 0x13077bab7989672445022301 :=
  shadow 0x13077bab7989672445022301 true false 0x13340201 0x66a9a687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2466 (h : Pending) : Excludes 13 6 29 0x35277bab7989672445022301 :=
  shadow 0x35277bab7989672445022301 true false 0x13340201 0x166a9a687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end2468 (h : Pending) : Excludes 13 6 29 0x38277bab7989672445022301 :=
  shadow 0x38277bab7989672445022301 false true 0x32301 0x17798972671445 0xbcac9a8c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2469 (h : Pending) : Excludes 13 6 29 0x1a277bab7989672445022301 :=
  shadow 0x1a277bab7989672445022301 false false 0x7a7989672445022301 0x27 0xbcac1c false [1]
    h.p88 (by decide +kernel)

theorem end2470 (h : Pending) : Excludes 13 6 29 0x38077bab7989672445022301 :=
  shadow 0x38077bab7989672445022301 false true 0x32301 0x798972671445 0xbcac9a8c2a1a0c false []
    h.p1 (by decide +kernel)

theorem end2471 (h : Pending) : Excludes 13 6 29 0x1a077bab7989672445022301 :=
  shadow 0x1a077bab7989672445022301 false false 0x7a7989672445022301 7 0xbcac1c false [1]
    h.p88 (by decide +kernel)

theorem end2472 (h : Pending) : Excludes 13 6 29 0x6aab188916671545132301 :=
  shadow 0x6aab188916671545132301 false false 0x3376735452301 0x89 0xbc7a574635241c02 false []
    h.p47 (by decide +kernel)

theorem end2473 : Excludes 13 6 29 0x234a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x234a6a3a36166a3cacbc9a3868785614132301 0x4a6a3a36166a3cacbc9a3868785614132301 0 (0x23,16,16,false,[2]) (by decide +kernel)

theorem end2475 (h : Pending) : Excludes 13 6 29 0x17277bab7989672445022301 :=
  shadow 0x17277bab7989672445022301 false false 0x17671545132301 0x6889 0xbcac8c5a48392c06 false []
    h.p52 (by decide +kernel)

theorem end2476 (h : Pending) : Excludes 13 6 29 0x17077bab7989672445022301 :=
  shadow 0x17077bab7989672445022301 false false 0x17671545132301 0x6889 0xbcac9a8c6c59483a260c false []
    h.p52 (by decide +kernel)

theorem end2477 (h : Pending) : Excludes 13 6 29 0x13077a7989672445022301 :=
  shadow 0x13077a7989672445022301 true false 0x13340201 0x669687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2478 : Excludes 13 6 29 0x5a277a7989672445022301 :=
  shadow 0x5a277a7989672445022301 false false 0x5414132301 0x688967 0xbcac8c48392c1706 false []
    f12 (by decide +kernel)

theorem end2479 (h : Pending) : Excludes 13 6 29 0x1bbc04488a9a784656340201 :=
  shadow 0x1bbc04488a9a784656340201 true false 0x13340201 0x6688a9a7856 0x6c463b true [6]
    h.p3 (by decide +kernel)

theorem end2480 (h : Pending) : Excludes 13 6 29 0x3b277a7989672445022301 :=
  shadow 0x3b277a7989672445022301 true false 0x13340201 0x1669687856 0xbc9a8a7a6a5a4a3a12 true [11]
    h.p3 (by decide +kernel)

theorem end2481 (h : Pending) : Excludes 13 6 29 0x38277a7989672445022301 :=
  shadow 0x38277a7989672445022301 false true 0x32301 0x177872671445 0xbcac8c29190c false [0]
    h.p1 (by decide +kernel)

theorem end2482 (h : Pending) : Excludes 13 6 29 0x38077a7989672445022301 :=
  shadow 0x38077a7989672445022301 false true 0x32301 0x7872671445 0xbcac8c29190c false []
    h.p1 (by decide +kernel)

theorem end2483 (h : Pending) : Excludes 13 6 29 0x3b077a7989672445022301 :=
  shadow 0x3b077a7989672445022301 true false 0x13340201 0x669687856 0xbc9a8a7a6a5a4a3a12 true [11]
    h.p3 (by decide +kernel)

theorem end2484 (h : Pending) : Excludes 13 6 29 0x37277a7989672445022301 :=
  shadow 0x37277a7989672445022301 false false 0x465641132301 0x7578 0xbcac8c675945342c1807 false []
    h.p25 (by decide +kernel)

theorem end2485 (h : Pending) : Excludes 13 6 29 0x17077a7989672445022301 :=
  shadow 0x17077a7989672445022301 false false 0x465641132301 0x5778 0xbcac7c6c58473925140c false []
    h.p25 (by decide +kernel)

theorem end2486 (h : Pending) : Excludes 13 6 29 0x35277a7989672445022301 :=
  shadow 0x35277a7989672445022301 true false 0x13340201 0x1669687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end2487 (h : Pending) : Excludes 13 6 29 0x359a784656340201 :=
  shadow 0x359a784656340201 false false 0x201 0x89675434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end2488 (h : Pending) : Excludes 13 6 29 0x8a9bab89474656340201 :=
  shadow 0x8a9bab89474656340201 false false 0x201 0xa98947465634 0xbcac9a8c false [8]
    h.p0 (by decide +kernel)

theorem end2489 (h : Pending) : Excludes 13 6 29 0x9bacbc9a48784656340201 :=
  shadow 0x9bacbc9a48784656340201 false false 0x201 0xba9a4878465634 0xbcab9c false [9]
    h.p0 (by decide +kernel)

theorem end2490 (h : Pending) : Excludes 13 6 29 0xacab89474656340201 :=
  shadow 0xacab89474656340201 false false 0x201 0x8947465634 0xbcac2b1a0c false [0]
    h.p0 (by decide +kernel)

theorem end2491 (h : Pending) : Excludes 13 6 29 0x9c9a7856340201 :=
  shadow 0x9c9a7856340201 false false 0x201 0x785634 0xac9c2a190c false [0]
    h.p0 (by decide +kernel)

theorem end2492 (h : Pending) : Excludes 13 6 29 0x137a7989672445022301 :=
  shadow 0x137a7989672445022301 true false 0x13340201 0x69687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2493 (h : Pending) : Excludes 13 6 29 0x35077a7989672445022301 :=
  shadow 0x35077a7989672445022301 true false 0x13340201 0x669687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end2494 (h : Pending) : Excludes 13 6 29 0x137bab7989672445022301 :=
  shadow 0x137bab7989672445022301 true false 0x13340201 0x6a9a687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2495 (h : Pending) : Excludes 13 6 29 0x35077bab7989672445022301 :=
  shadow 0x35077bab7989672445022301 true false 0x13340201 0x66a9a687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end2496 (h : Pending) : Excludes 13 6 29 0x9abc16699a68785614132301 :=
  shadow 0x9abc16699a68785614132301 true false 0x23131201 0x9a5158576745 0xac9b8c786b5b4837261504 true [8]
    h.p6 (by decide +kernel)

theorem end2497 (h : Pending) : Excludes 13 6 29 0x3c288b8a9a78462445022301 :=
  shadow 0x3c288b8a9a78462445022301 true false 0x2445131201 0x277a798967 0xab9b8b7b6b4b3b1301 true [12]
    h.p16 (by decide +kernel)

theorem end2498 (h : Pending) : Excludes 13 6 29 0x3c088b8a9a78462445022301 :=
  shadow 0x3c088b8a9a78462445022301 true false 0x2445131201 0x177a798967 0xab9b8b7b6b4b3b1301 true [12]
    h.p16 (by decide +kernel)

theorem end2499 (h : Pending) : Excludes 13 6 29 0x16288c6b6a8a9a78462445022301 :=
  shadow 0x16288c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x27b94b 0xac9c8c7c6c1c false [1]
    h.p88 (by decide +kernel)

theorem end2500 : Excludes 13 6 29 0x14288c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x14288c6b6a8a9a78462445022301 0x288c6b6a8a9a78462445022301 0 (0x14,2,4,false,[0]) (by decide +kernel)

theorem end2501 (h : Pending) : Excludes 13 6 29 0x9bbc16699a68785614132301 :=
  shadow 0x9bbc16699a68785614132301 false false 0x699a68785641132301 0 0xbcab9c6c4c1c false []
    h.p82 (by decide +kernel)

theorem end2502 (h : Pending) : Excludes 13 6 29 0x89bc9a1778155614132301 :=
  shadow 0x89bc9a1778155614132301 true false 0x155614132301 0xab8917 0xbcac9c true [9]
    h.p31 (by decide +kernel)

theorem end2503 (h : Pending) : Excludes 13 6 29 0x7cbc9a1778155614132301 :=
  shadow 0x7cbc9a1778155614132301 true false 0x155614132301 0x9a1778 0 true [12]
    h.p31 (by decide +kernel)

theorem end2504 (h : Pending) : Excludes 13 6 29 0x9cbc9a1778155614132301 :=
  shadow 0x9cbc9a1778155614132301 true false 0x155614132301 0x9a1778 0 true [12]
    h.p31 (by decide +kernel)

theorem end2505 : Excludes 13 6 29 0x376a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x376a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x37,21,21,true,[10]) (by decide +kernel)

theorem end2506 : Excludes 13 6 29 0x37ac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37ac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x37,21,21,false,[]) (by decide +kernel)

theorem end2507 : Excludes 13 6 29 0x374a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x374a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x37,21,21,false,[]) (by decide +kernel)

theorem end2508 : Excludes 13 6 29 0x676aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x67,4,4,false,[]) (by decide +kernel)

theorem end2509 : Excludes 13 6 29 0x673a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x673a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x67,21,21,true,[10]) (by decide +kernel)

theorem end2510 : Excludes 13 6 29 0x67ac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67ac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x67,21,21,false,[]) (by decide +kernel)

theorem end2511 : Excludes 13 6 29 0x674a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x674a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x67,21,21,false,[]) (by decide +kernel)

theorem end2512 : Excludes 13 6 29 0x14088c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x14088c6b6a8a9a78462445022301 0x88c6b6a8a9a78462445022301 0 (0x14,2,4,false,[2]) (by decide +kernel)

theorem end2513 (h : Pending) : Excludes 13 6 29 0x13088c6b6a8a9a78462445022301 :=
  shadow 0x13088c6b6a8a9a78462445022301 true false 0x2445131201 0x177b4a49798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end2514 (h : Pending) : Excludes 13 6 29 0x16088c6b6a8a9a78462445022301 :=
  shadow 0x16088c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x7b94b 0xac9c8c7c6c1c false [1]
    h.p88 (by decide +kernel)

theorem end2515 : Excludes 13 6 29 0x273aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x273aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2516 : Excludes 13 6 29 0x276a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x276a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x27,21,21,true,[10]) (by decide +kernel)

theorem end2517 : Excludes 13 6 29 0x27ac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27ac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2518 (h : Pending) : Excludes 13 6 29 0x693a166aacbc9a68785614132301 :=
  shadow 0x693a166aacbc9a68785614132301 false true 0x201 0x6249929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end2519 (h : Pending) : Excludes 13 6 29 0x698c3a166aacbc9a68785614132301 :=
  shadow 0x698c3a166aacbc9a68785614132301 false true 0x201 0xb06249929bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end2520 (h : Pending) : Excludes 13 6 29 0x12bc04488a9a784656340201 :=
  shadow 0x12bc04488a9a784656340201 true false 0x4878465634120201 0x9a04 0xac9b7b6c573b true [6]
    h.p66 (by decide +kernel)

theorem end2521 (h : Pending) : Excludes 13 6 29 0x576a6c36166aacbc9a3868785614132301 :=
  shadow 0x576a6c36166aacbc9a3868785614132301 false true 0x201 0x292b6242299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end2522 (h : Pending) : Excludes 13 6 29 0x253a166aacbc9a68785614132301 :=
  shadow 0x253a166aacbc9a68785614132301 false true 0x32301 0x935599bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2523 (h : Pending) : Excludes 13 6 29 0x258c3a166aacbc9a68785614132301 :=
  shadow 0x258c3a166aacbc9a68785614132301 false false 0x37576745132301 0xa591159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end2524 (h : Pending) : Excludes 13 6 29 0x24bc04488a9a784656340201 :=
  shadow 0x24bc04488a9a784656340201 false false 0x8115576745132301 0x9a 0xbcab9c7b6c584b3c281b0c false []
    h.p72 (by decide +kernel)

theorem end2525 (h : Pending) : Excludes 13 6 29 0x39288b8a9a78462445022301 :=
  shadow 0x39288b8a9a78462445022301 false true 0x32301 0x18898278461445 0xbc9c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2526 : Excludes 13 6 29 0x2c9a1778155614132301 :=
  early ThreeLayers.validThirteen 0x2c9a1778155614132301 0x9a1778155614132301 0 (0x2c,2,3,false,[2]) (by decide +kernel)

theorem end2527 (h : Pending) : Excludes 13 6 29 0x353a166aacbc9a68785614132301 :=
  shadow 0x353a166aacbc9a68785614132301 false true 0x201 0x6942299bab8947465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end2528 (h : Pending) : Excludes 13 6 29 0x358c3a166aacbc9a68785614132301 :=
  shadow 0x358c3a166aacbc9a68785614132301 false true 0x201 0xb6942299bab8947465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end2529 : Excludes 13 6 29 0x36a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x36a6c36166aacbc9a3868785614132301 0x6a6c36166aacbc9a3868785614132301 0 (3,18,4,false,[0]) (by decide +kernel)

theorem end2530 (h : Pending) : Excludes 13 6 29 0x3c088b6a8a9a78462445022301 :=
  shadow 0x3c088b6a8a9a78462445022301 true false 0x2445131201 0x177a49798967 0xab9b8b7b6b4b3b1301 true [12]
    h.p16 (by decide +kernel)

theorem end2531 (h : Pending) : Excludes 13 6 29 0x39288c6b6a8a9a78462445022301 :=
  shadow 0x39288c6b6a8a9a78462445022301 false true 0x32301 0x188a69628278461445 0xbcab9c2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end2532 (h : Pending) : Excludes 13 6 29 0x3c288b6a8a9a78462445022301 :=
  shadow 0x3c288b6a8a9a78462445022301 true false 0x2445131201 0x277a49798967 0xab9b8b7b6b4b3b1301 true [12]
    h.p16 (by decide +kernel)

theorem end2533 : Excludes 13 6 29 0x2bac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2bac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2534 (h : Pending) : Excludes 13 6 29 0x39088c6b6a8a9a78462445022301 :=
  shadow 0x39088c6b6a8a9a78462445022301 false true 0x32301 0x8a69628278461445 0xbcab9c2b1b0c false []
    h.p1 (by decide +kernel)

theorem end2535 (h : Pending) : Excludes 13 6 29 0x39088b8a9a78462445022301 :=
  shadow 0x39088b8a9a78462445022301 false true 0x32301 0x898278461445 0xbc9c2a1a0c false []
    h.p1 (by decide +kernel)

theorem end2536 : Excludes 13 6 29 0x2b8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b8a8c6a166aacbc9a68785614132301 0x8a8c6a166aacbc9a68785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end2537 : Excludes 13 6 29 0x2b4a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b4a8a8c6a166aacbc9a68785614132301 0x4a8a8c6a166aacbc9a68785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2538 : Excludes 13 6 29 0x36a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x36a36166a3cacbc9a3868785614132301 0x6a36166a3cacbc9a3868785614132301 0 (3,18,4,false,[0]) (by decide +kernel)

theorem end2539 : Excludes 13 6 29 0x2b3aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b3aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2540 (h : Pending) : Excludes 13 6 29 0xb6a36166a3cacbc9a3868785614132301 :=
  shadow 0xb6a36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a35155a3bab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end2541 (h : Pending) : Excludes 13 6 29 0x5b6a6c36166aacbc9a3868785614132301 :=
  shadow 0x5b6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x5a5b35155aab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end2542 (h : Pending) : Excludes 13 6 29 0x38288c6b6a8a9a78462445022301 :=
  shadow 0x38288c6b6a8a9a78462445022301 false false 0x465641132301 0x9a93597578 0xab9c89695b45342c1807 false []
    h.p25 (by decide +kernel)

theorem end2543 (h : Pending) : Excludes 13 6 29 0x5b6a36166a3cacbc9a3868785614132301 :=
  shadow 0x5b6a36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a35155a3bab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end2544 (h : Pending) : Excludes 13 6 29 0x9b6a6c36166aacbc9a3868785614132301 :=
  shadow 0x9b6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x5b5a35155bba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end2545 (h : Pending) : Excludes 13 6 29 0x38288b8a9a78462445022301 :=
  shadow 0x38288b8a9a78462445022301 false false 0x465641132301 0x597578 0xbc9c89695a45342c1807 false []
    h.p25 (by decide +kernel)

theorem end2546 (h : Pending) : Excludes 13 6 29 0x38288b6a8a9a78462445022301 :=
  shadow 0x38288b6a8a9a78462445022301 false false 0x465641132301 0x93597578 0xbc9c89695a45342c1807 false []
    h.p25 (by decide +kernel)

theorem end2547 : Excludes 13 6 29 0x2b3a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b3a8a8c6a166aacbc9a68785614132301 0x3a8a8c6a166aacbc9a68785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2548 (h : Pending) : Excludes 13 6 29 0x7aab188916671545132301 :=
  shadow 0x7aab188916671545132301 true false 0x161335452301 0x9a1778 0xbcac8979352402 true [10]
    h.p19 (by decide +kernel)

theorem end2549 (h : Pending) : Excludes 13 6 29 0x3b6a36166a3cacbc9a3868785614132301 :=
  shadow 0x3b6a36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a35155a3bab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end2550 : Excludes 13 6 29 0x264a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x264a8a8c6a166aacbc9a68785614132301 0x4a8a8c6a166aacbc9a68785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2551 (h : Pending) : Excludes 13 6 29 0x39088b6a8a9a78462445022301 :=
  shadow 0x39088b6a8a9a78462445022301 false true 0x32301 0x89628278461445 0xbc9c2a1a0c false []
    h.p1 (by decide +kernel)

theorem end2552 : Excludes 13 6 29 0x7b3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b3a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x7b,21,21,true,[10]) (by decide +kernel)

theorem end2553 (h : Pending) : Excludes 13 6 29 0x39288b6a8a9a78462445022301 :=
  shadow 0x39288b6a8a9a78462445022301 false true 0x32301 0x1889628278461445 0xbc9c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2554 : Excludes 13 6 29 0x6bac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6bac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x6b,21,21,false,[]) (by decide +kernel)

theorem end2555 : Excludes 13 6 29 0x2b38688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b38688c6a166aacbc9a68785614132301 0x38688c6a166aacbc9a68785614132301 0 (0x2b,4,4,false,[]) (by decide +kernel)

theorem end2556 (h : Pending) : Excludes 13 6 29 0x13088b6a8a9a78462445022301 :=
  shadow 0x13088b6a8a9a78462445022301 true false 0x2445131201 0x177a49798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end2557 : Excludes 13 6 29 0x14088b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x14088b6a8a9a78462445022301 0x88b6a8a9a78462445022301 0 (0x14,2,4,false,[2]) (by decide +kernel)

theorem end2558 : Excludes 13 6 29 0x14288b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x14288b6a8a9a78462445022301 0x288b6a8a9a78462445022301 0 (0x14,2,4,false,[0]) (by decide +kernel)

theorem end2559 : Excludes 13 6 29 0x7b4a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x7b,21,21,false,[]) (by decide +kernel)

theorem end2560 (h : Pending) : Excludes 13 6 29 0x35288b8a9a78462445022301 :=
  shadow 0x35288b8a9a78462445022301 true false 0x13340201 0x177a79896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end2563 (h : Pending) : Excludes 13 6 29 0x699a1778155614132301 :=
  shadow 0x699a1778155614132301 true false 0x5114132301 0x895667 0xbcac9c786815 true [9]
    h.p15 (by decide +kernel)

theorem end2564 : Excludes 13 6 29 0x2b3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b3a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x2b,21,21,true,[10]) (by decide +kernel)

theorem end2565 : Excludes 13 6 29 0x2bac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2bac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end2566 : Excludes 13 6 29 0x3a277a7989672445022301 :=
  shadow 0x3a277a7989672445022301 false false 0x5414132301 0x61688967 0xbcac8c6c59483526170c false [0]
    f12 (by decide +kernel)

theorem end2567 : Excludes 13 6 29 0x3a077a7989672445022301 :=
  shadow 0x3a077a7989672445022301 false false 0x5414132301 0x688967 0xbcac8c6c59483526170c false []
    f12 (by decide +kernel)

theorem end2568 (h : Pending) : Excludes 13 6 29 0x68055989576745022301 :=
  shadow 0x68055989576745022301 false true 0x201 0x322878355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end2569 : Excludes 13 6 29 0x5a077a7989672445022301 :=
  shadow 0x5a077a7989672445022301 false false 0x5414132301 0x61688967 0xbcac8c48392c1706 false [2]
    f12 (by decide +kernel)

theorem end2570 : Excludes 13 6 29 0x251778155614132301 :=
  early ThreeLayers.validThirteen 0x251778155614132301 0x1778155614132301 0 (0x25,2,3,false,[2]) (by decide +kernel)

theorem end2571 : Excludes 13 6 29 0x244a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x244a8a8c6a166aacbc9a68785614132301 0x4a8a8c6a166aacbc9a68785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end2572 : Excludes 13 6 29 0x48a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x48a8c6a166aacbc9a68785614132301 0x8a8c6a166aacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end2573 (h : Pending) : Excludes 13 6 29 0x3aab055989576745022301 :=
  shadow 0x3aab055989576745022301 false true 0x32301 0x5989576745 0xbcac2a1a0c false []
    h.p1 (by decide +kernel)

theorem end2574 : Excludes 13 6 29 0x2c188916671545132301 :=
  early ThreeLayers.validThirteen 0x2c188916671545132301 0x188916671545132301 0 (0x2c,2,3,false,[2]) (by decide +kernel)

theorem end2575 (h : Pending) : Excludes 13 6 29 0x4a188916671545132301 :=
  shadow 0x4a188916671545132301 false false 0x66335452301 0x778 0xbcac9c8c7c4c35241202 false [4]
    h.p24 (by decide +kernel)

theorem end2576 : Excludes 13 6 29 0x28188916671545132301 :=
  early ThreeLayers.validThirteen 0x28188916671545132301 0x188916671545132301 0 (0x28,2,3,false,[2]) (by decide +kernel)

theorem end2577 (h : Pending) : Excludes 13 6 29 0x48188916671545132301 :=
  shadow 0x48188916671545132301 false false 0x6376735452301 0 0xbcac9c78675735241c02 false []
    h.p48 (by decide +kernel)

theorem end2578 : Excludes 13 6 29 0x271778155614132301 :=
  early ThreeLayers.validThirteen 0x271778155614132301 0x1778155614132301 0 (0x27,2,3,false,[2]) (by decide +kernel)

theorem end2579 : Excludes 13 6 29 0x26188916671545132301 :=
  early ThreeLayers.validThirteen 0x26188916671545132301 0x188916671545132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end2580 : Excludes 13 6 29 0x46188916671545132301 :=
  shadow 0x46188916671545132301 false false 0x141545132301 0x67 0xbcac9c8c786c4c1c false []
    f29 (by decide +kernel)

theorem end2581 (h : Pending) : Excludes 13 6 29 0x4c055989576745022301 :=
  shadow 0x4c055989576745022301 false false 0x201 0x1878165634 0x897969594c3423190c false []
    h.p0 (by decide +kernel)

theorem end2582 (h : Pending) : Excludes 13 6 29 0x8c055989576745022301 :=
  shadow 0x8c055989576745022301 false false 0x201 0x6168785634 0x8c786756453423190c false []
    h.p0 (by decide +kernel)

theorem end2583 (h : Pending) : Excludes 13 6 29 0x4c0558576745022301 :=
  shadow 0x4c0558576745022301 false false 0x201 0x17165634 0x7868584c3423180c false []
    h.p0 (by decide +kernel)

theorem end2584 (h : Pending) : Excludes 13 6 29 0x5c0558576745022301 :=
  shadow 0x5c0558576745022301 false false 0x4541132301 0x67 0x5c4c3726180c false []
    h.p11 (by decide +kernel)

theorem end2585 : Excludes 13 6 29 0x2404466745022301 :=
  early ThreeLayers.validThirteen 0x2404466745022301 0x4466745022301 0 (0x24,4,4,false,[]) (by decide +kernel)

theorem end2586 (h : Pending) : Excludes 13 6 29 0x571778155614132301 :=
  shadow 0x571778155614132301 false false 0x66335452301 0 0xbcac9c8c674535241c02 false []
    h.p24 (by decide +kernel)

theorem end2587 (h : Pending) : Excludes 13 6 29 0x2c466745022301 :=
  shadow 0x2c466745022301 false false 0x201 0x355634 0x675747372c170c false [0]
    h.p0 (by decide +kernel)

theorem end2588 : Excludes 13 6 29 0x2778155614132301 :=
  early ThreeLayers.validThirteen 0x2778155614132301 0x78155614132301 0 (0x27,2,3,false,[1,2]) (by decide +kernel)

theorem end2589 (h : Pending) : Excludes 13 6 29 0x1c466745022301 :=
  shadow 0x1c466745022301 false true 0x201 0x355634 0x67574737120c false [0]
    h.p0 (by decide +kernel)

theorem end2590 (h : Pending) : Excludes 13 6 29 0x577856340201 :=
  shadow 0x577856340201 false false 0x201 0x5634 0xbcac9c8c7c675c false [5]
    h.p0 (by decide +kernel)

theorem end2591 (h : Pending) : Excludes 13 6 29 0x2c04466745022301 :=
  shadow 0x2c04466745022301 false false 0x201 0x355634 0x675747372c170c false []
    h.p0 (by decide +kernel)

theorem end2592 (h : Pending) : Excludes 13 6 29 0x1c04466745022301 :=
  shadow 0x1c04466745022301 false true 0x201 0x355634 0x67574737120c false []
    h.p0 (by decide +kernel)

theorem end2594 (h : Pending) : Excludes 13 6 29 0x799a784656340201 :=
  shadow 0x799a784656340201 false false 0x201 0x78465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end2595 (h : Pending) : Excludes 13 6 29 0x495889576745022301 :=
  shadow 0x495889576745022301 false true 0x32301 0x21276745 0xbcac9c453524180c false [0]
    h.p1 (by decide +kernel)

theorem end2596 (h : Pending) : Excludes 13 6 29 0x3989466745022301 :=
  shadow 0x3989466745022301 false true 0x201 0x57785634 0xbcac9c7867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end2597 (h : Pending) : Excludes 13 6 29 0x138946672445022301 :=
  shadow 0x138946672445022301 true false 0x13340201 0x783556 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2598 (h : Pending) : Excludes 13 6 29 0x1389672445022301 :=
  shadow 0x1389672445022301 true false 0x13340201 0x7856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2601 (h : Pending) : Excludes 13 6 29 0x5c58576745022301 :=
  shadow 0x5c58576745022301 false false 0x4541132301 0x67 0x5c4c3726180c false [0]
    h.p11 (by decide +kernel)

theorem end2602 : Excludes 13 6 29 0x268925576745022301 :=
  early ThreeLayers.validThirteen 0x268925576745022301 0x8925576745022301 0 (0x26,0,2,false,[0,2]) (by decide +kernel)

theorem end2604 (h : Pending) : Excludes 13 6 29 0x3589474656340201 :=
  shadow 0x3589474656340201 false false 0x201 0x78565434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end2605 (h : Pending) : Excludes 13 6 29 0x4589474656340201 :=
  shadow 0x4589474656340201 false false 0x201 0x78464534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end2606 (h : Pending) : Excludes 13 6 29 0x4889474656340201 :=
  shadow 0x4889474656340201 false false 0x201 0x78465634 0xbcac9c8c7c4c false [4]
    h.p0 (by decide +kernel)

theorem end2607 (h : Pending) : Excludes 13 6 29 0x685989576745022301 :=
  shadow 0x685989576745022301 false true 0x201 0x2878355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end2608 : Excludes 13 6 29 0x2c78155614132301 :=
  early ThreeLayers.validThirteen 0x2c78155614132301 0x78155614132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end2609 : Excludes 13 6 29 0x288916671545132301 :=
  early ThreeLayers.validThirteen 0x288916671545132301 0x8916671545132301 0 (0x28,2,3,false,[1,2]) (by decide +kernel)

theorem end2610 (h : Pending) : Excludes 13 6 29 0x188915576745022301 :=
  shadow 0x188915576745022301 false false 0x3376735452301 0 0xbcac9c574638261c0c false [0]
    h.p47 (by decide +kernel)

theorem end2611 : Excludes 13 6 29 0x485889576745022301 :=
  early ThreeLayers.validThirteen 0x485889576745022301 0x5889576745022301 0 (0x48,22,22,true,[7]) (by decide +kernel)

theorem end2612 (h : Pending) : Excludes 13 6 29 0x4c58576745022301 :=
  shadow 0x4c58576745022301 false false 0x201 0x17165634 0x7868584c3423180c false [0]
    h.p0 (by decide +kernel)

theorem end2613 : Excludes 13 6 29 0x4589576745022301 :=
  early ThreeLayers.validThirteen 0x4589576745022301 0x89576745022301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end2614 (h : Pending) : Excludes 13 6 29 0x398904466745022301 :=
  shadow 0x398904466745022301 false true 0x201 0x57785634 0xbcac9c7867564523140c false []
    h.p0 (by decide +kernel)

theorem end2615 (h : Pending) : Excludes 13 6 29 0x3b4a6a36166a3cacbc9a3868785614132301 :=
  shadow 0x3b4a6a36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x8a5a35155a3bab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end2616 (h : Pending) : Excludes 13 6 29 0x7c1778155614132301 :=
  shadow 0x7c1778155614132301 false false 0x201 0x78465634 0x8c78685736251c03 false []
    h.p0 (by decide +kernel)

theorem end2617 : Excludes 13 6 29 0x1489672445022301 :=
  early ThreeLayers.validThirteen 0x1489672445022301 0x89672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2618 (h : Pending) : Excludes 13 6 29 0x55889576745022301 :=
  shadow 0x55889576745022301 true false 0x5566745022301 0 0xbcac9c7c6848 true [7]
    h.p58 (by decide +kernel)

theorem end2619 (h : Pending) : Excludes 13 6 29 0x57892604466745022301 :=
  shadow 0x57892604466745022301 false true 0x201 0x7851355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end2621 (h : Pending) : Excludes 13 6 29 0x139bab8946672445022301 :=
  shadow 0x139bab8946672445022301 true false 0x13340201 0x8a9a783556 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2622 (h : Pending) : Excludes 13 6 29 0x136b9bab8946672445022301 :=
  shadow 0x136b9bab8946672445022301 true false 0x13340201 0x5a8a9a783556 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2623 : Excludes 13 6 29 0x269bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x269bab8925576745022301 0x9bab8925576745022301 0 (0x26,0,2,false,[0,2]) (by decide +kernel)

theorem end2624 (h : Pending) : Excludes 13 6 29 0x359bab89474656340201 :=
  shadow 0x359bab89474656340201 false false 0x201 0x8a9a78565434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end2625 (h : Pending) : Excludes 13 6 29 0x459bab89474656340201 :=
  shadow 0x459bab89474656340201 false false 0x201 0x8a9a78464534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end2626 (h : Pending) : Excludes 13 6 29 0x8aab89576745130201 :=
  shadow 0x8aab89576745130201 false false 0x201 0x8957674513 0xbcac9a8c false [8]
    h.p0 (by decide +kernel)

theorem end2627 : Excludes 13 6 29 0x899bab89576745022301 :=
  early ThreeLayers.validThirteen 0x899bab89576745022301 0x9bab89576745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end2628 : Excludes 13 6 29 0x249a78161545132301 :=
  early ThreeLayers.validThirteen 0x249a78161545132301 0x9a78161545132301 0 (0x24,2,3,false,[1,2]) (by decide +kernel)

theorem end2629 (h : Pending) : Excludes 13 6 29 0x359a78144656340201 :=
  shadow 0x359a78144656340201 false false 0x201 0x8967155434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end2631 : Excludes 13 6 29 0x349a78465634120201 :=
  early ThreeLayers.validThirteen 0x349a78465634120201 0x9a78465634120201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end2632 (h : Pending) : Excludes 13 6 29 0x499a785634120201 :=
  shadow 0x499a785634120201 false false 0x201 0x78563412 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end2633 (h : Pending) : Excludes 13 6 29 0x139a78462445022301 :=
  shadow 0x139a78462445022301 true false 0x2445131201 0x8967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end2635 (h : Pending) : Excludes 13 6 29 0x159a78144656340201 :=
  shadow 0x159a78144656340201 false false 0x201 0x8967144534 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end2636 (h : Pending) : Excludes 13 6 29 0x2699a68785614132301 :=
  shadow 0x2699a68785614132301 false true 0x201 0x588957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2637 : Excludes 13 6 29 0x2a9bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x2a9bab8925576745022301 0x9bab8925576745022301 0 (0x2a,0,2,false,[0,2]) (by decide +kernel)

theorem end2638 (h : Pending) : Excludes 13 6 29 0x359a48784656340201 :=
  shadow 0x359a48784656340201 false false 0x201 0x8957675434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end2639 (h : Pending) : Excludes 13 6 29 0x15699a68785614132301 :=
  shadow 0x15699a68785614132301 true false 0x155614132301 0x6778 0xbcac8c79 true [8]
    h.p31 (by decide +kernel)

theorem end2640 (h : Pending) : Excludes 13 6 29 0x499a48784656340201 :=
  shadow 0x499a48784656340201 false false 0x201 0x4878465634 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end2641 (h : Pending) : Excludes 13 6 29 0x79488a9a784656340201 :=
  shadow 0x79488a9a784656340201 false false 0x201 0x499878465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end2642 : Excludes 13 6 29 0x479a48784656340201 :=
  shadow 0x479a48784656340201 false false 0x141545132301 0x67 0xbcac9c89786c59483c29180c false [0]
    f29 (by decide +kernel)

theorem end2643 (h : Pending) : Excludes 13 6 29 0x459a48784656340201 :=
  shadow 0x459a48784656340201 false false 0x201 0x8947674534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end2644 (h : Pending) : Excludes 13 6 29 0x49488a9a784656340201 :=
  shadow 0x49488a9a784656340201 false false 0x201 0x488978465634 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end2645 (h : Pending) : Excludes 13 6 29 0x34488a9a784656340201 :=
  shadow 0x34488a9a784656340201 true false 0x161335452301 0x7978 0xbcac9c796c574638291807 true [6]
    h.p19 (by decide +kernel)

theorem end2646 (h : Pending) : Excludes 13 6 29 0x1699a68785614132301 :=
  shadow 0x1699a68785614132301 false true 0x201 0x588957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2647 (h : Pending) : Excludes 13 6 29 0x679a78155614132301 :=
  shadow 0x679a78155614132301 true false 0x5114132301 0x8967 0xbcac9c8c7c15 true [7]
    h.p15 (by decide +kernel)

theorem end2648 (h : Pending) : Excludes 13 6 29 0x4c89576745022301 :=
  shadow 0x4c89576745022301 false false 0x201 0x78165634 0x897969594c3423190c false [0]
    h.p0 (by decide +kernel)

theorem end2649 (h : Pending) : Excludes 13 6 29 0x499a78161545132301 :=
  shadow 0x499a78161545132301 false false 0x611545132301 0x78 0xbcac9c4c16 false [4]
    h.p27 (by decide +kernel)

theorem end2650 (h : Pending) : Excludes 13 6 29 0x799a78161545132301 :=
  shadow 0x799a78161545132301 false false 0x611545132301 0x78 0xbcac9c897c16 false [7]
    h.p27 (by decide +kernel)

theorem end2651 (h : Pending) : Excludes 13 6 29 0x399a58576745022301 :=
  shadow 0x399a58576745022301 false true 0x32301 0x58576745 0xbcac9c29190c false [0]
    h.p1 (by decide +kernel)

theorem end2652 : Excludes 13 6 29 0x2c8916671545132301 :=
  early ThreeLayers.validThirteen 0x2c8916671545132301 0x8916671545132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end2653 (h : Pending) : Excludes 13 6 29 0x199a78144656340201 :=
  shadow 0x199a78144656340201 false false 0x201 0x7814465634 0xbcac9c1c false [1]
    h.p0 (by decide +kernel)

theorem end2654 : Excludes 13 6 29 0x499a78155614132301 :=
  shadow 0x499a78155614132301 false false 0x455614132301 0x78 0xbcac9c695c1c false [1]
    f26 (by decide +kernel)

theorem end2655 (h : Pending) : Excludes 13 6 29 0x7a9a78155614132301 :=
  shadow 0x7a9a78155614132301 true false 0x155614132301 0x78 0xbcac true [10]
    h.p31 (by decide +kernel)

theorem end2656 (h : Pending) : Excludes 13 6 29 0x4c5989576745022301 :=
  shadow 0x4c5989576745022301 false false 0x201 0x1878165634 0x897969594c3423190c false [0]
    h.p0 (by decide +kernel)

theorem end2657 (h : Pending) : Excludes 13 6 29 0x799a78144656340201 :=
  shadow 0x799a78144656340201 false false 0x201 0x7814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end2658 : Excludes 13 6 29 0x899a58576745022301 :=
  shadow 0x899a58576745022301 false false 0x455614132301 0x78 0xbcac8c7867594c3827190c false [0]
    f26 (by decide +kernel)

theorem end2659 : Excludes 13 6 29 0x8c5889576745022301 :=
  shadow 0x8c5889576745022301 false false 0x360335452301 0x78 0x7c675c473827190c false [0]
    f20 (by decide +kernel)

theorem end2660 : Excludes 13 6 29 0x14ab7989672445022301 :=
  early ThreeLayers.validThirteen 0x14ab7989672445022301 0xab7989672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2661 (h : Pending) : Excludes 13 6 29 0x579bab892604466745022301 :=
  shadow 0x579bab892604466745022301 false true 0x201 0x8a9a7851355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end2662 (h : Pending) : Excludes 13 6 29 0x576b9bab892604466745022301 :=
  shadow 0x576b9bab892604466745022301 false true 0x201 0x1a8a9a7851355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end2663 : Excludes 13 6 29 0x14077bab7989672445022301 :=
  early ThreeLayers.validThirteen 0x14077bab7989672445022301 0x77bab7989672445022301 0 (0x14,2,4,false,[2]) (by decide +kernel)

theorem end2664 : Excludes 13 6 29 0x14077a7989672445022301 :=
  early ThreeLayers.validThirteen 0x14077a7989672445022301 0x77a7989672445022301 0 (0x14,2,4,false,[2]) (by decide +kernel)

theorem end2665 : Excludes 13 6 29 0x147a7989672445022301 :=
  early ThreeLayers.validThirteen 0x147a7989672445022301 0x7a7989672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2666 (h : Pending) : Excludes 13 6 29 0x679a1778155614132301 :=
  shadow 0x679a1778155614132301 true false 0x5114132301 0x895667 0xbcac9c8c7c15 true [7]
    h.p15 (by decide +kernel)

theorem end2667 : Excludes 13 6 29 0x479a1778155614132301 :=
  shadow 0x479a1778155614132301 false false 0x455614132301 0x78 0xbcac9c897c695c1c false []
    f26 (by decide +kernel)

theorem end2668 (h : Pending) : Excludes 13 6 29 0x463a6a166aacbc9a68785614132301 :=
  shadow 0x463a6a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x39591559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end2669 (h : Pending) : Excludes 13 6 29 0x35bc8a9a78144656340201 :=
  shadow 0x35bc8a9a78144656340201 false false 0x201 0xab798967155434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end2670 (h : Pending) : Excludes 13 6 29 0x35bc4a8a9a78144656340201 :=
  shadow 0x35bc4a8a9a78144656340201 false false 0x201 0xab59798967155434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end2671 (h : Pending) : Excludes 13 6 29 0x8bbc9a78465634120201 :=
  shadow 0x8bbc9a78465634120201 false false 0x201 0x9a7846563412 0xbc8c false [8]
    h.p0 (by decide +kernel)

theorem end2672 (h : Pending) : Excludes 13 6 29 0x136c6b9bab8946672445022301 :=
  shadow 0x136c6b9bab8946672445022301 true false 0x13340201 0x5b5a8a9a783556 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2673 (h : Pending) : Excludes 13 6 29 0x13bc8a9a78462445022301 :=
  shadow 0x13bc8a9a78462445022301 true false 0x2445131201 0xab798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end2674 (h : Pending) : Excludes 13 6 29 0x13bc6a8a9a78462445022301 :=
  shadow 0x13bc6a8a9a78462445022301 true false 0x2445131201 0xab49798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end2676 (h : Pending) : Excludes 13 6 29 0x15bc8a9a78144656340201 :=
  shadow 0x15bc8a9a78144656340201 false false 0x201 0xab798967144534 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end2677 (h : Pending) : Excludes 13 6 29 0x565c5b9bab8925576745022301 :=
  shadow 0x565c5b9bab8925576745022301 false false 0xaab79896735452301 0x39a3 0xbc9c8a7c6a5c4a3b2a false [5]
    h.p78 (by decide +kernel)

theorem end2679 : Excludes 13 6 29 0x265c5b9bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x265c5b9bab8925576745022301 0x5c5b9bab8925576745022301 0 (0x26,0,2,false,[0,2]) (by decide +kernel)

theorem end2680 (h : Pending) : Excludes 13 6 29 0x57acbc9a48784656340201 :=
  shadow 0x57acbc9a48784656340201 false false 0x201 0x9bab8947674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2681 : Excludes 13 6 29 0x47acbc9a48784656340201 :=
  shadow 0x47acbc9a48784656340201 false false 0x141545132301 0x798967 0x9c8b7a6c5b4a3c2b1a0c false [0]
    f29 (by decide +kernel)

theorem end2682 (h : Pending) : Excludes 13 6 29 0x45acbc9a48784656340201 :=
  shadow 0x45acbc9a48784656340201 false false 0x201 0x9bab8947674534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end2683 (h : Pending) : Excludes 13 6 29 0x15bc4a8a9a78144656340201 :=
  shadow 0x15bc4a8a9a78144656340201 true false 0x23131201 0xab79896745 0xbcac89796949342504 true []
    h.p6 (by decide +kernel)

theorem end2684 (h : Pending) : Excludes 13 6 29 0x1bbc8a9a78144656340201 :=
  shadow 0x1bbc8a9a78144656340201 false false 0x201 0x8a9a7814465634 0xbc1c false [1]
    h.p0 (by decide +kernel)

theorem end2685 (h : Pending) : Excludes 13 6 29 0x1bbc4a8a9a78144656340201 :=
  shadow 0x1bbc4a8a9a78144656340201 false false 0x201 0x4a8a9a7814465634 0xbc1c false [1]
    h.p0 (by decide +kernel)

theorem end2687 : Excludes 13 6 29 0x78bc8a9a78465634120201 :=
  early ThreeLayers.validThirteen 0x78bc8a9a78465634120201 0xbc8a9a78465634120201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end2688 (h : Pending) : Excludes 13 6 29 0xaab7989671445132301 :=
  shadow 0xaab7989671445132301 false true 0x201 0x9a6878562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2689 (h : Pending) : Excludes 13 6 29 0x35acbc9a48784656340201 :=
  shadow 0x35acbc9a48784656340201 false false 0x201 0x9bab8957675434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end2690 (h : Pending) : Excludes 13 6 29 0x1aab89576745130201 :=
  shadow 0x1aab89576745130201 false true 0x32301 0x89576745 0xbcac1c03 false [1]
    h.p1 (by decide +kernel)

theorem end2691 (h : Pending) : Excludes 13 6 29 0x4c9bab89576745022301 :=
  shadow 0x4c9bab89576745022301 false false 0x201 0x8a9a78165634 0xab9b8b7b6b5b4c34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end2692 (h : Pending) : Excludes 13 6 29 0x13ab477989672445022301 :=
  shadow 0x13ab477989672445022301 true false 0x13340201 0x9a36687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2693 (h : Pending) : Excludes 13 6 29 0x138b8a9a78462445022301 :=
  shadow 0x138b8a9a78462445022301 true false 0x2445131201 0x7a798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end2694 (h : Pending) : Excludes 13 6 29 0x13ab8947672445022301 :=
  shadow 0x13ab8947672445022301 true false 0x13340201 0x9a783656 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end2695 (h : Pending) : Excludes 13 6 29 0x46ab5989576745130201 :=
  shadow 0x46ab5989576745130201 false false 0x201 0x9a6878654513 0xbcac9c8c7c6c564c false [4]
    h.p0 (by decide +kernel)

theorem end2696 : Excludes 13 6 29 0x16ab8967161545132301 :=
  early ThreeLayers.validThirteen 0x16ab8967161545132301 0xab8967161545132301 0 (0x16,0,1,false,[0,1]) (by decide +kernel)

theorem end2697 : Excludes 13 6 29 0x58ab5989576745130201 :=
  shadow 0x58ab5989576745130201 false false 0x141545132301 0x8967 0xbcac9a8c6a564c372a160c false [0]
    f29 (by decide +kernel)

theorem end2698 (h : Pending) : Excludes 13 6 29 0x56ab5989576745130201 :=
  shadow 0x56ab5989576745130201 false false 0x201 0x9a5878564513 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2700 : Excludes 13 6 29 0x12ab8967161545132301 :=
  early ThreeLayers.validThirteen 0x12ab8967161545132301 0xab8967161545132301 0 (0x12,0,1,false,[0,1]) (by decide +kernel)

theorem end2701 (h : Pending) : Excludes 13 6 29 0x45ab89671514132301 :=
  shadow 0x45ab89671514132301 true false 0x23131201 0x896745 0xbc9c8a7c6a5c4a3c2a0a true [3]
    h.p6 (by decide +kernel)

theorem end2702 (h : Pending) : Excludes 13 6 29 0x4c9a785634120201 :=
  shadow 0x4c9a785634120201 false true 0x201 0x9a785634 0x24130c false [0]
    h.p0 (by decide +kernel)

theorem end2703 (h : Pending) : Excludes 13 6 29 0x12ab89671545132301 :=
  shadow 0x12ab89671545132301 true false 0x23131201 0x896745 0xbc9c8a7c6a5c4a3c0a true [3]
    h.p6 (by decide +kernel)

theorem end2704 (h : Pending) : Excludes 13 6 29 0x17bc4a8a9a78144656340201 :=
  shadow 0x17bc4a8a9a78144656340201 true false 0x16671335452301 0x9a08 0xac9b786858483828 true []
    h.p38 (by decide +kernel)

theorem end2705 : Excludes 13 6 29 0x285c5b9bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x285c5b9bab8925576745022301 0x5c5b9bab8925576745022301 0 (0x28,26,26,false,[2]) (by decide +kernel)

theorem end2706 (h : Pending) : Excludes 13 6 29 0x489bab89474656340201 :=
  shadow 0x489bab89474656340201 false false 0x201 0x8a9a78465634 0xbcac9c8c7c4c false [4]
    h.p0 (by decide +kernel)

theorem end2707 : Excludes 13 6 29 0x8bab5889576745022301 :=
  shadow 0x8bab5889576745022301 false false 0x37670335452301 0x89 0xbc9a897c685c4839281a0c false [0]
    f44 (by decide +kernel)

theorem end2708 (h : Pending) : Excludes 13 6 29 0x689bab89576745022301 :=
  shadow 0x689bab89576745022301 false true 0x201 0x8a9a78355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end2709 : Excludes 13 6 29 0x899bab8915576745022301 :=
  early ThreeLayers.validThirteen 0x899bab8915576745022301 0x9bab8915576745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end2710 (h : Pending) : Excludes 13 6 29 0x1aab5989576745130201 :=
  shadow 0x1aab5989576745130201 false true 0x32301 0x5989576745 0xbcac1c03 false [1]
    h.p1 (by decide +kernel)

theorem end2711 (h : Pending) : Excludes 13 6 29 0x138b6a8a9a78462445022301 :=
  shadow 0x138b6a8a9a78462445022301 true false 0x2445131201 0x7a49798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end2712 (h : Pending) : Excludes 13 6 29 0x15acbc9a0558576745022301 :=
  shadow 0x15acbc9a0558576745022301 false false 0x4541132301 0x9bab8967 0xbcac9c8c4c3726140c false []
    h.p11 (by decide +kernel)

theorem end2713 (h : Pending) : Excludes 13 6 29 0x576c6b9bab892604466745022301 :=
  shadow 0x576c6b9bab892604466745022301 false true 0x201 0x1b1a8a9a7851355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end2714 : Excludes 13 6 29 0x285b9bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x285b9bab8925576745022301 0x5b9bab8925576745022301 0 (0x28,26,26,false,[2]) (by decide +kernel)

theorem end2715 : Excludes 13 6 29 0x147bab7989672445022301 :=
  early ThreeLayers.validThirteen 0x147bab7989672445022301 0x7bab7989672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2716 (h : Pending) : Excludes 13 6 29 0x35088b6a8a9a78462445022301 :=
  shadow 0x35088b6a8a9a78462445022301 true false 0x13340201 0x77a5979896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end2717 (h : Pending) : Excludes 13 6 29 0x35088b8a9a78462445022301 :=
  shadow 0x35088b8a9a78462445022301 true false 0x13340201 0x77a79896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end2718 (h : Pending) : Excludes 13 6 29 0x279bab89466745022301 :=
  shadow 0x279bab89466745022301 false true 0x32301 0x7989674145 0xbc9c8a7c6a231a0c false [0]
    h.p1 (by decide +kernel)

theorem end2719 (h : Pending) : Excludes 13 6 29 0x279bab8904466745022301 :=
  shadow 0x279bab8904466745022301 false true 0x32301 0x7989674145 0xbc9c8a7c6a231a0c false []
    h.p1 (by decide +kernel)

theorem end2721 : Excludes 13 6 29 0x266a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266a3a36166a3cacbc9a3868785614132301 0x6a3a36166a3cacbc9a3868785614132301 0 (0x26,16,4,false,[]) (by decide +kernel)

theorem end2722 : Excludes 13 6 29 0x266a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0x26,16,4,false,[]) (by decide +kernel)

theorem end2723 : Excludes 13 6 29 0x266a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x26,21,21,true,[10]) (by decide +kernel)

theorem end2724 : Excludes 13 6 29 0x26ac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26ac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end2725 (h : Pending) : Excludes 13 6 29 0x266a36166a3cacbc9a3868785614132301 :=
  shadow 0x266a36166a3cacbc9a3868785614132301 false true 0x32301 0x590535590b9bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2726 (h : Pending) : Excludes 13 6 29 0x266a6c36166aacbc9a3868785614132301 :=
  shadow 0x266a6c36166aacbc9a3868785614132301 false true 0x32301 0x595b0535599bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2727 (h : Pending) : Excludes 13 6 29 0x39ab5889576745022301 :=
  shadow 0x39ab5889576745022301 false true 0x201 0x9a6168785634 0xbcac9c7867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end2728 (h : Pending) : Excludes 13 6 29 0x35299bab89466745022301 :=
  shadow 0x35299bab89466745022301 false true 0x201 0x388a9a78155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end2729 : Excludes 13 6 29 0x38ab5889576745022301 :=
  shadow 0x38ab5889576745022301 false false 0x37670335452301 0x89 0xbcac9a8c7c5c46261a0c false [0]
    f44 (by decide +kernel)

theorem end2730 (h : Pending) : Excludes 13 6 29 0x2789466745022301 :=
  shadow 0x2789466745022301 false true 0x32301 0x674145 0xbcac9c7c6823180c false [0]
    h.p1 (by decide +kernel)

theorem end2731 (h : Pending) : Excludes 13 6 29 0x35299bab8904466745022301 :=
  shadow 0x35299bab8904466745022301 false true 0x201 0x388a9a78155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end2732 (h : Pending) : Excludes 13 6 29 0x278904466745022301 :=
  shadow 0x278904466745022301 false true 0x32301 0x674145 0xbcac9c7c6823180c false []
    h.p1 (by decide +kernel)

theorem end2733 : Excludes 13 6 29 0x265b9bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x265b9bab8925576745022301 0x5b9bab8925576745022301 0 (0x26,0,2,false,[0,2]) (by decide +kernel)

theorem end2734 (h : Pending) : Excludes 13 6 29 0x13566a8a9a78462445022301 :=
  shadow 0x13566a8a9a78462445022301 true false 0x2445131201 0x5449798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end2735 (h : Pending) : Excludes 13 6 29 0x1abc699a68785614132301 :=
  shadow 0x1abc699a68785614132301 true false 0x165614132301 0x9a8578 0xac9b8c685b true [8]
    h.p32 (by decide +kernel)

theorem end2736 (h : Pending) : Excludes 13 6 29 0xbc9a78044656341201 :=
  shadow 0xbc9a78044656341201 true false 0x9a785624130201 0 0xac9b8c7b6c5b3b23 true [6]
    h.p51 (by decide +kernel)

theorem end2737 (h : Pending) : Excludes 13 6 29 0x1cbc9a785614132301 :=
  shadow 0x1cbc9a785614132301 true false 0x9a785624130201 0 0x4c3c2b1b0b true [3]
    h.p51 (by decide +kernel)

theorem end2738 (h : Pending) : Excludes 13 6 29 0x18bc4a8a9a78144656340201 :=
  shadow 0x18bc4a8a9a78144656340201 true false 0x17671335452301 0x9a08 0xac9b8b7b6858483828 true []
    h.p41 (by decide +kernel)

theorem end2739 (h : Pending) : Excludes 13 6 29 0x37ab89672445022301 :=
  shadow 0x37ab89672445022301 true false 0x13340201 0x9a7856 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end2740 : Excludes 13 6 29 0x3a7aab7989672445022301 :=
  shadow 0x3a7aab7989672445022301 false false 0x37670335452301 0x6889 0xbcac7c5948261a0c false [0]
    f44 (by decide +kernel)

theorem end2741 (h : Pending) : Excludes 13 6 29 0x37ab8946672445022301 :=
  shadow 0x37ab8946672445022301 true false 0x13340201 0x9a783556 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end2742 (h : Pending) : Excludes 13 6 29 0x35ab8926466745022301 :=
  shadow 0x35ab8926466745022301 false true 0x201 0x9a7835155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end2743 (h : Pending) : Excludes 13 6 29 0x3b7aab7989672445022301 :=
  shadow 0x3b7aab7989672445022301 true false 0x13340201 0x699a687856 0xbc9a8a7a6a5a4a3a12 true [11]
    h.p3 (by decide +kernel)

theorem end2744 (h : Pending) : Excludes 13 6 29 0x3cbc7a7989672445022301 :=
  shadow 0x3cbc7a7989672445022301 true false 0x13340201 0xab69687856 0xab9b8b7b6b5b4b3b12 true [12]
    h.p3 (by decide +kernel)

theorem end2745 : Excludes 13 6 29 0x3abc7a7989672445022301 :=
  shadow 0x3abc7a7989672445022301 false false 0x5414132301 0xab688967 0xbcac8c6c59483526170c false [0]
    f12 (by decide +kernel)

theorem end2746 (h : Pending) : Excludes 13 6 29 0x15acbc9a58576745022301 :=
  shadow 0x15acbc9a58576745022301 false false 0xaab79896735452301 0 0xac9a8b7c6a5c4a3b2a1c false [1]
    h.p78 (by decide +kernel)

theorem end2747 : Excludes 13 6 29 0x14bc8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x14bc8a9a78462445022301 0xbc8a9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2748 (h : Pending) : Excludes 13 6 29 0x6bc9a68785614132301 :=
  shadow 0x6bc9a68785614132301 true false 0x144656341201 0x9a78 0xbcab9c8b7c6b5c4b3c2b01 true [3]
    h.p22 (by decide +kernel)

theorem end2749 (h : Pending) : Excludes 13 6 29 0x6bc9a3868785614132301 :=
  shadow 0x6bc9a3868785614132301 true false 0x144656341201 0x9a78 0xac9b8c7b6b564b362b01 true []
    h.p22 (by decide +kernel)

theorem end2750 (h : Pending) : Excludes 13 6 29 0x166c6b9bab8946672445022301 :=
  shadow 0x166c6b9bab8946672445022301 false true 0x17671545132301 0x1b9bab89 0x67574735251c03 false [1]
    h.p52 (by decide +kernel)

theorem end2751 (h : Pending) : Excludes 13 6 29 0x1bbc9a784656340201 :=
  shadow 0x1bbc9a784656340201 true false 0x13340201 0x9a7856 0x6c463b true [6]
    h.p3 (by decide +kernel)

theorem end2752 (h : Pending) : Excludes 13 6 29 0x1c9bab8946672445022301 :=
  shadow 0x1c9bab8946672445022301 false true 0xab89376735452301 8 0xac9c8b67574735251b0c false [0]
    h.p67 (by decide +kernel)

theorem end2753 (h : Pending) : Excludes 13 6 29 0x1c6b9bab8946672445022301 :=
  shadow 0x1c6b9bab8946672445022301 false true 0xab89376735452301 0x3808 0xac9c8b67574735251b0c false [0]
    h.p67 (by decide +kernel)

theorem end2754 (h : Pending) : Excludes 13 6 29 0x38bc9a78462445022301 :=
  shadow 0x38bc9a78462445022301 true false 0x2445131201 0xab8967 0xbcac9c8c6747371301 true [8]
    h.p16 (by decide +kernel)

theorem end2755 (h : Pending) : Excludes 13 6 29 0x3cab7989672445022301 :=
  shadow 0x3cab7989672445022301 true false 0x13340201 0x9a687856 0xab9b8b7b6b5b4b3b12 true [12]
    h.p3 (by decide +kernel)

theorem end2756 (h : Pending) : Excludes 13 6 29 0x2aab8915576745022301 :=
  shadow 0x2aab8915576745022301 false false 0x6376735452301 0x89 0xbcac6c574c3a2c130c false [0]
    h.p48 (by decide +kernel)

theorem end2758 (h : Pending) : Excludes 13 6 29 0x4c9bab89474656340201 :=
  shadow 0x4c9bab89474656340201 false false 0x201 0x8a9a78465634 0xbcac9c8c7c4c false [4]
    h.p0 (by decide +kernel)

theorem end2759 (h : Pending) : Excludes 13 6 29 0x499bab89474656340201 :=
  shadow 0x499bab89474656340201 false false 0x4668785641132301 0 0xbcac9c8a796c5a3c2a190c false [0]
    h.p68 (by decide +kernel)

theorem end2760 (h : Pending) : Excludes 13 6 29 0x1c9bab8915576745022301 :=
  shadow 0x1c9bab8915576745022301 false false 0x4541132301 0x9bab8967 0x5c4c3726140c false [0]
    h.p11 (by decide +kernel)

theorem end2761 (h : Pending) : Excludes 13 6 29 0x3bbc4a8a9a78144656340201 :=
  shadow 0x3bbc4a8a9a78144656340201 false false 0x597989671545132301 0x4a 0xbcac9c8c7c6c5a453c2a04 false [3]
    h.p85 (by decide +kernel)

theorem end2762 : Excludes 13 6 29 0x14bc6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x14bc6a8a9a78462445022301 0xbc6a8a9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2763 (h : Pending) : Excludes 13 6 29 0x3a6c6b9bab8946672445022301 :=
  shadow 0x3a6c6b9bab8946672445022301 false true 0x32301 0x6a62928946671445 0xac2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end2764 (h : Pending) : Excludes 13 6 29 0x39bc8a9a78462445022301 :=
  shadow 0x39bc8a9a78462445022301 false true 0x32301 0x9a8278461445 0xbcab9c2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end2765 (h : Pending) : Excludes 13 6 29 0x39bc6a8a9a78462445022301 :=
  shadow 0x39bc6a8a9a78462445022301 false true 0x32301 0x9a628278461445 0xbcab9c2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end2766 (h : Pending) : Excludes 13 6 29 0x129c9bab89474656340201 :=
  shadow 0x129c9bab89474656340201 true false 0x4534120201 0x7a798967 0xac9b8c7b6c5b3b true [6]
    h.p9 (by decide +kernel)

theorem end2767 (h : Pending) : Excludes 13 6 29 0x3a9bab8946672445022301 :=
  shadow 0x3a9bab8946672445022301 false true 0x32301 0x928946671445 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2768 (h : Pending) : Excludes 13 6 29 0x3a6b9bab8946672445022301 :=
  shadow 0x3a6b9bab8946672445022301 false true 0x32301 0x62928946671445 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2769 (h : Pending) : Excludes 13 6 29 0x3aab7989672445022301 :=
  shadow 0x3aab7989672445022301 false true 0x32301 0x7989671445 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2770 : Excludes 13 6 29 0x569bab8926466745022301 :=
  shadow 0x569bab8926466745022301 false true 0x141545132301 0x798967 0xbcac9a8c7a6c5c4c35251303 false [4]
    f29 (by decide +kernel)

theorem end2771 (h : Pending) : Excludes 13 6 29 0x5bbc8a9a78144656340201 :=
  shadow 0x5bbc8a9a78144656340201 false false 0x201 0xab798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2772 (h : Pending) : Excludes 13 6 29 0x4c9bab8915576745022301 :=
  shadow 0x4c9bab8915576745022301 false false 0x201 0x9bab8971165634 0x67574c3423170c false [0]
    h.p0 (by decide +kernel)

theorem end2773 (h : Pending) : Excludes 13 6 29 0x8bbc8a9a78144656340201 :=
  shadow 0x8bbc8a9a78144656340201 false false 0x201 0x8a9a7814465634 0xbc8c false [8]
    h.p0 (by decide +kernel)

theorem end2774 (h : Pending) : Excludes 13 6 29 0x8bbc4a8a9a78144656340201 :=
  shadow 0x8bbc4a8a9a78144656340201 false false 0x201 0x4a8a9a7814465634 0xbc8c false [8]
    h.p0 (by decide +kernel)

theorem end2775 (h : Pending) : Excludes 13 6 29 0x39ab8946672445022301 :=
  shadow 0x39ab8946672445022301 true false 0x13340201 0x9a783556 0xbcac9c786858483812 true [9]
    h.p3 (by decide +kernel)

theorem end2776 (h : Pending) : Excludes 13 6 29 0x38ab7989672445022301 :=
  shadow 0x38ab7989672445022301 false true 0x32301 0x8972671445 0xbcac9a8c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2777 (h : Pending) : Excludes 13 6 29 0x359bab89466745022301 :=
  shadow 0x359bab89466745022301 false true 0x201 0x8a9a78155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end2779 : Excludes 13 6 29 0x595bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x595bbc8c6b6a8a9a78462445022301 0x5bbc8c6b6a8a9a78462445022301 0 (0x59,23,23,true,[12]) (by decide +kernel)

theorem end2781 (h : Pending) : Excludes 13 6 29 0x9bbc8a9a784656340201 :=
  shadow 0x9bbc8a9a784656340201 false false 0x201 0xab8978465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end2782 (h : Pending) : Excludes 13 6 29 0x145889576745022301 :=
  shadow 0x145889576745022301 true false 0x3656341201 0x778 0xbcac9c7c6858473827 true [7]
    h.p10 (by decide +kernel)

theorem end2783 (h : Pending) : Excludes 13 6 29 0x9bbc4a8a9a78144656340201 :=
  shadow 0x9bbc4a8a9a78144656340201 false false 0x201 0xab49897814465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end2784 (h : Pending) : Excludes 13 6 29 0x38ab477989672445022301 :=
  shadow 0x38ab477989672445022301 false true 0x32301 0x894772671445 0xbcac9a8c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2785 (h : Pending) : Excludes 13 6 29 0x9bbc8a9a78144656340201 :=
  shadow 0x9bbc8a9a78144656340201 false false 0x201 0xab897814465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end2786 (h : Pending) : Excludes 13 6 29 0x168c6b6a8a9a78462445022301 :=
  shadow 0x168c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0xb94b 0xac9c8c7c6c1c false [1]
    h.p88 (by decide +kernel)

theorem end2787 : Excludes 13 6 29 0x148c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x148c6b6a8a9a78462445022301 0x8c6b6a8a9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2788 (h : Pending) : Excludes 13 6 29 0x398c6b6a8a9a78462445022301 :=
  shadow 0x398c6b6a8a9a78462445022301 false true 0x32301 0x8a69628278461445 0xbcab9c2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end2789 (h : Pending) : Excludes 13 6 29 0x398b8a9a78462445022301 :=
  shadow 0x398b8a9a78462445022301 false true 0x32301 0x898278461445 0xbc9c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2790 : Excludes 13 6 29 0x14ab8947672445022301 :=
  early ThreeLayers.validThirteen 0x14ab8947672445022301 0xab8947672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2791 (h : Pending) : Excludes 13 6 29 0x36ab8947672445022301 :=
  shadow 0x36ab8947672445022301 true false 0x13340201 0x9a783656 0xbcac9c8c7c6c453512 true [6]
    h.p3 (by decide +kernel)

theorem end2792 (h : Pending) : Excludes 13 6 29 0x57bc8a9a78144656340201 :=
  shadow 0x57bc8a9a78144656340201 false false 0x201 0xab798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2793 (h : Pending) : Excludes 13 6 29 0x68ab5989576745130201 :=
  shadow 0x68ab5989576745130201 false false 0x201 0x9a5878564513 0xbcac9c8c7c6c false [6]
    h.p0 (by decide +kernel)

theorem end2794 (h : Pending) : Excludes 13 6 29 0x7cab6968785614132301 :=
  shadow 0x7cab6968785614132301 false true 0x32301 0x9a58576745 0xbcac9c7c674837261504 false [7]
    h.p1 (by decide +kernel)

theorem end2795 (h : Pending) : Excludes 13 6 29 0x7cab693868785614132301 :=
  shadow 0x7cab693868785614132301 false true 0x32301 0x9a7058576745 0xbcac9c7c674837261504 false [7]
    h.p1 (by decide +kernel)

theorem end2796 (h : Pending) : Excludes 13 6 29 0x6cab5989576745130201 :=
  shadow 0x6cab5989576745130201 false true 0x32301 0x9a58785645 0xbcac9c8c7c6c03 false [6]
    h.p1 (by decide +kernel)

theorem end2797 (h : Pending) : Excludes 13 6 29 0x8bbc9a78144656340201 :=
  shadow 0x8bbc9a78144656340201 false false 0x201 0x9a7814465634 0xbc8c false [8]
    h.p0 (by decide +kernel)

theorem end2798 (h : Pending) : Excludes 13 6 29 0x3cab477989672445022301 :=
  shadow 0x3cab477989672445022301 true false 0x13340201 0x9a36687856 0xab9b8b7b6b5b4b3b12 true [12]
    h.p3 (by decide +kernel)

theorem end2799 : Excludes 13 6 29 0x149a78462445022301 :=
  early ThreeLayers.validThirteen 0x149a78462445022301 0x9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2800 (h : Pending) : Excludes 13 6 29 0x5c9a78144656340201 :=
  shadow 0x5c9a78144656340201 false false 0x201 0x8967544134 0xac9c8c7c6c5c2a150c false [0]
    h.p0 (by decide +kernel)

theorem end2801 : Excludes 13 6 29 0x14ab477989672445022301 :=
  early ThreeLayers.validThirteen 0x14ab477989672445022301 0xab477989672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2802 (h : Pending) : Excludes 13 6 29 0x1aab89474656340201 :=
  shadow 0x1aab89474656340201 true false 0x13340201 0x896756 0xbc6c463a true [6]
    h.p3 (by decide +kernel)

theorem end2803 : Excludes 13 6 29 0x148b8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x148b8a9a78462445022301 0x8b8a9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2804 (h : Pending) : Excludes 13 6 29 0x596aacbc9a68785614132301 :=
  shadow 0x596aacbc9a68785614132301 false true 0x201 0x299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end2805 (h : Pending) : Excludes 13 6 29 0x5b6aacbc9a3868785614132301 :=
  shadow 0x5b6aacbc9a3868785614132301 false false 0x37576745132301 0x5aab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end2806 (h : Pending) : Excludes 13 6 29 0x3c8b8a9a78462445022301 :=
  shadow 0x3c8b8a9a78462445022301 true false 0x2445131201 0x7a798967 0xab9b8b7b6b4b3b1301 true [12]
    h.p16 (by decide +kernel)

theorem end2807 (h : Pending) : Excludes 13 6 29 0x138c6b6a8a9a78462445022301 :=
  shadow 0x138c6b6a8a9a78462445022301 true false 0x2445131201 0x7b4a49798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end2808 (h : Pending) : Excludes 13 6 29 0x9bbc699a68785614132301 :=
  shadow 0x9bbc699a68785614132301 false false 0x699a68785641132301 0 0xbcab9c6c14 false [6]
    h.p82 (by decide +kernel)

theorem end2809 (h : Pending) : Excludes 13 6 29 0x1cab8947672445022301 :=
  shadow 0x1cab8947672445022301 false true 0xab89670335452301 0 0xbcab9b8c7c6b4535251b0c false [0]
    h.p65 (by decide +kernel)

theorem end2810 (h : Pending) : Excludes 13 6 29 0x5c9a78044656341201 :=
  shadow 0x5c9a78044656341201 true false 0x9a785624130201 0 0xac8c796c5923 true [6]
    h.p51 (by decide +kernel)

theorem end2811 : Excludes 13 6 29 0x2c9a78561514132301 :=
  early ThreeLayers.validThirteen 0x2c9a78561514132301 0x9a78561514132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end2812 (h : Pending) : Excludes 13 6 29 0x598c6aacbc9a68785614132301 :=
  shadow 0x598c6aacbc9a68785614132301 false true 0x201 0xb299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end2813 (h : Pending) : Excludes 13 6 29 0x376889672445022301 :=
  shadow 0x376889672445022301 true false 0x13340201 0x577856 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end2814 (h : Pending) : Excludes 13 6 29 0x25bc9a68785614132301 :=
  shadow 0x25bc9a68785614132301 false true 0x32301 0xab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2815 (h : Pending) : Excludes 13 6 29 0x25bc9a3868785614132301 :=
  shadow 0x25bc9a3868785614132301 false true 0x32301 0xab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2816 (h : Pending) : Excludes 13 6 29 0x4ab8915576745132301 :=
  shadow 0x4ab8915576745132301 false true 0x201 0x9a7824465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2817 (h : Pending) : Excludes 13 6 29 0x25ab6968785614132301 :=
  shadow 0x25ab6968785614132301 false true 0x32301 0x9a58576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2818 (h : Pending) : Excludes 13 6 29 0x17bc8a9a78144656340201 :=
  shadow 0x17bc8a9a78144656340201 true false 0x16671335452301 0x9a08 0xac9b786858483828 true [10]
    h.p38 (by decide +kernel)

theorem end2819 (h : Pending) : Excludes 13 6 29 0x5bc9a784656341201 :=
  shadow 0x5bc9a784656341201 false true 0x201 0xab89674534 0xbcac9c8c7c6c5c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end2820 (h : Pending) : Excludes 13 6 29 0x6cab89576745130201 :=
  shadow 0x6cab89576745130201 false true 0x32301 0x9a785645 0xbcac9c8c7c6c03 false [6]
    h.p1 (by decide +kernel)

theorem end2821 (h : Pending) : Excludes 13 6 29 0x2cbc9a7856340201 :=
  shadow 0x2cbc9a7856340201 false true 0x201 0x9a785634 0x1b0c false [0]
    h.p0 (by decide +kernel)

theorem end2822 (h : Pending) : Excludes 13 6 29 0x5ab89474656341201 :=
  shadow 0x5ab89474656341201 true false 0x3656341201 0x9a78 0xbcac9c8c7c6c45261503 true [6]
    h.p10 (by decide +kernel)

theorem end2823 (h : Pending) : Excludes 13 6 29 0x2b9a785614132301 :=
  shadow 0x2b9a785614132301 false true 0x32301 0x896745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2824 (h : Pending) : Excludes 13 6 29 0x14ab89576745130201 :=
  shadow 0x14ab89576745130201 true false 0x13340201 0x9a7856 0xbcac9c8c7c56 true [7]
    h.p3 (by decide +kernel)

theorem end2825 (h : Pending) : Excludes 13 6 29 0x3cab89474656341201 :=
  shadow 0x3cab89474656341201 true false 0x3656341201 0x9a78 0xbcac9c8c7c6c5b45 true [6]
    h.p10 (by decide +kernel)

theorem end2826 (h : Pending) : Excludes 13 6 29 0x159a78044656341201 :=
  shadow 0x159a78044656341201 false true 0x201 0x8967144534 0xbcac9c8c7c6c5c2c1c01 false [1]
    h.p0 (by decide +kernel)

theorem end2827 : Excludes 13 6 29 0x259a78561514132301 :=
  early ThreeLayers.validThirteen 0x259a78561514132301 0x9a78561514132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end2828 (h : Pending) : Excludes 13 6 29 0x12bc9a48784656340201 :=
  shadow 0x12bc9a48784656340201 false false 0xab89376735452301 0 0x9c8b7b6b5b4b3b2b1a0c false [0]
    h.p67 (by decide +kernel)

theorem end2829 (h : Pending) : Excludes 13 6 29 0x38bc8a9a78462445022301 :=
  shadow 0x38bc8a9a78462445022301 true false 0x2445131201 0xab798967 0xbcac9c8c6747371301 true [8]
    h.p16 (by decide +kernel)

theorem end2830 : Excludes 13 6 29 0x1cbc9a78161545132301 :=
  early ThreeLayers.validThirteen 0x1cbc9a78161545132301 0xbc9a78161545132301 0 (0x1c,0,1,false,[0,1]) (by decide +kernel)

theorem end2832 (h : Pending) : Excludes 13 6 29 0x399bab8946672445022301 :=
  shadow 0x399bab8946672445022301 false false 0x7a7989672445022301 0 0xbcac9a8c6c574c372c0c false [0]
    h.p88 (by decide +kernel)

theorem end2833 (h : Pending) : Excludes 13 6 29 0x38bc6a8a9a78462445022301 :=
  shadow 0x38bc6a8a9a78462445022301 true false 0x2445131201 0xab49798967 0xbcac9c8c6747371301 true [8]
    h.p16 (by decide +kernel)

theorem end2834 (h : Pending) : Excludes 13 6 29 0x396c6b9bab8946672445022301 :=
  shadow 0x396c6b9bab8946672445022301 false false 0x7a7989672445022301 0x4b49 0xbcac9a8c6c574c372c0c false [0]
    h.p88 (by decide +kernel)

theorem end2835 (h : Pending) : Excludes 13 6 29 0x7cbc9a78161545132301 :=
  shadow 0x7cbc9a78161545132301 true false 0x161335452301 0x9a78 0x352402 true [12]
    h.p19 (by decide +kernel)

theorem end2836 (h : Pending) : Excludes 13 6 29 0x7cab8916671545132301 :=
  shadow 0x7cab8916671545132301 true false 0x161335452301 0x9a78 0xab9b8b7b352402 true [12]
    h.p19 (by decide +kernel)

theorem end2837 (h : Pending) : Excludes 13 6 29 0x78ab8916671545132301 :=
  shadow 0x78ab8916671545132301 true false 0x161335452301 0x9a78 0xbcac9c8c352402 true [8]
    h.p19 (by decide +kernel)

theorem end2838 (h : Pending) : Excludes 13 6 29 0x47bc9a48784656341201 :=
  shadow 0x47bc9a48784656341201 false true 0x201 0xab8947465634 0xbcac9c8c7c4c1201 false [4]
    h.p0 (by decide +kernel)

theorem end2839 (h : Pending) : Excludes 13 6 29 0x1bc9a786745341201 :=
  shadow 0x1bc9a786745341201 true false 0x4534120201 0x8967 0xbcab9a8c7b6a5c4b3a true [5]
    h.p9 (by decide +kernel)

theorem end2840 (h : Pending) : Excludes 13 6 29 0x45bc9a48784656341201 :=
  shadow 0x45bc9a48784656341201 false true 0x201 0xab8947674534 0xbcac9c8c7c6c5c4c1201 false [4]
    h.p0 (by decide +kernel)

theorem end2842 (h : Pending) : Excludes 13 6 29 0x37bc9a786745341201 :=
  shadow 0x37bc9a786745341201 true false 0x3656341201 0x9a78 0xac9b8c7b6c5c4b true [5]
    h.p10 (by decide +kernel)

theorem end2843 : Excludes 13 6 29 0x2c9a78161545132301 :=
  early ThreeLayers.validThirteen 0x2c9a78161545132301 0x9a78161545132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end2844 (h : Pending) : Excludes 13 6 29 0x4b9a78161545132301 :=
  shadow 0x4b9a78161545132301 false false 0x4541132301 0x8967 0xbcac9c8c7c6c5c4c14 false [4]
    h.p11 (by decide +kernel)

theorem end2845 : Excludes 13 6 29 0x34bc9a784656341201 :=
  early ThreeLayers.validThirteen 0x34bc9a784656341201 0xbc9a784656341201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end2846 (h : Pending) : Excludes 13 6 29 0x4cab89671445132301 :=
  shadow 0x4cab89671445132301 true false 0x231201 0x9a785614 0xab9b8b7b6b5b4b3c2b0b true [3]
    h.p2 (by decide +kernel)

theorem end2847 (h : Pending) : Excludes 13 6 29 0x4cab89671514132301 :=
  shadow 0x4cab89671514132301 true false 0x231201 0x9a785614 0xab9b8b7b6b5b4b3c2b0b true [3]
    h.p2 (by decide +kernel)

theorem end2848 (h : Pending) : Excludes 13 6 29 0x3b9a78462445022301 :=
  shadow 0x3b9a78462445022301 true false 0x2445131201 0x8967 0xbc9a8a7a6a4a3a1301 true [11]
    h.p16 (by decide +kernel)

theorem end2849 (h : Pending) : Excludes 13 6 29 0x4bbc9a7856341201 :=
  shadow 0x4bbc9a7856341201 false true 0x201 0x9a785634 0xbc4c1201 false [4]
    h.p0 (by decide +kernel)

theorem end2850 (h : Pending) : Excludes 13 6 29 0x5aab896745130201 :=
  shadow 0x5aab896745130201 false false 0x201 0x89674513 0xbcac5c false [5]
    h.p0 (by decide +kernel)

theorem end2851 (h : Pending) : Excludes 13 6 29 0x3ab896745341201 :=
  shadow 0x3ab896745341201 false true 0x201 0x9a785634 0xbcac9c8c7c6c5c24130c false [0]
    h.p0 (by decide +kernel)

theorem end2852 : Excludes 13 6 29 0x1ab896745132301 :=
  early ThreeLayers.validThirteen 0x1ab896745132301 0xab896745132301 0 (1,18,18,true,[3]) (by decide +kernel)

theorem end2856 (h : Pending) : Excludes 13 6 29 0x299a7856340201 :=
  shadow 0x299a7856340201 false false 0x201 0x785634 0xbcac2c190c false [0]
    h.p0 (by decide +kernel)

theorem end2857 (h : Pending) : Excludes 13 6 29 0x3a8946672445022301 :=
  shadow 0x3a8946672445022301 true false 0x13340201 0x783556 0xbcac89796959493912 true [10]
    h.p3 (by decide +kernel)

theorem end2858 (h : Pending) : Excludes 13 6 29 0x4aab89671445132301 :=
  shadow 0x4aab89671445132301 true false 0x2445131201 0x8967 0xbc5c4a3c2a0a true [3]
    h.p16 (by decide +kernel)

theorem end2859 (h : Pending) : Excludes 13 6 29 0x4aab89671514132301 :=
  shadow 0x4aab89671514132301 false false 0x4541132301 0x8967 0xbcac4c14 false [4]
    h.p11 (by decide +kernel)

theorem end2860 (h : Pending) : Excludes 13 6 29 0x14ab5989576745130201 :=
  shadow 0x14ab5989576745130201 true false 0x13340201 0x9a687856 0xbcac9c8c7c56 true [7]
    h.p3 (by decide +kernel)

theorem end2861 (h : Pending) : Excludes 13 6 29 0x3aab8915576745022301 :=
  shadow 0x3aab8915576745022301 false false 0x6376735452301 0x89 0xbcac57463c2613 false [3]
    h.p48 (by decide +kernel)

theorem end2862 (h : Pending) : Excludes 13 6 29 0x3889672445022301 :=
  shadow 0x3889672445022301 false true 0x32301 0x671445 0xbcac9c8c28180c false [0]
    h.p1 (by decide +kernel)

theorem end2863 (h : Pending) : Excludes 13 6 29 0x3c7bab7989672445022301 :=
  shadow 0x3c7bab7989672445022301 false false 0xab89376735452301 8 0xbcac7a6c59483a2c0c false [0]
    h.p67 (by decide +kernel)

theorem end2864 (h : Pending) : Excludes 13 6 29 0x1bbc9a48784656340201 :=
  shadow 0x1bbc9a48784656340201 true false 0x13340201 0x9a687856 0x6c463b true [6]
    h.p3 (by decide +kernel)

theorem end2865 (h : Pending) : Excludes 13 6 29 0x6aab8916671545132301 :=
  shadow 0x6aab8916671545132301 false false 0x3376735452301 0x89 0xbc7a574635241c02 false [1]
    h.p47 (by decide +kernel)

theorem end2866 (h : Pending) : Excludes 13 6 29 0x387bab7989672445022301 :=
  shadow 0x387bab7989672445022301 false true 0x32301 0x798972671445 0xbcac9a8c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2867 (h : Pending) : Excludes 13 6 29 0x1a7bab7989672445022301 :=
  shadow 0x1a7bab7989672445022301 false false 0x7a7989672445022301 0 0xbcac1c false [1]
    h.p88 (by decide +kernel)

theorem end2868 (h : Pending) : Excludes 13 6 29 0x387a7989672445022301 :=
  shadow 0x387a7989672445022301 false true 0x32301 0x7872671445 0xbcac8c29190c false [0]
    h.p1 (by decide +kernel)

theorem end2869 (h : Pending) : Excludes 13 6 29 0x177bab7989672445022301 :=
  shadow 0x177bab7989672445022301 false false 0x17671545132301 0x6889 0xbcac9a8c6c59483a260c false [0]
    h.p52 (by decide +kernel)

theorem end2870 (h : Pending) : Excludes 13 6 29 0x1bbc488a9a784656340201 :=
  shadow 0x1bbc488a9a784656340201 true false 0x13340201 0x688a9a7856 0x6c463b true [6]
    h.p3 (by decide +kernel)

theorem end2871 (h : Pending) : Excludes 13 6 29 0x3b7a7989672445022301 :=
  shadow 0x3b7a7989672445022301 true false 0x13340201 0x69687856 0xbc9a8a7a6a5a4a3a12 true [11]
    h.p3 (by decide +kernel)

theorem end2872 (h : Pending) : Excludes 13 6 29 0x177a7989672445022301 :=
  shadow 0x177a7989672445022301 false false 0x465641132301 0x5778 0xbcac7c6c58473925140c false [0]
    h.p25 (by decide +kernel)

theorem end2873 (h : Pending) : Excludes 13 6 29 0x3a89672445022301 :=
  shadow 0x3a89672445022301 true false 0x13340201 0x7856 0xbcac89796959493912 true [10]
    h.p3 (by decide +kernel)

theorem end2874 (h : Pending) : Excludes 13 6 29 0x3589466745022301 :=
  shadow 0x3589466745022301 false true 0x201 0x78155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end2875 (h : Pending) : Excludes 13 6 29 0x3bab5889576745022301 :=
  shadow 0x3bab5889576745022301 false true 0x201 0x699a68785634 0xbc9a897867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end2880 (h : Pending) : Excludes 13 6 29 0x498a9a78462445022301 :=
  shadow 0x498a9a78462445022301 false true 0x611545132301 0x8978 0xbcac9c5c4c35251303 false [4]
    h.p27 (by decide +kernel)

theorem end2881 (h : Pending) : Excludes 13 6 29 0x496a8a9a78462445022301 :=
  shadow 0x496a8a9a78462445022301 false true 0x611545132301 0x698978 0xbcac9c5c4c35251303 false [4]
    h.p27 (by decide +kernel)

theorem end2883 : Excludes 13 6 29 0x568926466745022301 :=
  shadow 0x568926466745022301 false true 0x141545132301 0x67 0xbcac9c8c786c5c4c35251303 false [4]
    f29 (by decide +kernel)

theorem end2885 : Excludes 13 6 29 0x2c26466745022301 :=
  early ThreeLayers.validThirteen 0x2c26466745022301 0x26466745022301 0 (0x2c,0,2,false,[0,2]) (by decide +kernel)

theorem end2886 : Excludes 13 6 29 0x2c8925576745022301 :=
  early ThreeLayers.validThirteen 0x2c8925576745022301 0x8925576745022301 0 (0x2c,0,2,false,[0,2]) (by decide +kernel)

theorem end2887 (h : Pending) : Excludes 13 6 29 0x4bacbc9a48784656340201 :=
  shadow 0x4bacbc9a48784656340201 false false 0x201 0xab9a4878465634 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end2888 (h : Pending) : Excludes 13 6 29 0x79acbc9a48784656340201 :=
  shadow 0x79acbc9a48784656340201 false false 0x201 0x9bab8947465634 0xbcac9c8c7c false [7]
    h.p0 (by decide +kernel)

theorem end2889 (h : Pending) : Excludes 13 6 29 0x59acbc9a48784656340201 :=
  shadow 0x59acbc9a48784656340201 false false 0x201 0x9bab8947674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2890 (h : Pending) : Excludes 13 6 29 0x57bc8a9a784656340201 :=
  shadow 0x57bc8a9a784656340201 false false 0x201 0xab7989674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2891 (h : Pending) : Excludes 13 6 29 0x579a48784656340201 :=
  shadow 0x579a48784656340201 false false 0x201 0x8947674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2892 (h : Pending) : Excludes 13 6 29 0x589bab89474656340201 :=
  shadow 0x589bab89474656340201 false false 0x201 0x8a9a78464534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2893 (h : Pending) : Excludes 13 6 29 0x579a784656340201 :=
  shadow 0x579a784656340201 false false 0x201 0x89674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2894 (h : Pending) : Excludes 13 6 29 0x25699a68785614132301 :=
  shadow 0x25699a68785614132301 false true 0x32301 0x5889576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end2895 (h : Pending) : Excludes 13 6 29 0x689671445132301 :=
  shadow 0x689671445132301 false true 0x201 0x78562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end2896 : Excludes 13 6 29 0x2889671514132301 :=
  early ThreeLayers.validThirteen 0x2889671514132301 0x89671514132301 0 (0x28,2,3,false,[1,2]) (by decide +kernel)

theorem end2897 (h : Pending) : Excludes 13 6 29 0x4c488a9a784656340201 :=
  shadow 0x4c488a9a784656340201 false false 0x8115576745132301 0 0x9c8a786c5a483c2a190c false [0]
    h.p72 (by decide +kernel)

theorem end2898 (h : Pending) : Excludes 13 6 29 0x8a89671514132301 :=
  shadow 0x8a89671514132301 false false 0x4541132301 0x67 0xbcac9c8c14 false [8]
    h.p11 (by decide +kernel)

theorem end2899 (h : Pending) : Excludes 13 6 29 0x599a48784656340201 :=
  shadow 0x599a48784656340201 false false 0x201 0x8947674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2900 (h : Pending) : Excludes 13 6 29 0x8a8915576745022301 :=
  shadow 0x8a8915576745022301 false false 0x6376735452301 0 0xbcac9c8c57462613 false [8]
    h.p48 (by decide +kernel)

theorem end2901 (h : Pending) : Excludes 13 6 29 0x488915576745022301 :=
  shadow 0x488915576745022301 false false 0x6376735452301 0 0xbcac9c8c6c574c2613 false [4]
    h.p48 (by decide +kernel)

theorem end2902 (h : Pending) : Excludes 13 6 29 0x5889474656340201 :=
  shadow 0x5889474656340201 false false 0x201 0x78464534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2903 (h : Pending) : Excludes 13 6 29 0xac9bab8915576745022301 :=
  shadow 0xac9bab8915576745022301 false false 0x6376735452301 0x9a89 0xbcac57462613 false [10]
    h.p48 (by decide +kernel)

theorem end2904 (h : Pending) : Excludes 13 6 29 0x4a9bab8915576745022301 :=
  shadow 0x4a9bab8915576745022301 false false 0x6376735452301 0x9a89 0xbcac6c574c2613 false [4]
    h.p48 (by decide +kernel)

theorem end2906 (h : Pending) : Excludes 13 6 29 0x1c699a68785614132301 :=
  shadow 0x1c699a68785614132301 false false 0x4541132301 0x798967 0x89786c5614 false [6]
    h.p11 (by decide +kernel)

theorem end2907 (h : Pending) : Excludes 13 6 29 0x397aab7989671445132301 :=
  shadow 0x397aab7989671445132301 false false 0x37576745132301 0x5889 0xbcac9a8c7a6c5a4c1c false [1]
    h.p53 (by decide +kernel)

theorem end2908 : Excludes 13 6 29 0x299a78161545132301 :=
  early ThreeLayers.validThirteen 0x299a78161545132301 0x9a78161545132301 0 (0x29,2,3,false,[1,2]) (by decide +kernel)

theorem end2909 (h : Pending) : Excludes 13 6 29 0x1c5889576745022301 :=
  shadow 0x1c5889576745022301 true false 0x3656341201 0x778 0x7c6858493827 true [7]
    h.p10 (by decide +kernel)

theorem end2910 (h : Pending) : Excludes 13 6 29 0x3c8b6a8a9a78462445022301 :=
  shadow 0x3c8b6a8a9a78462445022301 true false 0x2445131201 0x7a49798967 0xab9b8b7b6b4b3b1301 true [12]
    h.p16 (by decide +kernel)

theorem end2911 (h : Pending) : Excludes 13 6 29 0x57bc4a8a9a78144656340201 :=
  shadow 0x57bc4a8a9a78144656340201 false false 0x201 0xab49798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end2912 (h : Pending) : Excludes 13 6 29 0x398b6a8a9a78462445022301 :=
  shadow 0x398b6a8a9a78462445022301 false true 0x32301 0x89628278461445 0xbc9c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end2913 : Excludes 13 6 29 0x148b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x148b6a8a9a78462445022301 0x8b6a8a9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end2915 : Excludes 13 6 29 0x595b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x595b1cbc8c6b6a8a9a78462445022301 0x5b1cbc8c6b6a8a9a78462445022301 0 (0x59,23,23,false,[]) (by decide +kernel)

theorem end2918 (h : Pending) : Excludes 13 6 29 0x23a6aacbc9a68785614132301 :=
  shadow 0x23a6aacbc9a68785614132301 true false 0x488a9a784656340201 0x2b 0xac9b8b786b584b3812 true []
    h.p84 (by decide +kernel)

theorem end2919 (h : Pending) : Excludes 13 6 29 0x123a6aacbc9a68785614132301 :=
  shadow 0x123a6aacbc9a68785614132301 false false 0x37ab79896735452301 0xb71b 0xbcac9b8a7c6b5a4c3b2a1c false [1]
    h.p80 (by decide +kernel)

theorem end2920 (h : Pending) : Excludes 13 6 29 0x128c3a6aacbc9a68785614132301 :=
  shadow 0x128c3a6aacbc9a68785614132301 false false 0x37ab79896735452301 0x59b71b 0xbcac9b8a7c6b5a4c3b2a1c false [1]
    h.p80 (by decide +kernel)

theorem end2921 (h : Pending) : Excludes 13 6 29 0x126a3cacbc9a3868785614132301 :=
  shadow 0x126a3cacbc9a3868785614132301 false false 0x37576745132301 0x593b9bab89 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end2925 : Excludes 13 6 29 0x2cbc9a1778155614132301 :=
  early ThreeLayers.validThirteen 0x2cbc9a1778155614132301 0xbc9a1778155614132301 0 (0x2c,2,3,false,[2]) (by decide +kernel)

theorem end2926 : Excludes 13 6 29 0x28bc9a1778155614132301 :=
  early ThreeLayers.validThirteen 0x28bc9a1778155614132301 0xbc9a1778155614132301 0 (0x28,2,3,false,[2]) (by decide +kernel)

theorem end2927 : Excludes 13 6 29 0x2cbc9a78155614132301 :=
  early ThreeLayers.validThirteen 0x2cbc9a78155614132301 0xbc9a78155614132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end2928 : Excludes 13 6 29 0x6c099c9bab89466745022301 :=
  shadow 0x6c099c9bab89466745022301 false false 0x2858576745022301 0x9a 0xab9b8c7a695b4c3a291b0c false []
    f77 (by decide +kernel)

theorem end2929 : Excludes 13 6 29 0x2c9c9bab89466745022301 :=
  shadow 0x2c9c9bab89466745022301 false false 0x2858576745022301 0x9a 0xab9b8c7a695b4c false [4]
    f77 (by decide +kernel)

theorem end2930 : Excludes 13 6 29 0x2c9c9bab8904466745022301 :=
  shadow 0x2c9c9bab8904466745022301 false false 0x2858576745022301 0x9a 0xab9b8c7a695b4c0c false []
    f77 (by decide +kernel)

theorem end2931 : Excludes 13 6 29 0x48bc9a58576745022301 :=
  early ThreeLayers.validThirteen 0x48bc9a58576745022301 0xbc9a58576745022301 0 (0x48,22,22,true,[7]) (by decide +kernel)

theorem end2932 (h : Pending) : Excludes 13 6 29 0x4cbc9a0558576745022301 :=
  shadow 0x4cbc9a0558576745022301 false true 0x32301 0x9a28276745 0x4535241b0c false []
    h.p1 (by decide +kernel)

theorem end2933 : Excludes 13 6 29 0x48bc9a0558576745022301 :=
  early ThreeLayers.validThirteen 0x48bc9a0558576745022301 0xbc9a0558576745022301 0 (0x48,22,22,true,[7]) (by decide +kernel)

theorem end2935 (h : Pending) : Excludes 13 6 29 0x9bbc9a785624130201 :=
  shadow 0x9bbc9a785624130201 false false 0x201 0x9a78562413 0xbcab9c false [9]
    h.p0 (by decide +kernel)

theorem end2937 (h : Pending) : Excludes 13 6 29 0x6cab188916671545132301 :=
  shadow 0x6cab188916671545132301 false false 0x611545132301 0x9a78 0xab9b8b7b1c false []
    h.p27 (by decide +kernel)

theorem end2938 (h : Pending) : Excludes 13 6 29 0x9cab5889576745022301 :=
  shadow 0x9cab5889576745022301 true false 0x9a785624130201 0x57 0xbcac9c7c4b38271605 true [7]
    h.p51 (by decide +kernel)

theorem end2939 (h : Pending) : Excludes 13 6 29 0x5cbc9a58576745022301 :=
  shadow 0x5cbc9a58576745022301 true false 0x9a785624130201 0x57 0xbc7c4b38271605 true [7]
    h.p51 (by decide +kernel)

theorem end2940 (h : Pending) : Excludes 13 6 29 0x6cbc9a58576745022301 :=
  shadow 0x6cbc9a58576745022301 true false 0x9a785624130201 0x57 0xbc7c564b38271605 true [7]
    h.p51 (by decide +kernel)

theorem end2941 (h : Pending) : Excludes 13 6 29 0x4aacbc9a58576745022301 :=
  shadow 0x4aacbc9a58576745022301 true false 0x144656341201 0x799a78 0xbc9a897c6b57483a291807 true [7]
    h.p22 (by decide +kernel)

theorem end2942 (h : Pending) : Excludes 13 6 29 0x4aacbc9a0558576745022301 :=
  shadow 0x4aacbc9a0558576745022301 true false 0x144656341201 0x70799a78 0xbc9a897c6b57483a291807 true [7]
    h.p22 (by decide +kernel)

theorem end2943 (h : Pending) : Excludes 13 6 29 0x5cbc9a0558576745022301 :=
  shadow 0x5cbc9a0558576745022301 false false 0x465641132301 0x9a78 0xbc8b78675c4c38271b0c false []
    h.p25 (by decide +kernel)

theorem end2944 (h : Pending) : Excludes 13 6 29 0x5aacbc9a0558576745022301 :=
  shadow 0x5aacbc9a0558576745022301 false false 0x4668785641132301 0x9a 0xbcac9c8b7a695c4c3a291b0c false []
    h.p68 (by decide +kernel)

theorem end2945 : Excludes 13 6 29 0x1bbc9a78161545132301 :=
  early ThreeLayers.validThirteen 0x1bbc9a78161545132301 0xbc9a78161545132301 0 (0x1b,0,1,false,[0,1]) (by decide +kernel)

theorem end2946 (h : Pending) : Excludes 13 6 29 0x5cab055989576745022301 :=
  shadow 0x5cab055989576745022301 false false 0x611545132301 0x9a78 0xbcac9c8c7867564c38271b0c false []
    h.p27 (by decide +kernel)

theorem end2947 (h : Pending) : Excludes 13 6 29 0x9cbc9a0558576745022301 :=
  shadow 0x9cbc9a0558576745022301 false true 0x32301 0x7a79896745 0x8a7968574635241b0c false []
    h.p1 (by decide +kernel)

theorem end2948 : Excludes 13 6 29 0x8bbc9a0558576745022301 :=
  shadow 0x8bbc9a0558576745022301 false false 0x455614132301 0x9a78 0x8c78675b4c38271b0c false []
    f26 (by decide +kernel)

theorem end2950 (h : Pending) : Excludes 13 6 29 0x9bbc9a7856341201 :=
  shadow 0x9bbc9a7856341201 false true 0x201 0x9a785634 0xbcab9c1201 false [9]
    h.p0 (by decide +kernel)

theorem end2951 : Excludes 13 6 29 0x9c299bab89466745022301 :=
  shadow 0x9c299bab89466745022301 false true 0x8225576745022301 0x9a 0xab9b8c7a695b4c36251407 false [4]
    f76 (by decide +kernel)

theorem end2952 : Excludes 13 6 29 0x9c299bab8904466745022301 :=
  shadow 0x9c299bab8904466745022301 false true 0x8225576745022301 0x9a 0xbcab9b8a7a695b473625140c false []
    f76 (by decide +kernel)

theorem end2953 : Excludes 13 6 29 0x276aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x276aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2954 : Excludes 13 6 29 0x273a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x273a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x27,21,21,true,[10]) (by decide +kernel)

theorem end2955 : Excludes 13 6 29 0x27ac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x27ac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2956 : Excludes 13 6 29 0x274a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end2957 (h : Pending) : Excludes 13 6 29 0x6abc16699a68785614132301 :=
  shadow 0x6abc16699a68785614132301 false false 0x4541132301 0xab798967 0xbcac89786c564c1c false []
    h.p11 (by decide +kernel)

theorem end2958 (h : Pending) : Excludes 13 6 29 0x2bab89466745022301 :=
  shadow 0x2bab89466745022301 false true 0x32301 0x89466745 0xbc231a0c false [0]
    h.p1 (by decide +kernel)

theorem end2959 (h : Pending) : Excludes 13 6 29 0x2bab8904466745022301 :=
  shadow 0x2bab8904466745022301 false true 0x32301 0x89466745 0xbc231a0c false []
    h.p1 (by decide +kernel)

theorem end2960 (h : Pending) : Excludes 13 6 29 0x4bab6889672445022301 :=
  shadow 0x4bab6889672445022301 false true 0x3376735452301 0x89 0xbc7a6c5634271205 false [6]
    h.p47 (by decide +kernel)

theorem end2961 (h : Pending) : Excludes 13 6 29 0x35ab6889672445022301 :=
  shadow 0x35ab6889672445022301 true false 0x13340201 0x9a577856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end2962 (h : Pending) : Excludes 13 6 29 0x358aab8926466745022301 :=
  shadow 0x358aab8926466745022301 false true 0x201 0x799a7835155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end2963 (h : Pending) : Excludes 13 6 29 0x7cab188916671545132301 :=
  shadow 0x7cab188916671545132301 true false 0x161335452301 0x9a1778 0xab9b8b7b352402 true [12]
    h.p19 (by decide +kernel)

theorem end2964 (h : Pending) : Excludes 13 6 29 0x8aab896745130201 :=
  shadow 0x8aab896745130201 false false 0x201 0x89674513 0xbcac9a8c false [8]
    h.p0 (by decide +kernel)

theorem end2966 : Excludes 13 6 29 0x34299bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x34299bab8904466745022301 0x299bab8904466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end2967 : Excludes 13 6 29 0x89299bab89466745022301 :=
  early ThreeLayers.validThirteen 0x89299bab89466745022301 0x299bab89466745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end2968 : Excludes 13 6 29 0x89299bab8904466745022301 :=
  early ThreeLayers.validThirteen 0x89299bab8904466745022301 0x299bab8904466745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end2970 : Excludes 13 6 29 0x436166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x436166a3cacbc9a3868785614132301 0x36166a3cacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2971 : Excludes 13 6 29 0x436166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x436166aacbc9a3868785614132301 0x36166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end2972 (h : Pending) : Excludes 13 6 29 0x68bc9a1778155614132301 :=
  shadow 0x68bc9a1778155614132301 true false 0x155614132301 0xab8917 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end2973 (h : Pending) : Excludes 13 6 29 0x16ab8915576745132301 :=
  shadow 0x16ab8915576745132301 true false 0x161335452301 0x9a78 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end2974 (h : Pending) : Excludes 13 6 29 0x16ab893715576745132301 :=
  shadow 0x16ab893715576745132301 true false 0x161335452301 0x9a78 0xbcac9c8c7c352402 true []
    h.p19 (by decide +kernel)

theorem end2975 (h : Pending) : Excludes 13 6 29 0x15bc9a3868785614132301 :=
  shadow 0x15bc9a3868785614132301 true false 0x155614132301 0x9a78 0xac9b8c7b true []
    h.p31 (by decide +kernel)

theorem end2976 (h : Pending) : Excludes 13 6 29 0x16bc9a68785614132301 :=
  shadow 0x16bc9a68785614132301 true false 0x165614132301 0x9a78 0xac9b8c7b5b true [8]
    h.p32 (by decide +kernel)

theorem end2977 (h : Pending) : Excludes 13 6 29 0x16bc9a3868785614132301 :=
  shadow 0x16bc9a3868785614132301 true false 0x165614132301 0x9a78 0xac9b8c7b5b true []
    h.p32 (by decide +kernel)

theorem end2978 (h : Pending) : Excludes 13 6 29 0x68c6aacbc9a68785614132301 :=
  shadow 0x68c6aacbc9a68785614132301 true false 0x16671335452301 0x7a7989 0xab9b8b5b4a39281701 true []
    h.p38 (by decide +kernel)

theorem end2979 (h : Pending) : Excludes 13 6 29 0x1cab8915576745132301 :=
  shadow 0x1cab8915576745132301 true false 0x161335452301 0x9a78 0xbcac9c8c7c6b5c4b3c2b0b true [3]
    h.p19 (by decide +kernel)

theorem end2980 (h : Pending) : Excludes 13 6 29 0x1cab893715576745132301 :=
  shadow 0x1cab893715576745132301 true false 0x161335452301 0x9a78 0xbcac9c8c7c6b4b352b0b true []
    h.p19 (by decide +kernel)

theorem end2981 : Excludes 13 6 29 0x5a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5a3a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x5a,23,23,false,[]) (by decide +kernel)

theorem end2982 : Excludes 13 6 29 0x6b388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (0x6b,16,4,false,[]) (by decide +kernel)

theorem end2983 : Excludes 13 6 29 0x67366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x67,16,4,false,[]) (by decide +kernel)

theorem end2984 : Excludes 13 6 29 0x673aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x673aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x67,4,4,false,[]) (by decide +kernel)

theorem end2985 : Excludes 13 6 29 0x676a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x67,21,21,true,[10]) (by decide +kernel)

theorem end2986 : Excludes 13 6 29 0x67ac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67ac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x67,21,21,false,[]) (by decide +kernel)

theorem end2987 : Excludes 13 6 29 0x674a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x674a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x67,21,21,false,[]) (by decide +kernel)

theorem end2988 (h : Pending) : Excludes 13 6 29 0x353a6a166aacbc9a68785614132301 :=
  shadow 0x353a6a166aacbc9a68785614132301 false true 0x201 0x692942299bab8947465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end2989 : Excludes 13 6 29 0x5a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5a36166aacbc9a3868785614132301 0x36166aacbc9a3868785614132301 0 (0x5a,23,23,false,[]) (by decide +kernel)

theorem end2990 : Excludes 13 6 29 0x676a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0x67,16,4,false,[]) (by decide +kernel)

theorem end2991 : Excludes 13 6 29 0x676a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x67,21,21,true,[10]) (by decide +kernel)

theorem end2992 : Excludes 13 6 29 0x67ac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67ac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x67,21,21,false,[]) (by decide +kernel)

theorem end2993 : Excludes 13 6 29 0x674a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x674a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x67,21,21,false,[]) (by decide +kernel)

theorem end2994 : Excludes 13 6 29 0x673aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x673aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x67,21,21,false,[]) (by decide +kernel)

theorem end2995 : Excludes 13 6 29 0x376aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x376aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x37,4,4,false,[]) (by decide +kernel)

theorem end2996 : Excludes 13 6 29 0x373a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x373a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x37,21,21,true,[10]) (by decide +kernel)

theorem end2997 : Excludes 13 6 29 0x37ac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37ac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x37,21,21,false,[]) (by decide +kernel)

theorem end2998 : Excludes 13 6 29 0x374a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x374a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x37,21,21,false,[]) (by decide +kernel)

theorem end2999 (h : Pending) : Excludes 13 6 29 0x48bc9a1778155614132301 :=
  shadow 0x48bc9a1778155614132301 true false 0x155614132301 0xab8917 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end3000 (h : Pending) : Excludes 13 6 29 0x1cbc699a68785614132301 :=
  shadow 0x1cbc699a68785614132301 true false 0x165614132301 0x899a78 0x8c685b true [8]
    h.p32 (by decide +kernel)

theorem end3003 (h : Pending) : Excludes 13 6 29 0x123b9bab8915576745132301 :=
  shadow 0x123b9bab8915576745132301 true false 0x161335452301 0x8a9a78 0xbc9a8a7a5a463a26 true []
    h.p19 (by decide +kernel)

theorem end3004 (h : Pending) : Excludes 13 6 29 0x169bab8915576745132301 :=
  shadow 0x169bab8915576745132301 true false 0x161335452301 0x8a9a78 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end3005 (h : Pending) : Excludes 13 6 29 0x165b9bab8915576745132301 :=
  shadow 0x165b9bab8915576745132301 true false 0x161335452301 0x3a8a9a78 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end3006 (h : Pending) : Excludes 13 6 29 0x129bab8915576745132301 :=
  shadow 0x129bab8915576745132301 true false 0x161335452301 0x8a9a78 0xbcac9c8c7c5c463c26 true [3]
    h.p19 (by decide +kernel)

theorem end3007 (h : Pending) : Excludes 13 6 29 0x163b9bab8915576745132301 :=
  shadow 0x163b9bab8915576745132301 false false 0x37576745132301 0x199a89 0xbcac7a6c59481c false [1]
    h.p53 (by decide +kernel)

theorem end3008 (h : Pending) : Excludes 13 6 29 0x26ab89576745022301 :=
  shadow 0x26ab89576745022301 false true 0x201 0x9a78355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end3009 (h : Pending) : Excludes 13 6 29 0x4c6889672445022301 :=
  shadow 0x4c6889672445022301 false true 0x611545132301 0x78 0x89796c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end3010 (h : Pending) : Excludes 13 6 29 0x2bab896745022301 :=
  shadow 0x2bab896745022301 false true 0x32301 0x896745 0xbc231a0c false [0]
    h.p1 (by decide +kernel)

theorem end3011 (h : Pending) : Excludes 13 6 29 0xabc16699a68785614132301 :=
  shadow 0xabc16699a68785614132301 true false 0x9a785624130201 0x166268 0xac9b4c3c2b true [3]
    h.p51 (by decide +kernel)

theorem end3012 (h : Pending) : Excludes 13 6 29 0x1bc9a68785614132301 :=
  shadow 0x1bc9a68785614132301 false true 0x201 0xab8957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3013 (h : Pending) : Excludes 13 6 29 0x12bc9a3868785614132301 :=
  shadow 0x12bc9a3868785614132301 false false 0x37576745132301 0xab89 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end3014 (h : Pending) : Excludes 13 6 29 0x12ab8915576745132301 :=
  shadow 0x12ab8915576745132301 true false 0x161335452301 0x9a78 0xbcac9c8c7c5c463c26 true [3]
    h.p19 (by decide +kernel)

theorem end3015 (h : Pending) : Excludes 13 6 29 0x12ab893715576745132301 :=
  shadow 0x12ab893715576745132301 true false 0x161335452301 0x9a78 0xbcac9c8c7c463526 true []
    h.p19 (by decide +kernel)

theorem end3016 (h : Pending) : Excludes 13 6 29 0xac6b9bab892604466745022301 :=
  shadow 0xac6b9bab892604466745022301 false true 0x37576745132301 0x5a9a8915 0xbcac67574737271707 false [10]
    h.p53 (by decide +kernel)

theorem end3017 (h : Pending) : Excludes 13 6 29 0x9bc16699a68785614132301 :=
  shadow 0x9bc16699a68785614132301 true false 0x2445131201 0x9a32383767 0xbcab9c8c5b4837261301 true [8]
    h.p16 (by decide +kernel)

theorem end3018 (h : Pending) : Excludes 13 6 29 0x2cbc9a58576745022301 :=
  shadow 0x2cbc9a58576745022301 false true 0x32301 0x9a58576745 0x231b0c false [0]
    h.p1 (by decide +kernel)

theorem end3019 : Excludes 13 6 29 0x28bc9a0558576745022301 :=
  shadow 0x28bc9a0558576745022301 false false 0x455614132301 0x9a78 0xbcab9c8b7c6c5b4c36241b0c false []
    f26 (by decide +kernel)

theorem end3020 : Excludes 13 6 29 0x28bc9a58576745022301 :=
  shadow 0x28bc9a58576745022301 false false 0x455614132301 0x9a78 0xbcab9c8b7c6c5b4c36241b0c false [0]
    f26 (by decide +kernel)

theorem end3021 (h : Pending) : Excludes 13 6 29 0x68892604466745022301 :=
  shadow 0x68892604466745022301 false true 0x17671545132301 0 0xbcac9c7c675c3425180c false []
    h.p52 (by decide +kernel)

theorem end3022 (h : Pending) : Excludes 13 6 29 0x67ab6968785614132301 :=
  shadow 0x67ab6968785614132301 false true 0x32301 0x9a58576745 0xbcac9c6c4837261504 false [6]
    h.p1 (by decide +kernel)

theorem end3023 (h : Pending) : Excludes 13 6 29 0x56ab693868785614132301 :=
  shadow 0x56ab693868785614132301 false false 0x37576745132301 0x9a18 0xbcac9c78685c48 false [5]
    h.p53 (by decide +kernel)

theorem end3024 (h : Pending) : Excludes 13 6 29 0x586889672445022301 :=
  shadow 0x586889672445022301 false true 0x32301 0x61466745 0xbcac9c786c574537261504 false [6]
    h.p1 (by decide +kernel)

theorem end3025 : Excludes 13 6 29 0x276a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x276a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0x27,16,4,false,[]) (by decide +kernel)

theorem end3026 : Excludes 13 6 29 0x2b6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0x2b,16,4,false,[]) (by decide +kernel)

theorem end3027 : Excludes 13 6 29 0x5a7aab7989672445022301 :=
  shadow 0x5a7aab7989672445022301 false false 0x37670335452301 0x8689 0xbcac7c68594639281a0c false [0]
    f44 (by decide +kernel)

theorem end3028 (h : Pending) : Excludes 13 6 29 0x35ab892604466745022301 :=
  shadow 0x35ab892604466745022301 false true 0x201 0x9a7835155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end3029 (h : Pending) : Excludes 13 6 29 0x57ab8946672445022301 :=
  shadow 0x57ab8946672445022301 false true 0x201 0x9a7851355634 0xbcac9c8c7c6c5c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end3030 (h : Pending) : Excludes 13 6 29 0x5b7aab7989672445022301 :=
  shadow 0x5b7aab7989672445022301 false true 0x201 0x818a9a78355634 0xbcac9a8978675c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end3031 : Excludes 13 6 29 0x79299bab89466745022301 :=
  shadow 0x79299bab89466745022301 false true 0x288925576745022301 0 0xbc9a8c78695a4c36251407 false [4]
    f97 (by decide +kernel)

theorem end3032 : Excludes 13 6 29 0x79299bab8904466745022301 :=
  shadow 0x79299bab8904466745022301 false true 0x288925576745022301 0 0xbc9a78695a473625140c false []
    f97 (by decide +kernel)

theorem end3033 (h : Pending) : Excludes 13 6 29 0x18088c6b6a8a9a78462445022301 :=
  shadow 0x18088c6b6a8a9a78462445022301 false false 0x465641132301 0x9a93795778 0xab897c6958473b25140c false []
    h.p25 (by decide +kernel)

theorem end3036 : Excludes 13 6 29 0x256c6b9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x256c6b9bab892604466745022301 0x6c6b9bab892604466745022301 0 (0x25,6,6,false,[]) (by decide +kernel)

theorem end3037 : Excludes 13 6 29 0x346c6b9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x346c6b9bab892604466745022301 0x6c6b9bab892604466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end3042 : Excludes 13 6 29 0x695bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x695bbc055bbc8c6b6a8a9a78462445022301 0x5bbc055bbc8c6b6a8a9a78462445022301 0 (0x69,0,0,false,[]) (by decide +kernel)

theorem end3043 : Excludes 13 6 29 0x69055b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x69055b1cbc8c6b6a8a9a78462445022301 0x55b1cbc8c6b6a8a9a78462445022301 0 (0x69,23,23,false,[]) (by decide +kernel)

theorem end3044 (h : Pending) : Excludes 13 6 29 0x9c6b9bab8926466745022301 :=
  shadow 0x9c6b9bab8926466745022301 false false 0x7a7989672445022301 0x49 0xac9b8c7b6c5b4c351b0c false [0]
    h.p88 (by decide +kernel)

theorem end3045 (h : Pending) : Excludes 13 6 29 0x9c6b9bab892604466745022301 :=
  shadow 0x9c6b9bab892604466745022301 false false 0x7a7989672445022301 0x49 0xac9b8c7b6c5b4c351b0c false []
    h.p88 (by decide +kernel)

theorem end3046 : Excludes 13 6 29 0x495bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x495bbc055bbc8c6b6a8a9a78462445022301 0x5bbc055bbc8c6b6a8a9a78462445022301 0 (0x49,0,0,false,[]) (by decide +kernel)

theorem end3047 (h : Pending) : Excludes 13 6 29 0x8c9bab8925576745022301 :=
  shadow 0x8c9bab8925576745022301 false false 0x201 0x1a9a3668785634 0xab9b8c7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end3049 (h : Pending) : Excludes 13 6 29 0x18088b8a9a78462445022301 :=
  shadow 0x18088b8a9a78462445022301 false false 0x465641132301 0x795778 0xbc897c6958473a25140c false []
    h.p25 (by decide +kernel)

theorem end3050 (h : Pending) : Excludes 13 6 29 0x18088b6a8a9a78462445022301 :=
  shadow 0x18088b6a8a9a78462445022301 false false 0x465641132301 0x93795778 0xbc897c6958473a25140c false []
    h.p25 (by decide +kernel)

theorem end3051 (h : Pending) : Excludes 13 6 29 0x6a9bab8926466745022301 :=
  shadow 0x6a9bab8926466745022301 false true 0x17671545132301 0x9689 0xbc7c675c34251a0c false [0]
    h.p52 (by decide +kernel)

theorem end3052 (h : Pending) : Excludes 13 6 29 0x686b9bab8926466745022301 :=
  shadow 0x686b9bab8926466745022301 false true 0x201 0x9059799a78355634 0xbc897a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end3053 : Excludes 13 6 29 0x369bab8926466745022301 :=
  shadow 0x369bab8926466745022301 false true 0x141545132301 0x798967 0xbc9c8a7c6a5c34251a0c false [0]
    f29 (by decide +kernel)

theorem end3054 (h : Pending) : Excludes 13 6 29 0x8c6c6b9bab8926466745022301 :=
  shadow 0x8c6c6b9bab8926466745022301 true false 0x9bab89466745022301 0x6b26 0 true [12]
    h.p103 (by decide +kernel)

theorem end3055 (h : Pending) : Excludes 13 6 29 0x6c9bab8926466745022301 :=
  shadow 0x6c9bab8926466745022301 false true 0x611545132301 0x8a9a78 0xbcac9c8c7c6b5c34251b0c false [0]
    h.p27 (by decide +kernel)

theorem end3059 : Excludes 13 6 29 0x259bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x259bab892604466745022301 0x9bab892604466745022301 0 (0x25,6,6,false,[]) (by decide +kernel)

theorem end3060 : Excludes 13 6 29 0x256b9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x256b9bab892604466745022301 0x6b9bab892604466745022301 0 (0x25,6,6,false,[]) (by decide +kernel)

theorem end3061 (h : Pending) : Excludes 13 6 29 0x6a9bab892604466745022301 :=
  shadow 0x6a9bab892604466745022301 false true 0x17671545132301 0x9689 0xbc7c675c34251a0c false []
    h.p52 (by decide +kernel)

theorem end3062 (h : Pending) : Excludes 13 6 29 0x6a6b9bab892604466745022301 :=
  shadow 0x6a6b9bab892604466745022301 false true 0x37576745132301 0x5a9a8915 0xbcac7c6c574737271707 false [6]
    h.p53 (by decide +kernel)

theorem end3063 : Excludes 13 6 29 0x369bab892604466745022301 :=
  shadow 0x369bab892604466745022301 false true 0x141545132301 0x798967 0xbc9c8a7c6a5c34251a0c false []
    f29 (by decide +kernel)

theorem end3064 : Excludes 13 6 29 0x349bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x349bab892604466745022301 0x9bab892604466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end3065 : Excludes 13 6 29 0x346b9bab892604466745022301 :=
  early ThreeLayers.validThirteen 0x346b9bab892604466745022301 0x6b9bab892604466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end3066 (h : Pending) : Excludes 13 6 29 0x8c6c6b9bab892604466745022301 :=
  shadow 0x8c6c6b9bab892604466745022301 true false 0x9bab89466745022301 0x6b2604 0 true [12]
    h.p103 (by decide +kernel)

theorem end3067 (h : Pending) : Excludes 13 6 29 0x6c9bab892604466745022301 :=
  shadow 0x6c9bab892604466745022301 false true 0x611545132301 0x8a9a78 0xbcac9c8c7c6b5c34251b0c false []
    h.p27 (by decide +kernel)

theorem end3072 (h : Pending) : Excludes 13 6 29 0x1c6c6b9bab892604466745022301 :=
  shadow 0x1c6c6b9bab892604466745022301 true false 0x9bab89466745022301 0x6b2604 0 true [12]
    h.p103 (by decide +kernel)

theorem end3073 : Excludes 13 6 29 0x7b4c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end3074 : Excludes 13 6 29 0x274c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end3075 (h : Pending) : Excludes 13 6 29 0x5bab8946672445022301 :=
  shadow 0x5bab8946672445022301 false true 0x6376735452301 0x89 0xbc7a6c564c34271205 false [4]
    h.p48 (by decide +kernel)

theorem end3076 (h : Pending) : Excludes 13 6 29 0x6bab8926466745022301 :=
  shadow 0x6bab8926466745022301 false true 0x3376735452301 0x89 0xbc574536271a0c false [0]
    h.p47 (by decide +kernel)

theorem end3077 (h : Pending) : Excludes 13 6 29 0x6bab892604466745022301 :=
  shadow 0x6bab892604466745022301 false true 0x3376735452301 0x89 0xbc574536271a0c false []
    h.p47 (by decide +kernel)

theorem end3078 : Excludes 13 6 29 0x2b363a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b363a8a8c6a166aacbc9a68785614132301 0x363a8a8c6a166aacbc9a68785614132301 0 (0x2b,16,16,false,[]) (by decide +kernel)

theorem end3079 (h : Pending) : Excludes 13 6 29 0x2c599bab89576745022301 :=
  shadow 0x2c599bab89576745022301 false false 0x201 0x488a9a78465634 0xab9b8b7b6b5b4b3b2c1b0c false [0]
    h.p0 (by decide +kernel)

theorem end3080 (h : Pending) : Excludes 13 6 29 0x688b8a9a78462445022301 :=
  shadow 0x688b8a9a78462445022301 false true 0x611545132301 0x8a9a78 0xbc8c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end3081 (h : Pending) : Excludes 13 6 29 0x688b6a8a9a78462445022301 :=
  shadow 0x688b6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc8c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end3082 (h : Pending) : Excludes 13 6 29 0x486889672445022301 :=
  shadow 0x486889672445022301 false true 0x17671545132301 0 0xbcac9c786c574735251303 false [6]
    h.p52 (by decide +kernel)

theorem end3083 : Excludes 13 6 29 0x4bab477989672445022301 :=
  shadow 0x4bab477989672445022301 false true 0x588925576745022301 0 0xbcac9c6a564834271a0c false [0]
    f98 (by decide +kernel)

theorem end3084 (h : Pending) : Excludes 13 6 29 0x477bab7989672445022301 :=
  shadow 0x477bab7989672445022301 true false 0x477989672445022301 0 0xbc9c8a6a true [9]
    h.p94 (by decide +kernel)

theorem end3085 : Excludes 13 6 29 0x486b6a8a9a78462445022301 :=
  shadow 0x486b6a8a9a78462445022301 false true 0x2858576745022301 0x5950 0xbcac9a8a7a564834271a0c false [0]
    f77 (by decide +kernel)

theorem end3086 (h : Pending) : Excludes 13 6 29 0x499bab8947672445022301 :=
  shadow 0x499bab8947672445022301 true false 0x477989672445022301 0 0xbc9c8a7c6a true [7]
    h.p94 (by decide +kernel)

theorem end3087 : Excludes 13 6 29 0x488a9a78462445022301 :=
  shadow 0x488a9a78462445022301 false true 0x2858576745022301 0 0xbcac897956483427190c false [0]
    f77 (by decide +kernel)

theorem end3088 (h : Pending) : Excludes 13 6 29 0x477a7989672445022301 :=
  shadow 0x477a7989672445022301 false true 0x4668785624022301 0 0xbcac9c89796957463528190c false [0]
    h.p75 (by decide +kernel)

theorem end3089 : Excludes 13 6 29 0x486a8a9a78462445022301 :=
  shadow 0x486a8a9a78462445022301 false true 0x2858576745022301 0x50 0xbcac897956483427190c false [0]
    f77 (by decide +kernel)

theorem end3090 : Excludes 13 6 29 0x7b4a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b4a6a6c3a36166aacbc9a3868785614132301 0x4a6a6c3a36166aacbc9a3868785614132301 0 (0x7b,0,1,false,[0]) (by decide +kernel)

theorem end3092 (h : Pending) : Excludes 13 6 29 0x5b4a6a36166a3cacbc9a3868785614132301 :=
  shadow 0x5b4a6a36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x8a5a35155a3bab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end3093 (h : Pending) : Excludes 13 6 29 0x9b4a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x9b4a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x8b5b5a35155bba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end3094 : Excludes 13 6 29 0x274a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274a6a6c3a36166aacbc9a3868785614132301 0x4a6a6c3a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end3095 : Excludes 13 6 29 0x2b4a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4a6a6c3a36166aacbc9a3868785614132301 0x4a6a6c3a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end3096 : Excludes 13 6 29 0x2b4a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4a6a36166a3cacbc9a3868785614132301 0x4a6a36166a3cacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end3097 (h : Pending) : Excludes 13 6 29 0x2cbc9a0558576745022301 :=
  shadow 0x2cbc9a0558576745022301 false true 0x32301 0x9a58576745 0x231b0c false []
    h.p1 (by decide +kernel)

theorem end3098 (h : Pending) : Excludes 13 6 29 0x695c5b9bab8925576745022301 :=
  shadow 0x695c5b9bab8925576745022301 false true 0x201 0x2b2a8a9a7852355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end3099 (h : Pending) : Excludes 13 6 29 0x29ab5889576745022301 :=
  shadow 0x29ab5889576745022301 false true 0x32301 0x8951576745 0xbc9c8a231a0c false [0]
    h.p1 (by decide +kernel)

theorem end3100 (h : Pending) : Excludes 13 6 29 0x588b8a9a78462445022301 :=
  shadow 0x588b8a9a78462445022301 false true 0x611545132301 0x8a9a78 0xbc8c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end3101 (h : Pending) : Excludes 13 6 29 0x699bab8925576745022301 :=
  shadow 0x699bab8925576745022301 false true 0x201 0x8a9a7852355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end3102 (h : Pending) : Excludes 13 6 29 0x588b6a8a9a78462445022301 :=
  shadow 0x588b6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc8c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end3103 (h : Pending) : Excludes 13 6 29 0x9c6c6b9bab8926466745022301 :=
  shadow 0x9c6c6b9bab8926466745022301 true false 0x9bab89466745022301 0x6b26 0 true [12]
    h.p103 (by decide +kernel)

theorem end3104 (h : Pending) : Excludes 13 6 29 0x5c8946672445022301 :=
  shadow 0x5c8946672445022301 false true 0x201 0x7815563134 0x89796959493423190c false [0]
    h.p0 (by decide +kernel)

theorem end3105 : Excludes 13 6 29 0x69299bab89466745022301 :=
  shadow 0x69299bab89466745022301 false false 0x588925576745022301 0 0xbc9c8c796a5a4c false [4]
    f98 (by decide +kernel)

theorem end3106 (h : Pending) : Excludes 13 6 29 0x699bab8926466745022301 :=
  shadow 0x699bab8926466745022301 false false 0x477989672445022301 0 0xbcac9a8c7a6c5a4c351a0c false [0]
    h.p92 (by decide +kernel)

theorem end3107 (h : Pending) : Excludes 13 6 29 0x696b9bab8926466745022301 :=
  shadow 0x696b9bab8926466745022301 false false 0x47497989672445022301 0 0xbcac9a8c7a6c5a4c351a0c false [0]
    h.p123 (by decide +kernel)

theorem end3108 (h : Pending) : Excludes 13 6 29 0x6c8926466745022301 :=
  shadow 0x6c8926466745022301 false true 0x611545132301 0x78 0x9c8c7c695c3425190c false [0]
    h.p27 (by decide +kernel)

theorem end3110 (h : Pending) : Excludes 13 6 29 0x9c8926466745022301 :=
  shadow 0x9c8926466745022301 false true 0x201 0x3757785634 0x89786756453423190c false [0]
    h.p0 (by decide +kernel)

theorem end3112 : Excludes 13 6 29 0x368926466745022301 :=
  shadow 0x368926466745022301 false true 0x141545132301 0x67 0xbcac9c7c685c3425180c false [0]
    f29 (by decide +kernel)

theorem end3113 : Excludes 13 6 29 0x25892604466745022301 :=
  early ThreeLayers.validThirteen 0x25892604466745022301 0x892604466745022301 0 (0x25,6,6,false,[]) (by decide +kernel)

theorem end3114 (h : Pending) : Excludes 13 6 29 0x58088c6b6a8a9a78462445022301 :=
  shadow 0x58088c6b6a8a9a78462445022301 false false 0x465641132301 0x9a93597578 0xbcac9c897c694538271b0c false []
    h.p25 (by decide +kernel)

theorem end3115 (h : Pending) : Excludes 13 6 29 0x58088b6a8a9a78462445022301 :=
  shadow 0x58088b6a8a9a78462445022301 false false 0x465641132301 0x93597578 0xbcac9c897c694538271a0c false []
    h.p25 (by decide +kernel)

theorem end3116 (h : Pending) : Excludes 13 6 29 0x9c6c6b9bab892604466745022301 :=
  shadow 0x9c6c6b9bab892604466745022301 true false 0x9bab89466745022301 0x6b2604 0 true [12]
    h.p103 (by decide +kernel)

theorem end3117 : Excludes 13 6 29 0x34892604466745022301 :=
  early ThreeLayers.validThirteen 0x34892604466745022301 0x892604466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end3118 : Excludes 13 6 29 0x69299bab8904466745022301 :=
  shadow 0x69299bab8904466745022301 false false 0x588925576745022301 0 0xbc9c8c796a5a4c0c false []
    f98 (by decide +kernel)

theorem end3119 (h : Pending) : Excludes 13 6 29 0x699bab892604466745022301 :=
  shadow 0x699bab892604466745022301 false false 0x477989672445022301 0 0xbcac9a8c7a6c5a4c351a0c false []
    h.p92 (by decide +kernel)

theorem end3120 (h : Pending) : Excludes 13 6 29 0x696b9bab892604466745022301 :=
  shadow 0x696b9bab892604466745022301 false false 0x47497989672445022301 0 0xbcac9a8c7a6c5a4c351a0c false []
    h.p123 (by decide +kernel)

theorem end3121 (h : Pending) : Excludes 13 6 29 0x6c892604466745022301 :=
  shadow 0x6c892604466745022301 false true 0x611545132301 0x78 0x9c8c7c695c3425190c false []
    h.p27 (by decide +kernel)

theorem end3123 (h : Pending) : Excludes 13 6 29 0x9c892604466745022301 :=
  shadow 0x9c892604466745022301 false true 0x201 0x3757785634 0x89786756453423190c false []
    h.p0 (by decide +kernel)

theorem end3125 : Excludes 13 6 29 0x36892604466745022301 :=
  shadow 0x36892604466745022301 false true 0x141545132301 0x67 0xbcac9c7c685c3425180c false []
    f29 (by decide +kernel)

theorem end3127 (h : Pending) : Excludes 13 6 29 0x2bacbc9a58576745022301 :=
  shadow 0x2bacbc9a58576745022301 false true 0x201 0x8b8a9a78355634 0xac9a8b7a695847362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end3128 (h : Pending) : Excludes 13 6 29 0x5cbc077a7989672445022301 :=
  shadow 0x5cbc077a7989672445022301 true false 0x77a7989672445022301 0 0 true [12]
    h.p121 (by decide +kernel)

theorem end3129 : Excludes 13 6 29 0x5abc077a7989672445022301 :=
  shadow 0x5abc077a7989672445022301 false false 0x5414132301 0xab61688967 0xbcac8c48392c1706 false [2]
    f12 (by decide +kernel)

theorem end3130 : Excludes 13 6 29 0x5abc7a7989672445022301 :=
  shadow 0x5abc7a7989672445022301 false false 0x5414132301 0xab688967 0xbcac8c48392c1706 false [2]
    f12 (by decide +kernel)

theorem end3132 (h : Pending) : Excludes 13 6 29 0x58bc9a1778155614132301 :=
  shadow 0x58bc9a1778155614132301 true false 0x155614132301 0xab8917 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end3133 (h : Pending) : Excludes 13 6 29 0x566c6b9bab8946672445022301 :=
  shadow 0x566c6b9bab8946672445022301 false true 0x17671545132301 0x1b9bab89 0x675c4735251303 false [5]
    h.p52 (by decide +kernel)

theorem end3134 (h : Pending) : Excludes 13 6 29 0x2cab89576745022301 :=
  shadow 0x2cab89576745022301 false false 0x201 0x9a78465634 0xab9b8b7b6b5b4b3b2c1b0c false [0]
    h.p0 (by decide +kernel)

theorem end3135 (h : Pending) : Excludes 13 6 29 0x5c9bab8946672445022301 :=
  shadow 0x5c9bab8946672445022301 false true 0xab89376735452301 8 0xbcab9b8c675b47342c1205 false [2]
    h.p67 (by decide +kernel)

theorem end3136 (h : Pending) : Excludes 13 6 29 0x4c9bab8925576745022301 :=
  shadow 0x4c9bab8925576745022301 false false 0x201 0x8a9a7831165634 0xab9b8b7b6b5b4c34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end3137 (h : Pending) : Excludes 13 6 29 0x5c6b9bab8946672445022301 :=
  shadow 0x5c6b9bab8946672445022301 false true 0xab89376735452301 0x3808 0xbcab9b8c675b47342c1205 false [2]
    h.p67 (by decide +kernel)

theorem end3138 (h : Pending) : Excludes 13 6 29 0x58bc9a78462445022301 :=
  shadow 0x58bc9a78462445022301 false true 0x201 0xab8957355634 0xbcac9c8c7c675c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end3139 (h : Pending) : Excludes 13 6 29 0x5cbc9a78155614132301 :=
  shadow 0x5cbc9a78155614132301 true false 0x155614132301 0x9a78 0 true [12]
    h.p31 (by decide +kernel)

theorem end3140 (h : Pending) : Excludes 13 6 29 0x5cab7989672445022301 :=
  shadow 0x5cab7989672445022301 false true 0x201 0x9a6878563134 0xab9b8b7b6b5b4b34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end3141 (h : Pending) : Excludes 13 6 29 0x5c9a78155614132301 :=
  shadow 0x5c9a78155614132301 false false 0x4541132301 0x8967 0x9a8a7a6a5c4c1c false [1]
    h.p11 (by decide +kernel)

theorem end3142 (h : Pending) : Excludes 13 6 29 0x28ab055989576745022301 :=
  shadow 0x28ab055989576745022301 false false 0x6376735452301 0x89 0xbcac9a8c7a6c5a4c3a2c1a0c false []
    h.p48 (by decide +kernel)

theorem end3143 (h : Pending) : Excludes 13 6 29 0x26ab5989576745022301 :=
  shadow 0x26ab5989576745022301 false true 0x201 0x9a2878355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end3144 (h : Pending) : Excludes 13 6 29 0x57ab7989672445022301 :=
  shadow 0x57ab7989672445022301 false false 0x6376735452301 0x89 0xbcac9a8c6c5a463a2c1a0c false [0]
    h.p48 (by decide +kernel)

theorem end3145 (h : Pending) : Excludes 13 6 29 0x6cbc9a78462445022301 :=
  shadow 0x6cbc9a78462445022301 false true 0x66335452301 0x9a78 0x4535251b0c false [0]
    h.p24 (by decide +kernel)

theorem end3146 (h : Pending) : Excludes 13 6 29 0x676c6b9bab8946672445022301 :=
  shadow 0x676c6b9bab8946672445022301 false true 0x17671545132301 0x1b9bab89 0x7c6c574735251303 false [6]
    h.p52 (by decide +kernel)

theorem end3150 : Excludes 13 6 29 0x4cbc8a9a78462445022301 :=
  shadow 0x4cbc8a9a78462445022301 false true 0x455614132301 0x8a9a78 0x6b5c453c231b0c false [0]
    f26 (by decide +kernel)

theorem end3151 : Excludes 13 6 29 0x4c9bab8947672445022301 :=
  shadow 0x4c9bab8947672445022301 false true 0x360335452301 0x8a9a78 0xbcac9c8c7c6b564635251b0c false [0]
    f20 (by decide +kernel)

theorem end3153 : Excludes 13 6 29 0x4c6b6a8a9a78462445022301 :=
  shadow 0x4c6b6a8a9a78462445022301 false true 0x5414132301 0x1a19798967 0xab9b8b7b6b5c3c231b0c false [0]
    f12 (by decide +kernel)

theorem end3154 : Excludes 13 6 29 0x4cbc6a8a9a78462445022301 :=
  shadow 0x4cbc6a8a9a78462445022301 false true 0x455614132301 0x1a8a9a78 0x6b5c453c231b0c false [0]
    f26 (by decide +kernel)

theorem end3155 (h : Pending) : Excludes 13 6 29 0x5cbc9a1778155614132301 :=
  shadow 0x5cbc9a1778155614132301 true false 0x155614132301 0x9a1778 0 true [12]
    h.p31 (by decide +kernel)

theorem end3156 (h : Pending) : Excludes 13 6 29 0x166c6b9bab892604466745022301 :=
  shadow 0x166c6b9bab892604466745022301 false true 0x37576745132301 0x5b9bab8915 0x675c4c3c2c1c07 false [1]
    h.p53 (by decide +kernel)

theorem end3157 (h : Pending) : Excludes 13 6 29 0x1c9bab892604466745022301 :=
  shadow 0x1c9bab892604466745022301 false true 0xab89376735452301 8 0xac9c8b574536271b0c false []
    h.p67 (by decide +kernel)

theorem end3158 (h : Pending) : Excludes 13 6 29 0x1c6b9bab892604466745022301 :=
  shadow 0x1c6b9bab892604466745022301 false true 0xab89376735452301 0x3808 0xac9c8b574536271b0c false []
    h.p67 (by decide +kernel)

theorem end3160 (h : Pending) : Excludes 13 6 29 0x5a6c6b9bab8946672445022301 :=
  shadow 0x5a6c6b9bab8946672445022301 false true 0x32301 0x6a62928916674145 0xac4b35241b0c false [0]
    h.p1 (by decide +kernel)

theorem end3161 (h : Pending) : Excludes 13 6 29 0x26ab055989576745022301 :=
  shadow 0x26ab055989576745022301 false true 0x201 0x9a322878355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end3162 (h : Pending) : Excludes 13 6 29 0x7a6c6b9bab8946672445022301 :=
  shadow 0x7a6c6b9bab8946672445022301 false true 0x17671545132301 0x1b1a9a89 0xbcac7c67574735251303 false [7]
    h.p52 (by decide +kernel)

theorem end3163 (h : Pending) : Excludes 13 6 29 0x9c6b9bab8946672445022301 :=
  shadow 0x9c6b9bab8946672445022301 false false 0x7a7989672445022301 0x49 0xac9b8c7b6c5b4c3b2c1b0c false [0]
    h.p88 (by decide +kernel)

theorem end3164 : Excludes 13 6 29 0x4c8b6a8a9a78462445022301 :=
  shadow 0x4c8b6a8a9a78462445022301 false true 0x5414132301 0x7a19798967 0xab9b8b7b6b5c3c231b0c false [0]
    f12 (by decide +kernel)

theorem end3165 (h : Pending) : Excludes 13 6 29 0x59bc8a9a78462445022301 :=
  shadow 0x59bc8a9a78462445022301 false true 0x611545132301 0xab8978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end3166 (h : Pending) : Excludes 13 6 29 0x59bc6a8a9a78462445022301 :=
  shadow 0x59bc6a8a9a78462445022301 false true 0x611545132301 0xab698978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end3167 (h : Pending) : Excludes 13 6 29 0x9cbc8a9a78462445022301 :=
  shadow 0x9cbc8a9a78462445022301 false true 0x611545132301 0xab8978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end3168 (h : Pending) : Excludes 13 6 29 0x9cbc6a8a9a78462445022301 :=
  shadow 0x9cbc6a8a9a78462445022301 false true 0x611545132301 0xab698978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end3169 (h : Pending) : Excludes 13 6 29 0x3a6c6b9bab892604466745022301 :=
  shadow 0x3a6c6b9bab892604466745022301 false true 0x32301 0x6a62928916466745 0xac2b1b0c false []
    h.p1 (by decide +kernel)

theorem end3170 (h : Pending) : Excludes 13 6 29 0x69bc16699a68785614132301 :=
  shadow 0x69bc16699a68785614132301 false false 0x4668785641132301 0x9a 0xbcab9c6c4c1c false []
    h.p68 (by decide +kernel)

theorem end3171 (h : Pending) : Excludes 13 6 29 0x5a9bab8946672445022301 :=
  shadow 0x5a9bab8946672445022301 false true 0x17671545132301 0x9a89 0xbcac7c6c5c4735251303 false [5]
    h.p52 (by decide +kernel)

theorem end3172 (h : Pending) : Excludes 13 6 29 0x5a6b9bab8946672445022301 :=
  shadow 0x5a6b9bab8946672445022301 false true 0x17671545132301 0x1a9a89 0xbcac7c6c5c4735251303 false [5]
    h.p52 (by decide +kernel)

theorem end3173 (h : Pending) : Excludes 13 6 29 0x5aab7989672445022301 :=
  shadow 0x5aab7989672445022301 false true 0x32301 0x7989674145 0xbcac4a35241a0c false [0]
    h.p1 (by decide +kernel)

theorem end3174 (h : Pending) : Excludes 13 6 29 0x26acbc9a58576745022301 :=
  shadow 0x26acbc9a58576745022301 false true 0x32301 0x9bab89466745 0xbcac9c8c5745372c1504 false [2]
    h.p1 (by decide +kernel)

theorem end3175 (h : Pending) : Excludes 13 6 29 0x26acbc9a0558576745022301 :=
  shadow 0x26acbc9a0558576745022301 false true 0x32301 0x9bab8943466745 0xbcac9c8c5745372c1504 false [2]
    h.p1 (by decide +kernel)

theorem end3176 (h : Pending) : Excludes 13 6 29 0x5c9a1778155614132301 :=
  shadow 0x5c9a1778155614132301 false false 0x4541132301 0x8967 0x9a8a7a6a5c4c1c false []
    h.p11 (by decide +kernel)

theorem end3177 (h : Pending) : Excludes 13 6 29 0x36bc8a9a78462445022301 :=
  shadow 0x36bc8a9a78462445022301 true false 0x2445131201 0xab798967 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end3178 (h : Pending) : Excludes 13 6 29 0x7a9bab8946672445022301 :=
  shadow 0x7a9bab8946672445022301 false true 0x17671545132301 0x9a89 0xbcac7c67574735251303 false [7]
    h.p52 (by decide +kernel)

theorem end3179 (h : Pending) : Excludes 13 6 29 0x6a9bab8946672445022301 :=
  shadow 0x6a9bab8946672445022301 false true 0x17671545132301 0x9689 0xbc7c675c453c231a0c false [0]
    h.p52 (by decide +kernel)

theorem end3180 (h : Pending) : Excludes 13 6 29 0x6a6b9bab8946672445022301 :=
  shadow 0x6a6b9bab8946672445022301 false true 0x17671545132301 0x1a9a89 0xbcac7c6c574735251303 false [6]
    h.p52 (by decide +kernel)

theorem end3181 (h : Pending) : Excludes 13 6 29 0x169bab8946672445022301 :=
  shadow 0x169bab8946672445022301 false true 0x611545132301 0x8a9a78 0xbcac9c8c7c5c453c230c false [0]
    h.p27 (by decide +kernel)

theorem end3182 (h : Pending) : Excludes 13 6 29 0x7a6b9bab8946672445022301 :=
  shadow 0x7a6b9bab8946672445022301 false true 0x17671545132301 0x1a9a89 0xbcac7c67574735251303 false [7]
    h.p52 (by decide +kernel)

theorem end3183 (h : Pending) : Excludes 13 6 29 0x8c6c6b9bab8946672445022301 :=
  shadow 0x8c6c6b9bab8946672445022301 true false 0x9bab8946672445022301 0x6b 0 true [12]
    h.p128 (by decide +kernel)

theorem end3184 (h : Pending) : Excludes 13 6 29 0x6c9bab8946672445022301 :=
  shadow 0x6c9bab8946672445022301 false true 0x611545132301 0x8a9a78 0xbcac9c8c7c6b5c453c231b0c false [0]
    h.p27 (by decide +kernel)

theorem end3187 : Excludes 13 6 29 0x4c8a9a78462445022301 :=
  shadow 0x4c8a9a78462445022301 false true 0x5414132301 0x798967 0x9a8a7a6a5c3c231a0c false [0]
    f12 (by decide +kernel)

theorem end3188 : Excludes 13 6 29 0x4c6a8a9a78462445022301 :=
  shadow 0x4c6a8a9a78462445022301 false true 0x5414132301 0x19798967 0x9a8a7a6a5c3c231a0c false [0]
    f12 (by decide +kernel)

theorem end3189 (h : Pending) : Excludes 13 6 29 0x3a9bab892604466745022301 :=
  shadow 0x3a9bab892604466745022301 false true 0x32301 0x928916466745 0xbcac2a1a0c false []
    h.p1 (by decide +kernel)

theorem end3190 : Excludes 13 6 29 0x569bab892604466745022301 :=
  shadow 0x569bab892604466745022301 false true 0x141545132301 0x798967 0xbcac9a8c7a6c4535251c0c false []
    f29 (by decide +kernel)

theorem end3191 (h : Pending) : Excludes 13 6 29 0x3a6b9bab892604466745022301 :=
  shadow 0x3a6b9bab892604466745022301 false true 0x32301 0x62928916466745 0xbcac2a1a0c false []
    h.p1 (by decide +kernel)

theorem end3192 (h : Pending) : Excludes 13 6 29 0x5c6c6b9bab892604466745022301 :=
  shadow 0x5c6c6b9bab892604466745022301 true false 0x9bab89466745022301 0x6b2604 0 true [12]
    h.p103 (by decide +kernel)

theorem end3193 (h : Pending) : Excludes 13 6 29 0x58ab7989672445022301 :=
  shadow 0x58ab7989672445022301 false true 0x32301 0x8972674145 0xbcac9a8c4a35241a0c false [0]
    h.p1 (by decide +kernel)

theorem end3194 (h : Pending) : Excludes 13 6 29 0x69bc8a9a78462445022301 :=
  shadow 0x69bc8a9a78462445022301 false true 0x465641132301 0x9a8578 0xac9b5c4b3c231b0c false [0]
    h.p25 (by decide +kernel)

theorem end3195 (h : Pending) : Excludes 13 6 29 0x69bc6a8a9a78462445022301 :=
  shadow 0x69bc6a8a9a78462445022301 false true 0x611545132301 0xab698978 0xbcac9c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end3196 (h : Pending) : Excludes 13 6 29 0x7bab8946672445022301 :=
  shadow 0x7bab8946672445022301 false true 0x6376735452301 0x89 0xbc67574735251a0c false [0]
    h.p48 (by decide +kernel)

theorem end3197 (h : Pending) : Excludes 13 6 29 0x6bab8946672445022301 :=
  shadow 0x6bab8946672445022301 false true 0x3376735452301 0x89 0xbc67574735251a0c false [0]
    h.p47 (by decide +kernel)

theorem end3198 (h : Pending) : Excludes 13 6 29 0x3bab892604466745022301 :=
  shadow 0x3bab892604466745022301 false true 0x6376735452301 0x89 0xbc574536271a0c false []
    h.p48 (by decide +kernel)

theorem end3199 : Excludes 13 6 29 0x674c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x674c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end3200 (h : Pending) : Excludes 13 6 29 0x359bab8904466745022301 :=
  shadow 0x359bab8904466745022301 false true 0x201 0x8a9a78155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end3201 (h : Pending) : Excludes 13 6 29 0x58ab477989672445022301 :=
  shadow 0x58ab477989672445022301 false true 0x32301 0x891772674145 0xbcac9a8c4a35241a0c false [0]
    h.p1 (by decide +kernel)

theorem end3202 (h : Pending) : Excludes 13 6 29 0x568c6b6a8a9a78462445022301 :=
  shadow 0x568c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0xb94b 0xac9c8c7c6c5c false [5]
    h.p88 (by decide +kernel)

theorem end3204 (h : Pending) : Excludes 13 6 29 0x598c6b6a8a9a78462445022301 :=
  shadow 0x598c6b6a8a9a78462445022301 false true 0x611545132301 0x8b6a698978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end3205 (h : Pending) : Excludes 13 6 29 0x598b8a9a78462445022301 :=
  shadow 0x598b8a9a78462445022301 false true 0x611545132301 0x8a8978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end3207 (h : Pending) : Excludes 13 6 29 0x56ab8947672445022301 :=
  shadow 0x56ab8947672445022301 false true 0x611545132301 0x9a78 0xbcac9c8c7c6c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end3208 (h : Pending) : Excludes 13 6 29 0x5cab477989672445022301 :=
  shadow 0x5cab477989672445022301 false true 0x201 0x9a166878563134 0xab9b8b7b6b5b4b34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end3209 : Excludes 13 6 29 0x45ab8925576745022301 :=
  early ThreeLayers.validThirteen 0x45ab8925576745022301 0xab8925576745022301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end3212 (h : Pending) : Excludes 13 6 29 0x4bab8925576745022301 :=
  shadow 0x4bab8925576745022301 false true 0x32301 0x8942276745 0xbc4535241a0c false [0]
    h.p1 (by decide +kernel)

theorem end3213 (h : Pending) : Excludes 13 6 29 0x2c9a58576745022301 :=
  shadow 0x2c9a58576745022301 false false 0x201 0x8947465634 0x9a8a7a6a5a4a3a2c1a0c false [0]
    h.p0 (by decide +kernel)

theorem end3216 (h : Pending) : Excludes 13 6 29 0x78ab188916671545132301 :=
  shadow 0x78ab188916671545132301 true false 0x161335452301 0x9a1778 0xbcac9c8c352402 true [8]
    h.p19 (by decide +kernel)

theorem end3217 (h : Pending) : Excludes 13 6 29 0x2c9a0558576745022301 :=
  shadow 0x2c9a0558576745022301 false false 0x201 0x8947465634 0x9a8a7a6a5a4a3a2c1a0c false []
    h.p0 (by decide +kernel)

theorem end3218 (h : Pending) : Excludes 13 6 29 0x5c8b8a9a78462445022301 :=
  shadow 0x5c8b8a9a78462445022301 false true 0x201 0x7a798967153134 0xab9b8b7b6b5b4b34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end3219 (h : Pending) : Excludes 13 6 29 0x9c9bab8925576745022301 :=
  shadow 0x9c9bab8925576745022301 false false 0x699a68785641132301 0 0xbcac8c786759453a261b0c false [0]
    h.p82 (by decide +kernel)

theorem end3220 (h : Pending) : Excludes 13 6 29 0x5cab8947672445022301 :=
  shadow 0x5cab8947672445022301 false true 0xab89670335452301 0 0xac9c8b7b6c5b342c1205 false [2]
    h.p65 (by decide +kernel)

theorem end3221 (h : Pending) : Excludes 13 6 29 0x58bc8a9a78462445022301 :=
  shadow 0x58bc8a9a78462445022301 false false 0x6376735452301 0x9a68 0xbcab9c8c7c685b463b2c1b0c false [0]
    h.p48 (by decide +kernel)

theorem end3222 (h : Pending) : Excludes 13 6 29 0x599bab8946672445022301 :=
  shadow 0x599bab8946672445022301 false false 0x7a7989672445022301 0 0xbcac9a8c6c574c2c false [2]
    h.p88 (by decide +kernel)

theorem end3223 (h : Pending) : Excludes 13 6 29 0x58bc6a8a9a78462445022301 :=
  shadow 0x58bc6a8a9a78462445022301 false false 0x6376735452301 0x9a8568 0xbcab9c8c7c685b463b2c1b0c false [0]
    h.p48 (by decide +kernel)

theorem end3224 (h : Pending) : Excludes 13 6 29 0x596c6b9bab8946672445022301 :=
  shadow 0x596c6b9bab8946672445022301 false false 0x7a7989672445022301 0x4b49 0xbcac9a8c6c574c2c false [2]
    h.p88 (by decide +kernel)

theorem end3225 : Excludes 13 6 29 0x35ab8925576745022301 :=
  shadow 0x35ab8925576745022301 false false 0x360335452301 0x9a78 0xbcac9c8c7c6c564c2c0c false [0]
    f20 (by decide +kernel)

theorem end3226 : Excludes 13 6 29 0x5cab8925576745022301 :=
  shadow 0x5cab8925576745022301 false false 0x360335452301 0x9a78 0xab9b8b7b6c5b4c3b2c1b0c false [0]
    f20 (by decide +kernel)

theorem end3227 (h : Pending) : Excludes 13 6 29 0x5c9a78462445022301 :=
  shadow 0x5c9a78462445022301 false true 0x201 0x8967153134 0x9a8a7a6a5a4a34231a0c false [0]
    h.p0 (by decide +kernel)

theorem end3228 (h : Pending) : Excludes 13 6 29 0x2c896745022301 :=
  shadow 0x2c896745022301 false false 0x201 0x785634 0x8979695949392c190c false [0]
    h.p0 (by decide +kernel)

theorem end3230 (h : Pending) : Excludes 13 6 29 0x4c8925576745022301 :=
  shadow 0x4c8925576745022301 false false 0x201 0x7831165634 0x897969594c3423190c false [0]
    h.p0 (by decide +kernel)

theorem end3231 (h : Pending) : Excludes 13 6 29 0x8bab8925576745022301 :=
  shadow 0x8bab8925576745022301 false true 0x32301 0x4779896745 0xbc897968574635241a0c false [0]
    h.p1 (by decide +kernel)

theorem end3232 (h : Pending) : Excludes 13 6 29 0x9cab8925576745022301 :=
  shadow 0x9cab8925576745022301 false true 0x201 0x9a3668785634 0xab9b8b7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end3233 (h : Pending) : Excludes 13 6 29 0x5889672445022301 :=
  shadow 0x5889672445022301 false true 0x32301 0x674145 0xbcac9c8c483524180c false [0]
    h.p1 (by decide +kernel)

theorem end3234 : Excludes 13 6 29 0x2bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x2bab8925576745022301 0xab8925576745022301 0 (0x2b,0,2,false,[0,2]) (by decide +kernel)

theorem end3235 : Excludes 13 6 29 0x4abc077a7989672445022301 :=
  shadow 0x4abc077a7989672445022301 false false 0x2858576745022301 0x9a 0xac9b8c7b6c5b4c3b2c1b0c false []
    f77 (by decide +kernel)

theorem end3236 (h : Pending) : Excludes 13 6 29 0x4cbc077a7989672445022301 :=
  shadow 0x4cbc077a7989672445022301 true false 0x77a7989672445022301 0 0 true [12]
    h.p121 (by decide +kernel)

theorem end3237 (h : Pending) : Excludes 13 6 29 0x7b088c6b6a8a9a78462445022301 :=
  shadow 0x7b088c6b6a8a9a78462445022301 true false 0x77a7989672445022301 0xb94b 0xbcab9b8b7b6b true [11]
    h.p121 (by decide +kernel)

theorem end3238 (h : Pending) : Excludes 13 6 29 0x8b088c6b6a8a9a78462445022301 :=
  shadow 0x8b088c6b6a8a9a78462445022301 true false 0x77a7989672445022301 0xb94b 0xbcab9b8b7b6b true [11]
    h.p121 (by decide +kernel)

theorem end3239 (h : Pending) : Excludes 13 6 29 0x67088b8a9a78462445022301 :=
  shadow 0x67088b8a9a78462445022301 true false 0x77a7989672445022301 0 0xbcac9c8c7c true [7]
    h.p121 (by decide +kernel)

theorem end3240 (h : Pending) : Excludes 13 6 29 0x69088b6a8a9a78462445022301 :=
  shadow 0x69088b6a8a9a78462445022301 false true 0x611545132301 0x388a698978 0xbcac9c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end3241 (h : Pending) : Excludes 13 6 29 0x16088b8a9a78462445022301 :=
  shadow 0x16088b8a9a78462445022301 true false 0x77a7989672445022301 0 0xbcac9c8c7c6c true [6]
    h.p121 (by decide +kernel)

theorem end3242 (h : Pending) : Excludes 13 6 29 0x6c088b8a9a78462445022301 :=
  shadow 0x6c088b8a9a78462445022301 true false 0x77a7989672445022301 0 0xab9b8b7b6b true [12]
    h.p121 (by decide +kernel)

theorem end3243 (h : Pending) : Excludes 13 6 29 0x68088b8a9a78462445022301 :=
  shadow 0x68088b8a9a78462445022301 true false 0x77a7989672445022301 0 0xbcac9c8c67 true [8]
    h.p121 (by decide +kernel)

theorem end3244 (h : Pending) : Excludes 13 6 29 0x68088b6a8a9a78462445022301 :=
  shadow 0x68088b6a8a9a78462445022301 false false 0x46694868785624022301 0 0xbcac9a8c7a6c5a4c3a2c1a0c false []
    h.p119 (by decide +kernel)

theorem end3245 : Excludes 13 6 29 0x7c088c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x7c088c6b6a8a9a78462445022301 0x88c6b6a8a9a78462445022301 0 (0x7c,25,25,false,[]) (by decide +kernel)

theorem end3248 (h : Pending) : Excludes 13 6 29 0x5c7bab7989672445022301 :=
  shadow 0x5c7bab7989672445022301 false false 0xab89376735452301 8 0xbcac9a796c5a48392c false [2]
    h.p67 (by decide +kernel)

theorem end3249 (h : Pending) : Excludes 13 6 29 0x2cab5989576745022301 :=
  shadow 0x2cab5989576745022301 false false 0x201 0x9a4878465634 0xab9b8b7b6b5b4b3b2c1b0c false [0]
    h.p0 (by decide +kernel)

theorem end3250 : Excludes 13 6 29 0x7b088b8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x7b088b8a9a78462445022301 0x88b8a9a78462445022301 0 (0x7b,25,25,true,[10]) (by decide +kernel)

theorem end3251 (h : Pending) : Excludes 13 6 29 0x6c088c6b6a8a9a78462445022301 :=
  shadow 0x6c088c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x7b94b 0xac9c8c7c6c false [6]
    h.p88 (by decide +kernel)

theorem end3255 : Excludes 13 6 29 0x7b088b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x7b088b6a8a9a78462445022301 0x88b6a8a9a78462445022301 0 (0x7b,25,25,false,[]) (by decide +kernel)

theorem end3256 (h : Pending) : Excludes 13 6 29 0x46077bab7989672445022301 :=
  shadow 0x46077bab7989672445022301 false true 0x6376735452301 0x6989 0xbc9c8a67574735251a0c false []
    h.p48 (by decide +kernel)

theorem end3257 (h : Pending) : Excludes 13 6 29 0x4a077bab7989672445022301 :=
  shadow 0x4a077bab7989672445022301 false false 0x7a7989672445022301 7 0xbcac4c false [4]
    h.p88 (by decide +kernel)

theorem end3258 (h : Pending) : Excludes 13 6 29 0x4c077bab7989672445022301 :=
  shadow 0x4c077bab7989672445022301 false true 0x7a7989672445022301 0 0xbcab9c8b7a6b584a36291b0c false []
    h.p88 (by decide +kernel)

theorem end3259 (h : Pending) : Excludes 13 6 29 0x47077bab7989672445022301 :=
  shadow 0x47077bab7989672445022301 false true 0x47497989672445022301 0 0xbc5a47382c1609 false [2]
    h.p123 (by decide +kernel)

theorem end3260 : Excludes 13 6 29 0xbc088b8a9a78462445022301 :=
  shadow 0xbc088b8a9a78462445022301 false false 0x5414132301 0x8a688967 0xbcac9a8b7c6a594837261b0c false []
    f12 (by decide +kernel)

theorem end3261 (h : Pending) : Excludes 13 6 29 0x4b088b8a9a78462445022301 :=
  shadow 0x4b088b8a9a78462445022301 false false 0x7a7989672445022301 7 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end3262 (h : Pending) : Excludes 13 6 29 0x4c088c6b6a8a9a78462445022301 :=
  shadow 0x4c088c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x74b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end3265 (h : Pending) : Excludes 13 6 29 0x46077a7989672445022301 :=
  shadow 0x46077a7989672445022301 false true 0x6376735452301 0x68 0xbcac9c896757473525190c false []
    h.p48 (by decide +kernel)

theorem end3266 : Excludes 13 6 29 0xbc088b6a8a9a78462445022301 :=
  shadow 0xbc088b6a8a9a78462445022301 false false 0x5414132301 0xa38a688967 0xbcac9a8b7c6a594837261b0c false []
    f12 (by decide +kernel)

theorem end3267 (h : Pending) : Excludes 13 6 29 0x47077a7989672445022301 :=
  shadow 0x47077a7989672445022301 false true 0x464868785624022301 0 0xbcac8979695946372c1508 false [2]
    h.p87 (by decide +kernel)

theorem end3268 (h : Pending) : Excludes 13 6 29 0x4b088b6a8a9a78462445022301 :=
  shadow 0x4b088b6a8a9a78462445022301 false false 0x7a7989672445022301 0x749 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end3270 (h : Pending) : Excludes 13 6 29 0x5c077bab7989672445022301 :=
  shadow 0x5c077bab7989672445022301 false false 0xab89376735452301 0x308 0xbcac9a796c5a48392c false [2]
    h.p67 (by decide +kernel)

theorem end3271 (h : Pending) : Excludes 13 6 29 0x2cab055989576745022301 :=
  shadow 0x2cab055989576745022301 false false 0x201 0x9a4878465634 0xab9b8b7b6b5b4b3b2c1b0c false []
    h.p0 (by decide +kernel)

theorem end3272 (h : Pending) : Excludes 13 6 29 0x68ab188916671545132301 :=
  shadow 0x68ab188916671545132301 false false 0x3376735452301 0x89 0xbc9c8a7a574635241c02 false []
    h.p47 (by decide +kernel)

theorem end3273 (h : Pending) : Excludes 13 6 29 0x25ab5989576745022301 :=
  shadow 0x25ab5989576745022301 false false 0x3376735452301 0x89 0xbcac9a8c7a6c5a4c3a2c1a0c false [0]
    h.p47 (by decide +kernel)

theorem end3274 (h : Pending) : Excludes 13 6 29 0x587bab7989672445022301 :=
  shadow 0x587bab7989672445022301 false true 0x32301 0x798972674145 0xbcac9a8c4a35241a0c false [0]
    h.p1 (by decide +kernel)

theorem end3275 (h : Pending) : Excludes 13 6 29 0x5a7bab7989672445022301 :=
  shadow 0x5a7bab7989672445022301 false false 0x7a7989672445022301 0 0xbcac5c false [5]
    h.p88 (by decide +kernel)

theorem end3276 (h : Pending) : Excludes 13 6 29 0x58077bab7989672445022301 :=
  shadow 0x58077bab7989672445022301 false true 0x32301 0x798972674145 0xbcac9a8c4a35241a0c false []
    h.p1 (by decide +kernel)

theorem end3277 (h : Pending) : Excludes 13 6 29 0x5a077bab7989672445022301 :=
  shadow 0x5a077bab7989672445022301 false false 0x7a7989672445022301 7 0xbcac5c false [5]
    h.p88 (by decide +kernel)

theorem end3278 : Excludes 13 6 29 0x234a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x234a6a36166a3cacbc9a3868785614132301 0x4a6a36166a3cacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end3279 (h : Pending) : Excludes 13 6 29 0x587a7989672445022301 :=
  shadow 0x587a7989672445022301 false true 0x32301 0x7872674145 0xbcac8c493524190c false [0]
    h.p1 (by decide +kernel)

theorem end3280 (h : Pending) : Excludes 13 6 29 0x57077bab7989672445022301 :=
  shadow 0x57077bab7989672445022301 false false 0x17671545132301 0x8689 0xbcac6c5a4639281a0c false []
    h.p52 (by decide +kernel)

theorem end3281 (h : Pending) : Excludes 13 6 29 0x577bab7989672445022301 :=
  shadow 0x577bab7989672445022301 false false 0x17671545132301 0x8689 0xbcac6c5a4639281a0c false [0]
    h.p52 (by decide +kernel)

theorem end3282 (h : Pending) : Excludes 13 6 29 0x5c7a7989672445022301 :=
  shadow 0x5c7a7989672445022301 false true 0x201 0x696878563134 0x9a8a7a6a5a4a34231a0c false [0]
    h.p0 (by decide +kernel)

theorem end3283 (h : Pending) : Excludes 13 6 29 0x28599bab89576745022301 :=
  shadow 0x28599bab89576745022301 false true 0x201 0x828a9a78355634 0xbc9c7a695847362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end3284 (h : Pending) : Excludes 13 6 29 0x577a7989672445022301 :=
  shadow 0x577a7989672445022301 false false 0x4541132301 0x688967 0xbcac8c785848392c1706 false [2]
    h.p11 (by decide +kernel)

theorem end3285 (h : Pending) : Excludes 13 6 29 0x269a58576745022301 :=
  shadow 0x269a58576745022301 false true 0x32301 0x89466745 0xbcac9c8c5745372c1504 false [2]
    h.p1 (by decide +kernel)

theorem end3286 (h : Pending) : Excludes 13 6 29 0x5c89672445022301 :=
  shadow 0x5c89672445022301 false true 0x201 0x78563134 0x89796959493423190c false [0]
    h.p0 (by decide +kernel)

theorem end3287 (h : Pending) : Excludes 13 6 29 0x2c05599bab89576745022301 :=
  shadow 0x2c05599bab89576745022301 false false 0x201 0x488a9a78465634 0xab9b8b7b6b5b4b3b2c1b0c false []
    h.p0 (by decide +kernel)

theorem end3288 (h : Pending) : Excludes 13 6 29 0x58077a7989672445022301 :=
  shadow 0x58077a7989672445022301 false true 0x32301 0x7872674145 0xbcac8c493524190c false []
    h.p1 (by decide +kernel)

theorem end3289 (h : Pending) : Excludes 13 6 29 0x5c077a7989672445022301 :=
  shadow 0x5c077a7989672445022301 false true 0x201 0x696878563134 0x9a8a7a6a5a4a34231a0c false []
    h.p0 (by decide +kernel)

theorem end3290 (h : Pending) : Excludes 13 6 29 0x2805599bab89576745022301 :=
  shadow 0x2805599bab89576745022301 false true 0x201 0x38828a9a78355634 0xbc9c7a695847362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end3291 (h : Pending) : Excludes 13 6 29 0x57077a7989672445022301 :=
  shadow 0x57077a7989672445022301 false false 0x465641132301 0x7578 0xbcac9c8c7c6c453827190c false []
    h.p25 (by decide +kernel)

theorem end3292 (h : Pending) : Excludes 13 6 29 0x269a0558576745022301 :=
  shadow 0x269a0558576745022301 false true 0x32301 0x8943466745 0xbcac9c8c5745372c1504 false [2]
    h.p1 (by decide +kernel)

theorem end3293 (h : Pending) : Excludes 13 6 29 0x358904466745022301 :=
  shadow 0x358904466745022301 false true 0x201 0x78155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end3294 (h : Pending) : Excludes 13 6 29 0x4cbc7a7989672445022301 :=
  shadow 0x4cbc7a7989672445022301 false false 0xa77989672545022301 0 0xbc7a5b4c3b2c1b0c false [0]
    h.p93 (by decide +kernel)

theorem end3295 (h : Pending) : Excludes 13 6 29 0x9cab8947672445022301 :=
  shadow 0x9cab8947672445022301 false true 0x201 0x9a5878355634 0xab9b8b7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end3296 (h : Pending) : Excludes 13 6 29 0x9b8c6b6a8a9a78462445022301 :=
  shadow 0x9b8c6b6a8a9a78462445022301 false true 0x611545132301 0x8b6a698978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end3297 (h : Pending) : Excludes 13 6 29 0x8b8c6b6a8a9a78462445022301 :=
  shadow 0x8b8c6b6a8a9a78462445022301 false true 0x611545132301 0x6b6a8a9a78 0x8c4535251303 false [8]
    h.p27 (by decide +kernel)

theorem end3298 : Excludes 13 6 29 0x4abc7a7989672445022301 :=
  shadow 0x4abc7a7989672445022301 false false 0x2858576745022301 0x9a 0xac9b8c7b6c5b4c3b2c1b0c false [0]
    f77 (by decide +kernel)

theorem end3299 (h : Pending) : Excludes 13 6 29 0x68bc8a9a78462445022301 :=
  shadow 0x68bc8a9a78462445022301 false false 0x4668785624022301 0x9a 0xac9b8c7b6c5b4c3b2c1b0c false [0]
    h.p75 (by decide +kernel)

theorem end3300 (h : Pending) : Excludes 13 6 29 0x68bc6a8a9a78462445022301 :=
  shadow 0x68bc6a8a9a78462445022301 false false 0x464868785624022301 0x9a 0xac9b8c7b6c5b4c3b2c1b0c false [0]
    h.p87 (by decide +kernel)

theorem end3301 : Excludes 13 6 29 0x7c8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x7c8c6b6a8a9a78462445022301 0x8c6b6a8a9a78462445022301 0 (0x7c,25,25,false,[]) (by decide +kernel)

theorem end3302 (h : Pending) : Excludes 13 6 29 0x6bab8947672445022301 :=
  shadow 0x6bab8947672445022301 false true 0x32301 0x8962466745 0xbc67574635241a0c false [0]
    h.p1 (by decide +kernel)

theorem end3303 (h : Pending) : Excludes 13 6 29 0x4b7aab7989672445022301 :=
  shadow 0x4b7aab7989672445022301 false true 0x611545132301 0x8a9a78 0xbc9a897c674535251303 false [7]
    h.p27 (by decide +kernel)

theorem end3304 (h : Pending) : Excludes 13 6 29 0x368b8a9a78462445022301 :=
  shadow 0x368b8a9a78462445022301 true false 0x2445131201 0x7a798967 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end3305 (h : Pending) : Excludes 13 6 29 0x6c8b8a9a78462445022301 :=
  shadow 0x6c8b8a9a78462445022301 false true 0x4541132301 0x7a798967 0xbcac9c8c7c6c5c4b3c231b0c false [0]
    h.p11 (by decide +kernel)

theorem end3306 (h : Pending) : Excludes 13 6 29 0x698b8a9a78462445022301 :=
  shadow 0x698b8a9a78462445022301 false true 0x465641132301 0x898578 0xbcac9a5c4a3c231a0c false [0]
    h.p25 (by decide +kernel)

theorem end3307 (h : Pending) : Excludes 13 6 29 0x698b6a8a9a78462445022301 :=
  shadow 0x698b6a8a9a78462445022301 false true 0x611545132301 0x8a698978 0xbcac9c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end3309 (h : Pending) : Excludes 13 6 29 0x8cbc8a9a78462445022301 :=
  shadow 0x8cbc8a9a78462445022301 false true 0x7a7989672445022301 0 0xbcac9b8a7b67584a36291b0c false [0]
    h.p88 (by decide +kernel)

theorem end3310 (h : Pending) : Excludes 13 6 29 0x467bab7989672445022301 :=
  shadow 0x467bab7989672445022301 false true 0x6376735452301 0x6989 0xbc9c8a67574735251a0c false [0]
    h.p48 (by decide +kernel)

theorem end3311 (h : Pending) : Excludes 13 6 29 0x4a7bab7989672445022301 :=
  shadow 0x4a7bab7989672445022301 false false 0x7a7989672445022301 0 0xbcac4c false [4]
    h.p88 (by decide +kernel)

theorem end3312 (h : Pending) : Excludes 13 6 29 0x8cbc6a8a9a78462445022301 :=
  shadow 0x8cbc6a8a9a78462445022301 false true 0x7a7989672445022301 0x70 0xbcac9b8a7b67584a36291b0c false [0]
    h.p88 (by decide +kernel)

theorem end3313 : Excludes 13 6 29 0x7b8b8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x7b8b8a9a78462445022301 0x8b8a9a78462445022301 0 (0x7b,25,25,true,[10]) (by decide +kernel)

theorem end3315 (h : Pending) : Excludes 13 6 29 0x6c8c6b6a8a9a78462445022301 :=
  shadow 0x6c8c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0xb94b 0xac9c8c7c6c false [6]
    h.p88 (by decide +kernel)

theorem end3316 : Excludes 13 6 29 0x9bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x9bbc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x9b,23,23,true,[12]) (by decide +kernel)

theorem end3317 : Excludes 13 6 29 0x9b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x9b1cbc8c6b6a8a9a78462445022301 0x1cbc8c6b6a8a9a78462445022301 0 (0x9b,23,23,false,[]) (by decide +kernel)

theorem end3318 (h : Pending) : Excludes 13 6 29 0x369a78462445022301 :=
  shadow 0x369a78462445022301 true false 0x2445131201 0x8967 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end3319 (h : Pending) : Excludes 13 6 29 0x6c9a78462445022301 :=
  shadow 0x6c9a78462445022301 false true 0x4541132301 0x8967 0xac9c8c7c6c5c4a3c231a0c false [0]
    h.p11 (by decide +kernel)

theorem end3321 : Excludes 13 6 29 0x7b8b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x7b8b6a8a9a78462445022301 0x8b6a8a9a78462445022301 0 (0x7b,25,25,false,[]) (by decide +kernel)

theorem end3322 (h : Pending) : Excludes 13 6 29 0x796c6b9bab8946672445022301 :=
  shadow 0x796c6b9bab8946672445022301 false false 0x7a7989672445022301 0x4b49 0xbcac9a8c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end3323 (h : Pending) : Excludes 13 6 29 0x6bab477989672445022301 :=
  shadow 0x6bab477989672445022301 true false 0x477989672445022301 0 0xbc true [11]
    h.p94 (by decide +kernel)

theorem end3328 : Excludes 13 6 29 0x37ab477989672445022301 :=
  shadow 0x37ab477989672445022301 false true 0x8225576745022301 0x9a 0xbcac9c7856453727140c false [0]
    f76 (by decide +kernel)

theorem end3329 : Excludes 13 6 29 0x7cab477989672445022301 :=
  shadow 0x7cab477989672445022301 false true 0x8225576745022301 0x9a 0xbcac9c8b6b564534271b0c false [0]
    f76 (by decide +kernel)

theorem end3330 : Excludes 13 6 29 0x67ab477989672445022301 :=
  early ThreeLayers.validThirteen 0x67ab477989672445022301 0xab477989672445022301 0 (0x67,24,24,true,[9]) (by decide +kernel)

theorem end3331 (h : Pending) : Excludes 13 6 29 0x8c9a78462445022301 :=
  shadow 0x8c9a78462445022301 false true 0x201 0x8957355634 0x9a8a7a67564534231a0c false [0]
    h.p0 (by decide +kernel)

theorem end3333 (h : Pending) : Excludes 13 6 29 0x9c6c6b9bab8946672445022301 :=
  shadow 0x9c6c6b9bab8946672445022301 true false 0x9bab8946672445022301 0x6b 0 true [12]
    h.p128 (by decide +kernel)

theorem end3334 (h : Pending) : Excludes 13 6 29 0xbcab477989672445022301 :=
  shadow 0xbcab477989672445022301 true false 0x477989672445022301 0 0 true [12]
    h.p94 (by decide +kernel)

theorem end3335 (h : Pending) : Excludes 13 6 29 0x4c8c6b6a8a9a78462445022301 :=
  shadow 0x4c8c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x4b49 0xac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end3336 (h : Pending) : Excludes 13 6 29 0x467a7989672445022301 :=
  shadow 0x467a7989672445022301 false true 0x6376735452301 0x68 0xbcac9c896757473525190c false [0]
    h.p48 (by decide +kernel)

theorem end3337 : Excludes 13 6 29 0x4bab8947672445022301 :=
  shadow 0x4bab8947672445022301 false true 0x36670335452301 0x89 0xbcac7c6a564635251a0c false [0]
    f42 (by decide +kernel)

theorem end3339 : Excludes 13 6 29 0x4a9a78462445022301 :=
  shadow 0x4a9a78462445022301 false true 0x455614132301 0x78 0xbcac695c453c23190c false [0]
    f26 (by decide +kernel)

theorem end3340 : Excludes 13 6 29 0xbc8b8a9a78462445022301 :=
  shadow 0xbc8b8a9a78462445022301 false false 0x5414132301 0x8a688967 0xbcac9a8b7c6a594837261b0c false [0]
    f12 (by decide +kernel)

theorem end3341 (h : Pending) : Excludes 13 6 29 0x4b8b8a9a78462445022301 :=
  shadow 0x4b8b8a9a78462445022301 false false 0x7a7989672445022301 0 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end3344 : Excludes 13 6 29 0x4c8947672445022301 :=
  shadow 0x4c8947672445022301 false true 0x360335452301 0x78 0x9c8c7c6956463525190c false [0]
    f20 (by decide +kernel)

theorem end3345 (h : Pending) : Excludes 13 6 29 0x699bab8946672445022301 :=
  shadow 0x699bab8946672445022301 false false 0x477989672445022301 0 0xbcac9a8c7a6c5a4c3a2c1a0c false [0]
    h.p92 (by decide +kernel)

theorem end3346 (h : Pending) : Excludes 13 6 29 0x696b9bab8946672445022301 :=
  shadow 0x696b9bab8946672445022301 false false 0x47497989672445022301 0 0xbcac9a8c7a6c5a4c3a2c1a0c false [0]
    h.p123 (by decide +kernel)

theorem end3347 (h : Pending) : Excludes 13 6 29 0x6c8946672445022301 :=
  shadow 0x6c8946672445022301 false true 0x611545132301 0x78 0x9c8c7c695c453c23190c false [0]
    h.p27 (by decide +kernel)

theorem end3348 (h : Pending) : Excludes 13 6 29 0x688946672445022301 :=
  shadow 0x688946672445022301 false true 0x17671545132301 0 0xbcac9c7c675c453c23180c false [0]
    h.p52 (by decide +kernel)

theorem end3350 (h : Pending) : Excludes 13 6 29 0x9c8946672445022301 :=
  shadow 0x9c8946672445022301 false true 0x201 0x5778355634 0x89786756453423190c false [0]
    h.p0 (by decide +kernel)

theorem end3351 (h : Pending) : Excludes 13 6 29 0x168946672445022301 :=
  shadow 0x168946672445022301 false true 0x611545132301 0x78 0xbcac9c8c7c5c453c230c false [0]
    h.p27 (by decide +kernel)

theorem end3352 : Excludes 13 6 29 0x4c78462445022301 :=
  shadow 0x4c78462445022301 false true 0x5414132301 0x67 0x78685c3c23180c false [0]
    f12 (by decide +kernel)

theorem end3353 : Excludes 13 6 29 0xbc8b6a8a9a78462445022301 :=
  shadow 0xbc8b6a8a9a78462445022301 false false 0x5414132301 0xa38a688967 0xbcac9a8b7c6a594837261b0c false [0]
    f12 (by decide +kernel)

theorem end3354 (h : Pending) : Excludes 13 6 29 0x4b8b6a8a9a78462445022301 :=
  shadow 0x4b8b6a8a9a78462445022301 false false 0x7a7989672445022301 0x49 0xbcac9c8c7c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end3356 (h : Pending) : Excludes 13 6 29 0x56088c6b6a8a9a78462445022301 :=
  shadow 0x56088c6b6a8a9a78462445022301 false false 0x7a7989672445022301 0x7b94b 0xac9c8c7c6c5c false [5]
    h.p88 (by decide +kernel)

theorem end3357 (h : Pending) : Excludes 13 6 29 0x5c088b8a9a78462445022301 :=
  shadow 0x5c088b8a9a78462445022301 false true 0x201 0x7a798967153134 0xab9b8b7b6b5b4b34231b0c false []
    h.p0 (by decide +kernel)

theorem end3358 (h : Pending) : Excludes 13 6 29 0x2aacbc9a0558576745022301 :=
  shadow 0x2aacbc9a0558576745022301 false false 0x699a68785641132301 0 0xbcac9c8b7a5c4c3a261b0c false []
    h.p82 (by decide +kernel)

theorem end3359 (h : Pending) : Excludes 13 6 29 0x5c088b6a8a9a78462445022301 :=
  shadow 0x5c088b6a8a9a78462445022301 false true 0x201 0x7a59798967153134 0xab9b8b7b6b5b4b34231b0c false []
    h.p0 (by decide +kernel)

theorem end3360 (h : Pending) : Excludes 13 6 29 0x59088c6b6a8a9a78462445022301 :=
  shadow 0x59088c6b6a8a9a78462445022301 false true 0x611545132301 0x388b6a698978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end3361 (h : Pending) : Excludes 13 6 29 0x59088b8a9a78462445022301 :=
  shadow 0x59088b8a9a78462445022301 false true 0x32301 0x898278164145 0xbc9c4a35241a0c false []
    h.p1 (by decide +kernel)

theorem end3362 (h : Pending) : Excludes 13 6 29 0x58088b8a9a78462445022301 :=
  shadow 0x58088b8a9a78462445022301 false false 0x465641132301 0x597578 0xbcac9c897c694538271a0c false []
    h.p25 (by decide +kernel)

theorem end3364 (h : Pending) : Excludes 13 6 29 0x16299bab8904466745022301 :=
  shadow 0x16299bab8904466745022301 false true 0xa77989672545022301 0 0xbc9a786a56493425170c false []
    h.p93 (by decide +kernel)

theorem end3365 (h : Pending) : Excludes 13 6 29 0x38892604466745022301 :=
  shadow 0x38892604466745022301 false true 0x32301 0x16466745 0xbcac9c8c28180c false []
    h.p1 (by decide +kernel)

theorem end3366 (h : Pending) : Excludes 13 6 29 0x799bab892604466745022301 :=
  shadow 0x799bab892604466745022301 false false 0x7a7989672445022301 0 0xbcac9a8c6c4c0c false []
    h.p88 (by decide +kernel)

theorem end3367 (h : Pending) : Excludes 13 6 29 0x796b9bab892604466745022301 :=
  shadow 0x796b9bab892604466745022301 false false 0x7a7989672445022301 0x49 0xbcac9a8c6c4c0c false []
    h.p88 (by decide +kernel)

theorem end3368 (h : Pending) : Excludes 13 6 29 0x796c6b9bab892604466745022301 :=
  shadow 0x796c6b9bab892604466745022301 false false 0x7a7989672445022301 0x4b49 0xbcac9a8c6c4c0c false []
    h.p88 (by decide +kernel)

theorem end3369 (h : Pending) : Excludes 13 6 29 0x1c892604466745022301 :=
  shadow 0x1c892604466745022301 false true 0x201 0x7815355634 0x897969594939120c false []
    h.p0 (by decide +kernel)

theorem end3370 : Excludes 13 6 29 0x56892604466745022301 :=
  shadow 0x56892604466745022301 false true 0x141545132301 0x67 0xbcac9c8c786c4535251c0c false []
    f29 (by decide +kernel)

theorem end3371 (h : Pending) : Excludes 13 6 29 0x59088b6a8a9a78462445022301 :=
  shadow 0x59088b6a8a9a78462445022301 false true 0x32301 0x89628278164145 0xbc9c4a35241a0c false []
    h.p1 (by decide +kernel)

theorem end3372 (h : Pending) : Excludes 13 6 29 0x35088c6b6a8a9a78462445022301 :=
  shadow 0x35088c6b6a8a9a78462445022301 true false 0x13340201 0x77b5a5979896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end3374 (h : Pending) : Excludes 13 6 29 0x177aab7989671445132301 :=
  shadow 0x177aab7989671445132301 true false 0x155889576745122301 0 0xbc9c8a7c6a5c4a3c2a0a true [3]
    h.p110 (by decide +kernel)

theorem end3375 (h : Pending) : Excludes 13 6 29 0x5c8b6a8a9a78462445022301 :=
  shadow 0x5c8b6a8a9a78462445022301 false true 0x201 0x7a59798967153134 0xab9b8b7b6b5b4b34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end3376 (h : Pending) : Excludes 13 6 29 0x598b6a8a9a78462445022301 :=
  shadow 0x598b6a8a9a78462445022301 false true 0x611545132301 0x8a698978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end3379 (h : Pending) : Excludes 13 6 29 0x12bc4a288a9a78144656340201 :=
  shadow 0x12bc4a288a9a78144656340201 true false 0x177989671335452301 0xab 0xbcac896958453627 true []
    h.p81 (by decide +kernel)

theorem end3380 : Excludes 13 6 29 0x374c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x374c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x37,20,20,false,[]) (by decide +kernel)

theorem end3381 (h : Pending) : Excludes 13 6 29 0x12bc684a288a9a78144656340201 :=
  shadow 0x12bc684a288a9a78144656340201 true false 0x177989671335452301 0xab93 0xbcac896958453627 true []
    h.p81 (by decide +kernel)

theorem end3382 (h : Pending) : Excludes 13 6 29 0x35288c6b6a8a9a78462445022301 :=
  shadow 0x35288c6b6a8a9a78462445022301 true false 0x13340201 0x177b5a5979896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end3383 : Excludes 13 6 29 0x3b088c6b6a8a9a78462445022301 :=
  shadow 0x3b088c6b6a8a9a78462445022301 false false 0xa9494868785624022301 0x6b 0xbcac9a8c7a6c5a4c3a2c0c false []
    f117 (by decide +kernel)

theorem end3384 : Excludes 13 6 29 0x3b288c6b6a8a9a78462445022301 :=
  shadow 0x3b288c6b6a8a9a78462445022301 false false 0xa9494868785624022301 0x66b 0xbcac9a8c7a6c5a4c3a2c0c false [0]
    f117 (by decide +kernel)

theorem end3385 (h : Pending) : Excludes 13 6 29 0x17bc4a288a9a78144656340201 :=
  shadow 0x17bc4a288a9a78144656340201 true false 0x161335452301 0xab798907 0xbcac896757473727 true []
    h.p19 (by decide +kernel)

theorem end3386 (h : Pending) : Excludes 13 6 29 0x17bc684a288a9a78144656340201 :=
  shadow 0x17bc684a288a9a78144656340201 true false 0x161335452301 0xab59798907 0xbcac896757473727 true []
    h.p19 (by decide +kernel)

theorem end3387 (h : Pending) : Excludes 13 6 29 0x233a166aacbc9a68785614132301 :=
  shadow 0x233a166aacbc9a68785614132301 false true 0x32301 0x935599bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end3388 : Excludes 13 6 29 0x7b6aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x7b,4,4,false,[]) (by decide +kernel)

theorem end3389 (h : Pending) : Excludes 13 6 29 0x6b288b8a9a78462445022301 :=
  shadow 0x6b288b8a9a78462445022301 true false 0x698978462445022301 0x28 0xbcac9a7a true [10]
    h.p91 (by decide +kernel)

theorem end3390 (h : Pending) : Excludes 13 6 29 0x3436166aacbc9a3868785614132301 :=
  shadow 0x3436166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x35155937 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end3391 (h : Pending) : Excludes 13 6 29 0x46166aacbc9a68785614132301 :=
  shadow 0x46166aacbc9a68785614132301 true false 0x9bab89576745132301 0x1559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end3392 (h : Pending) : Excludes 13 6 29 0x3436166a3cacbc9a3868785614132301 :=
  shadow 0x3436166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x3515593b37 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end3393 (h : Pending) : Excludes 13 6 29 0x566aacbc9a3868785614132301 :=
  shadow 0x566aacbc9a3868785614132301 true false 0x161335452301 0x8b8a9a78 0x8c584b3a291807 true []
    h.p19 (by decide +kernel)

theorem end3394 (h : Pending) : Excludes 13 6 29 0x696aacbc9a68785614132301 :=
  shadow 0x696aacbc9a68785614132301 true false 0x161335452301 0x8b8a9a78 0x897b68594b3a291807 true [12]
    h.p19 (by decide +kernel)

theorem end3395 : Excludes 13 6 29 0x6736166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6736166aacbc9a3868785614132301 0x36166aacbc9a3868785614132301 0 (0x67,16,16,false,[]) (by decide +kernel)

theorem end3396 (h : Pending) : Excludes 13 6 29 0x46166aacbc9a3868785614132301 :=
  shadow 0x46166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x155937 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end3397 : Excludes 13 6 29 0x4166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4166aacbc9a68785614132301 0x166aacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end3398 (h : Pending) : Excludes 13 6 29 0x66aacbc9a68785614132301 :=
  shadow 0x66aacbc9a68785614132301 true false 0x16671335452301 0x7a7989 0xbcac9c8c5b4a39281701 true [8]
    h.p38 (by decide +kernel)

theorem end3399 : Excludes 13 6 29 0x66aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x66aacbc9a3868785614132301 0x6aacbc9a3868785614132301 0 (6,18,18,false,[0]) (by decide +kernel)

theorem end3400 : Excludes 13 6 29 0x4166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4166aacbc9a3868785614132301 0x166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end3401 (h : Pending) : Excludes 13 6 29 0x468c166aacbc9a68785614132301 :=
  shadow 0x468c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b1559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end3402 : Excludes 13 6 29 0x48c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x48c166aacbc9a68785614132301 0x8c166aacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end3403 : Excludes 13 6 29 0x129bab89576745022301 :=
  early ThreeLayers.validThirteen 0x129bab89576745022301 0x9bab89576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end3404 (h : Pending) : Excludes 13 6 29 0x4936166aacbc9a3868785614132301 :=
  shadow 0x4936166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x35155937 0xbcac9c78685848 true [9]
    h.p109 (by decide +kernel)

theorem end3405 : Excludes 13 6 29 0x6b6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b6c36166aacbc9a3868785614132301 0x6c36166aacbc9a3868785614132301 0 (0x6b,16,21,false,[]) (by decide +kernel)

theorem end3406 (h : Pending) : Excludes 13 6 29 0xcab7989671445132301 :=
  shadow 0xcab7989671445132301 false true 0x201 0x9a6878562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3407 (h : Pending) : Excludes 13 6 29 0x496c36166aacbc9a3868785614132301 :=
  shadow 0x496c36166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x5b35155937 0xbcac9c78685848 true [9]
    h.p109 (by decide +kernel)

theorem end3408 : Excludes 13 6 29 0x6b36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b36166aacbc9a3868785614132301 0x36166aacbc9a3868785614132301 0 (0x6b,16,21,true,[11]) (by decide +kernel)

theorem end3409 (h : Pending) : Excludes 13 6 29 0x3b166a3cacbc9a3868785614132301 :=
  shadow 0x3b166a3cacbc9a3868785614132301 false false 0x37576745132301 0x155a3bab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end3410 (h : Pending) : Excludes 13 6 29 0x356c6b9bab892604466745022301 :=
  shadow 0x356c6b9bab892604466745022301 false true 0x201 0x5b5a8a9a7835155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end3411 (h : Pending) : Excludes 13 6 29 0x3b6a166aacbc9a3868785614132301 :=
  shadow 0x3b6a166aacbc9a3868785614132301 false false 0x37576745132301 0x5a155aab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end3413 : Excludes 13 6 29 0x6b3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b3a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x6b,16,4,false,[]) (by decide +kernel)

theorem end3414 : Excludes 13 6 29 0x6b3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b3a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (0x6b,16,4,false,[]) (by decide +kernel)

theorem end3415 : Excludes 13 6 29 0x6b6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b6c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x6b,16,4,false,[]) (by decide +kernel)

theorem end3416 : Excludes 13 6 29 0x9a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a36166aacbc9a3868785614132301 0x36166aacbc9a3868785614132301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end3417 : Excludes 13 6 29 0x2636166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2636166aacbc9a3868785614132301 0x36166aacbc9a3868785614132301 0 (0x26,21,21,false,[]) (by decide +kernel)

theorem end3418 (h : Pending) : Excludes 13 6 29 0x6b36166a3cacbc9a3868785614132301 :=
  shadow 0x6b36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x35155a3bab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end3419 : Excludes 13 6 29 0x4bc699a68785614132301 :=
  early ThreeLayers.validThirteen 0x4bc699a68785614132301 0xbc699a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end3420 : Excludes 13 6 29 0x6b3aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b3aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x6b,4,4,false,[]) (by decide +kernel)

theorem end3421 : Excludes 13 6 29 0x6b6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b6a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x6b,21,21,true,[10]) (by decide +kernel)

theorem end3422 : Excludes 13 6 29 0x6bac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6bac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x6b,21,21,false,[]) (by decide +kernel)

theorem end3423 : Excludes 13 6 29 0x6b366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x6b,16,4,false,[]) (by decide +kernel)

theorem end3424 : Excludes 13 6 29 0x12ab89576745022301 :=
  early ThreeLayers.validThirteen 0x12ab89576745022301 0xab89576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end3425 : Excludes 13 6 29 0x6b6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b6a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0x6b,16,4,false,[]) (by decide +kernel)

theorem end3426 (h : Pending) : Excludes 13 6 29 0x578cacbc9a68785614132301 :=
  shadow 0x578cacbc9a68785614132301 false true 0x201 0xb9bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end3427 (h : Pending) : Excludes 13 6 29 0x13acbc9a0558576745022301 :=
  shadow 0x13acbc9a0558576745022301 false true 0x201 0x9bab8947465634 0xbcac9c8c7c6c5c4c3c120c false []
    h.p0 (by decide +kernel)

theorem end3428 : Excludes 13 6 29 0x6b3aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b3aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x6b,21,21,false,[]) (by decide +kernel)

theorem end3429 : Excludes 13 6 29 0x3b3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b3a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x3b,21,21,true,[10]) (by decide +kernel)

theorem end3430 : Excludes 13 6 29 0x3bac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3bac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x3b,21,21,false,[]) (by decide +kernel)

theorem end3431 : Excludes 13 6 29 0x78388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x78388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end3432 : Excludes 13 6 29 0x788c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x788c363a166aacbc9a68785614132301 0x8c363a166aacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end3433 : Excludes 13 6 29 0xab3aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab3aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0xab,0,0,false,[0]) (by decide +kernel)

theorem end3435 : Excludes 13 6 29 0x2a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a6a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x2a,21,21,false,[]) (by decide +kernel)

theorem end3436 : Excludes 13 6 29 0xab6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab6a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0xab,20,20,true,[4,11]) (by decide +kernel)

theorem end3438 : Excludes 13 6 29 0xabac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xabac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0xab,0,0,false,[0]) (by decide +kernel)

theorem end3441 : Excludes 13 6 29 0xab366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0xab,21,21,false,[]) (by decide +kernel)

theorem end3443 (h : Pending) : Excludes 13 6 29 0x6c16699a68785614132301 :=
  shadow 0x6c16699a68785614132301 false false 0x4541132301 0x798967 0x89786c564c1c false []
    h.p11 (by decide +kernel)

theorem end3444 (h : Pending) : Excludes 13 6 29 0x19a785614132301 :=
  shadow 0x19a785614132301 false true 0x201 0x89674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3445 (h : Pending) : Excludes 13 6 29 0xcbc699a68785614132301 :=
  shadow 0xcbc699a68785614132301 true false 0x9a785624130201 0x6968 0x4c3c2b true [3]
    h.p51 (by decide +kernel)

theorem end3446 (h : Pending) : Excludes 13 6 29 0x29bc9a68785614132301 :=
  shadow 0x29bc9a68785614132301 false true 0x32301 0xab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end3447 (h : Pending) : Excludes 13 6 29 0xbbc9a3868785614132301 :=
  shadow 0xbbc9a3868785614132301 false false 0x37576745132301 0x9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end3448 (h : Pending) : Excludes 13 6 29 0x5c9bab89474656340201 :=
  shadow 0x5c9bab89474656340201 false false 0x201 0x798967454134 0xbc9c8a7c6a5c2b1a0c false [0]
    h.p0 (by decide +kernel)

theorem end3449 (h : Pending) : Excludes 13 6 29 0x8bbc9a784656340201 :=
  shadow 0x8bbc9a784656340201 false false 0x201 0x9a78465634 0xbc8c false [8]
    h.p0 (by decide +kernel)

theorem end3450 (h : Pending) : Excludes 13 6 29 0xbbc9a784656341201 :=
  shadow 0xbbc9a784656341201 false true 0x201 0x9a78465634 0xbc2c120c false [0]
    h.p0 (by decide +kernel)

theorem end3452 (h : Pending) : Excludes 13 6 29 0x5aab89576745130201 :=
  shadow 0x5aab89576745130201 false false 0x201 0x8957674513 0xbcac5c false [5]
    h.p0 (by decide +kernel)

theorem end3455 : Excludes 13 6 29 0x5a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5a166aacbc9a3868785614132301 0x166aacbc9a3868785614132301 0 (0x5a,23,23,false,[]) (by decide +kernel)

theorem end3456 (h : Pending) : Excludes 13 6 29 0x156aacbc9a3868785614132301 :=
  shadow 0x156aacbc9a3868785614132301 true false 0x155614132301 0x688a9a78 0xac9b8c7b true []
    h.p31 (by decide +kernel)

theorem end3457 (h : Pending) : Excludes 13 6 29 0xcbc16699a68785614132301 :=
  shadow 0xcbc16699a68785614132301 true false 0x9a785624130201 0x166968 0x4c3c2b true [3]
    h.p51 (by decide +kernel)

theorem end3458 (h : Pending) : Excludes 13 6 29 0x16acbc9a0558576745022301 :=
  shadow 0x16acbc9a0558576745022301 true false 0x9a785624130201 0x8a1215 0xbcab9c8b7c4b362501 true [7]
    h.p51 (by decide +kernel)

theorem end3459 (h : Pending) : Excludes 13 6 29 0x8abc9a1778155614132301 :=
  shadow 0x8abc9a1778155614132301 true false 0x155614132301 0xab8917 0xbcac89 true [10]
    h.p31 (by decide +kernel)

theorem end3460 (h : Pending) : Excludes 13 6 29 0xacbc9a78155614132301 :=
  shadow 0xacbc9a78155614132301 true false 0x155614132301 0x9a78 0x9b true [12]
    h.p31 (by decide +kernel)

theorem end3461 (h : Pending) : Excludes 13 6 29 0x1bbc9a3868785614132301 :=
  shadow 0x1bbc9a3868785614132301 true false 0x155614132301 0x9a78 0x8c685b true []
    h.p31 (by decide +kernel)

theorem end3462 (h : Pending) : Excludes 13 6 29 0xacbc9a1778155614132301 :=
  shadow 0xacbc9a1778155614132301 true false 0x155614132301 0x9a1778 0x9b true [12]
    h.p31 (by decide +kernel)

theorem end3463 (h : Pending) : Excludes 13 6 29 0x9bab188916671545132301 :=
  shadow 0x9bab188916671545132301 true false 0x16671335452301 0x9a18 0xbc9a352402 true [11]
    h.p38 (by decide +kernel)

theorem end3467 : Excludes 13 6 29 0x276c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x276c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x27,2,2,false,[2]) (by decide +kernel)

theorem end3468 : Excludes 13 6 29 0x7b6c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7b6c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x7b,20,20,false,[]) (by decide +kernel)

theorem end3469 : Excludes 13 6 29 0x234c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x234c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end3470 : Excludes 13 6 29 0x2b4c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end3471 (h : Pending) : Excludes 13 6 29 0x566aacbc9a68785614132301 :=
  shadow 0x566aacbc9a68785614132301 true false 0x161335452301 0x8b8a9a78 0x8c584b3a291807 true [8]
    h.p19 (by decide +kernel)

theorem end3472 (h : Pending) : Excludes 13 6 29 0x6b6aacbc9a3868785614132301 :=
  shadow 0x6b6aacbc9a3868785614132301 false false 0x37576745132301 0x5aab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end3473 : Excludes 13 6 29 0x9a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a6c36166aacbc9a3868785614132301 0x6c36166aacbc9a3868785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end3474 : Excludes 13 6 29 0x263a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x263a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x26,21,21,false,[]) (by decide +kernel)

theorem end3475 : Excludes 13 6 29 0x2a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a3a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x2a,16,4,false,[]) (by decide +kernel)

theorem end3476 : Excludes 13 6 29 0x263aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x263aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3477 (h : Pending) : Excludes 13 6 29 0x567aab7989671445132301 :=
  shadow 0x567aab7989671445132301 true false 0x144656341201 0x899a78 0xbcac9c7856362503 true [9]
    h.p22 (by decide +kernel)

theorem end3478 (h : Pending) : Excludes 13 6 29 0x4536166aacbc9a3868785614132301 :=
  shadow 0x4536166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x35155937 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end3479 (h : Pending) : Excludes 13 6 29 0x566c36166aacbc9a3868785614132301 :=
  shadow 0x566c36166aacbc9a3868785614132301 false true 0x201 0x2b6242299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end3480 (h : Pending) : Excludes 13 6 29 0x4536166a3cacbc9a3868785614132301 :=
  shadow 0x4536166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x3515593b37 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end3481 (h : Pending) : Excludes 13 6 29 0x6cab7989671445132301 :=
  shadow 0x6cab7989671445132301 false false 0x201 0x9a1878465634 0xbcac9c8c7c5b36251c03 false [1]
    h.p0 (by decide +kernel)

theorem end3482 (h : Pending) : Excludes 13 6 29 0x456c36166aacbc9a3868785614132301 :=
  shadow 0x456c36166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x5b35155937 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end3483 (h : Pending) : Excludes 13 6 29 0x35288b6a8a9a78462445022301 :=
  shadow 0x35288b6a8a9a78462445022301 true false 0x13340201 0x177a5979896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end3484 : Excludes 13 6 29 0x376c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x376c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x37,20,20,false,[]) (by decide +kernel)

theorem end3485 : Excludes 13 6 29 0x6b4c36344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b4c36344a3a6a166aacbc9a3868785614132301 0x4c36344a3a6a166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end3486 : Excludes 13 6 29 0x6b4c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b4c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end3487 : Excludes 13 6 29 0x5b088c6b6a8a9a78462445022301 :=
  shadow 0x5b088c6b6a8a9a78462445022301 false false 0xa9494868785624022301 0x66b 0xbcac9a8c7a6c5a4c2c false [2]
    f117 (by decide +kernel)

theorem end3489 : Excludes 13 6 29 0x7a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7a6a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0x7a,20,20,true,[4,10]) (by decide +kernel)

theorem end3490 : Excludes 13 6 29 0xab6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab6a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0xab,20,20,true,[4,11]) (by decide +kernel)

theorem end3492 (h : Pending) : Excludes 13 6 29 0xa36166aacbc9a3868785614132301 :=
  shadow 0xa36166aacbc9a3868785614132301 true false 0x36671335452301 0x91717a7989 0xbcac9c8c79675b4a39281703 true []
    h.p43 (by decide +kernel)

theorem end3493 (h : Pending) : Excludes 13 6 29 0x266c36166aacbc9a3868785614132301 :=
  shadow 0x266c36166aacbc9a3868785614132301 false true 0x32301 0x5b0535599bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end3494 : Excludes 13 6 29 0x264a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3495 : Excludes 13 6 29 0x266a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266a3a36166aacbc9a3868785614132301 0x6a3a36166aacbc9a3868785614132301 0 (0x26,21,21,true,[10]) (by decide +kernel)

theorem end3496 : Excludes 13 6 29 0x26ac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26ac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3497 (h : Pending) : Excludes 13 6 29 0x3bacbc9a58576745022301 :=
  shadow 0x3bacbc9a58576745022301 false true 0x32301 0xa29a58576745 0xbc2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end3498 (h : Pending) : Excludes 13 6 29 0x58bc9a784656340201 :=
  shadow 0x58bc9a784656340201 false false 0x201 0xab89674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end3499 (h : Pending) : Excludes 13 6 29 0xbab89671445132301 :=
  shadow 0xbab89671445132301 false true 0x32301 0x89672545 0xbcac5a35241c03 false [1]
    h.p1 (by decide +kernel)

theorem end3500 : Excludes 13 6 29 0x263aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x263aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3501 : Excludes 13 6 29 0x264a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3502 : Excludes 13 6 29 0x233a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x233a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x23,21,21,true,[10]) (by decide +kernel)

theorem end3503 : Excludes 13 6 29 0x23ac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23ac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end3504 : Excludes 13 6 29 0x264a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264a6a6c36166aacbc9a3868785614132301 0x4a6a6c36166aacbc9a3868785614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end3505 : Excludes 13 6 29 0x3b288b8a9a78462445022301 :=
  shadow 0x3b288b8a9a78462445022301 false false 0x5414132301 0x618a688967 0xbc9a8c7c6a59483526170c false [0]
    f12 (by decide +kernel)

theorem end3506 : Excludes 13 6 29 0x3b288b6a8a9a78462445022301 :=
  shadow 0x3b288b6a8a9a78462445022301 false false 0x5414132301 0x61a38a688967 0xbc9a8c7c6a59483526170c false [0]
    f12 (by decide +kernel)

theorem end3507 : Excludes 13 6 29 0x4a277a7989672445022301 :=
  shadow 0x4a277a7989672445022301 false false 0x2858576745022301 5 0xbcac8c796c594c392c190c false [0]
    f77 (by decide +kernel)

theorem end3508 (h : Pending) : Excludes 13 6 29 0x7ab7989671445132301 :=
  shadow 0x7ab7989671445132301 false true 0x201 0x9a6878562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3509 (h : Pending) : Excludes 13 6 29 0xac9bab89474656340201 :=
  shadow 0xac9bab89474656340201 false false 0x201 0x918947465634 0xbcac2b1a0c false [0]
    h.p0 (by decide +kernel)

theorem end3510 (h : Pending) : Excludes 13 6 29 0x3bacbc9a0558576745022301 :=
  shadow 0x3bacbc9a0558576745022301 false true 0x32301 0xa29a58576745 0xbc2b1b0c false []
    h.p1 (by decide +kernel)

theorem end3511 : Excludes 13 6 29 0x5b088b8a9a78462445022301 :=
  shadow 0x5b088b8a9a78462445022301 false false 0x5414132301 0x618a688967 0xbcac9c8a7a6a48392c1706 false [2]
    f12 (by decide +kernel)

theorem end3512 (h : Pending) : Excludes 13 6 29 0xa6c36166aacbc9a3868785614132301 :=
  shadow 0xa6c36166aacbc9a3868785614132301 true false 0x36671335452301 0x1591717a7989 0xbcac9c8c79675b4a39281703 true []
    h.p43 (by decide +kernel)

theorem end3515 : Excludes 13 6 29 0x2b688c3a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b688c3a166aacbc9a68785614132301 0x688c3a166aacbc9a68785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end3516 : Excludes 13 6 29 0x7b688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x7b688c3a6a166aacbc9a68785614132301 0x688c3a6a166aacbc9a68785614132301 0 (0x7b,4,4,false,[]) (by decide +kernel)

theorem end3517 : Excludes 13 6 29 0x9b38688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b38688c3a6a166aacbc9a68785614132301 0x38688c3a6a166aacbc9a68785614132301 0 (0x9b,4,4,false,[]) (by decide +kernel)

theorem end3518 : Excludes 13 6 29 0x9b3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b3a6a166a3cacbc9a3868785614132301 0x3a6a166a3cacbc9a3868785614132301 0 (0x9b,21,23,true,[10]) (by decide +kernel)

theorem end3519 (h : Pending) : Excludes 13 6 29 0x59688c3a166aacbc9a68785614132301 :=
  shadow 0x59688c3a166aacbc9a68785614132301 false true 0x201 0x200b6942299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end3520 : Excludes 13 6 29 0x2b688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b688c3a6a166aacbc9a68785614132301 0x688c3a6a166aacbc9a68785614132301 0 (0x2b,4,4,false,[]) (by decide +kernel)

theorem end3521 (h : Pending) : Excludes 13 6 29 0x3b166aacbc9a3868785614132301 :=
  shadow 0x3b166aacbc9a3868785614132301 false false 0x37576745132301 0x155aab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end3522 (h : Pending) : Excludes 13 6 29 0x49166aacbc9a3868785614132301 :=
  shadow 0x49166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x155937 0xbcac9c78685848 true [9]
    h.p109 (by decide +kernel)

theorem end3523 (h : Pending) : Excludes 13 6 29 0x359bab892604466745022301 :=
  shadow 0x359bab892604466745022301 false true 0x201 0x8a9a7835155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end3524 (h : Pending) : Excludes 13 6 29 0x356b9bab892604466745022301 :=
  shadow 0x356b9bab892604466745022301 false true 0x201 0x5a8a9a7835155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end3525 (h : Pending) : Excludes 13 6 29 0x4cbc16699a68785614132301 :=
  shadow 0x4cbc16699a68785614132301 true false 0x24341201 0x16699a687856 0xbc4b3c2b0b true [3]
    h.p8 (by decide +kernel)

theorem end3526 (h : Pending) : Excludes 13 6 29 0x8a9bab8937576745132301 :=
  shadow 0x8a9bab8937576745132301 false false 0x37576745132301 0xa989 0xbcac9a8c false [8]
    h.p53 (by decide +kernel)

theorem end3527 (h : Pending) : Excludes 13 6 29 0x139bab89576745022301 :=
  shadow 0x139bab89576745022301 false true 0x201 0x8a9a78465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3528 (h : Pending) : Excludes 13 6 29 0x29bab8937576745132301 :=
  shadow 0x29bab8937576745132301 false true 0x201 0x8a9a7806465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3529 (h : Pending) : Excludes 13 6 29 0x8a3b9bab8937576745132301 :=
  shadow 0x8a3b9bab8937576745132301 false false 0x37576745132301 0x39a989 0xbcac9a8c false [8]
    h.p53 (by decide +kernel)

theorem end3530 (h : Pending) : Excludes 13 6 29 0x358c3a6a166aacbc9a68785614132301 :=
  shadow 0x358c3a6a166aacbc9a68785614132301 false true 0x201 0xb692942299bab8947465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end3531 : Excludes 13 6 29 0x3b38688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3b38688c6a166aacbc9a68785614132301 0x38688c6a166aacbc9a68785614132301 0 (0x3b,4,4,false,[]) (by decide +kernel)

theorem end3532 (h : Pending) : Excludes 13 6 29 0x3538688c166aacbc9a68785614132301 :=
  shadow 0x3538688c166aacbc9a68785614132301 false true 0x201 0x60200b42299bab8947465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end3533 : Excludes 13 6 29 0x5a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5a6a166aacbc9a3868785614132301 0x6a166aacbc9a3868785614132301 0 (0x5a,23,23,false,[]) (by decide +kernel)

theorem end3534 : Excludes 13 6 29 0x8b363a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b363a8a688c6a166aacbc9a68785614132301 0x363a8a688c6a166aacbc9a68785614132301 0 (0x8b,16,16,false,[]) (by decide +kernel)

theorem end3535 : Excludes 13 6 29 0x6b6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b6a3a36166a3cacbc9a3868785614132301 0x6a3a36166a3cacbc9a3868785614132301 0 (0x6b,16,4,false,[]) (by decide +kernel)

theorem end3536 : Excludes 13 6 29 0x4bc16699a68785614132301 :=
  early ThreeLayers.validThirteen 0x4bc16699a68785614132301 0xbc16699a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end3538 : Excludes 13 6 29 0x8b363a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b363a8a8c6a166aacbc9a68785614132301 0x363a8a8c6a166aacbc9a68785614132301 0 (0x8b,16,16,false,[]) (by decide +kernel)

theorem end3539 (h : Pending) : Excludes 13 6 29 0x15ab6968785614132301 :=
  shadow 0x15ab6968785614132301 true false 0x155614132301 0x8967 0xbcac9a8c7a true [8]
    h.p31 (by decide +kernel)

theorem end3540 (h : Pending) : Excludes 13 6 29 0x15ab693868785614132301 :=
  shadow 0x15ab693868785614132301 true false 0x155614132301 0x8967 0xbcac9a8c7a true []
    h.p31 (by decide +kernel)

theorem end3541 (h : Pending) : Excludes 13 6 29 0x6b9a1778155614132301 :=
  shadow 0x6b9a1778155614132301 true false 0x5114132301 0x895667 0xbc9a8a7a6a15 true [11]
    h.p15 (by decide +kernel)

theorem end3542 (h : Pending) : Excludes 13 6 29 0x16acbc9a58576745022301 :=
  shadow 0x16acbc9a58576745022301 true false 0x9a785624130201 0x8a15 0xbcab9c8b7c4b362501 true [7]
    h.p51 (by decide +kernel)

theorem end3544 (h : Pending) : Excludes 13 6 29 0x6bbc9a3868785614132301 :=
  shadow 0x6bbc9a3868785614132301 false false 0x37576745132301 0x9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end3545 (h : Pending) : Excludes 13 6 29 0x1cab6968785614132301 :=
  shadow 0x1cab6968785614132301 true false 0x5114132301 0x9a7867 0xbcac9c8c675b15 true [8]
    h.p15 (by decide +kernel)

theorem end3546 (h : Pending) : Excludes 13 6 29 0x1cab693868785614132301 :=
  shadow 0x1cab693868785614132301 true false 0x5114132301 0x9a7867 0xbcac9c8c675b15 true []
    h.p15 (by decide +kernel)

theorem end3547 : Excludes 13 6 29 0x12acbc9a0558576745022301 :=
  early ThreeLayers.validThirteen 0x12acbc9a0558576745022301 0xacbc9a0558576745022301 0 (0x12,2,2,false,[]) (by decide +kernel)

theorem end3548 : Excludes 13 6 29 0x9a688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9a688c166aacbc9a68785614132301 0x688c166aacbc9a68785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end3549 : Excludes 13 6 29 0x9a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a3a36166aacbc9a3868785614132301 0x3a36166aacbc9a3868785614132301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end3551 (h : Pending) : Excludes 13 6 29 0x38bc16699a68785614132301 :=
  shadow 0x38bc16699a68785614132301 false false 0x37576745132301 0x9a18 0xbcab9c8c7c6c58481c false []
    h.p53 (by decide +kernel)

theorem end3552 (h : Pending) : Excludes 13 6 29 0x8a9bab89576745130201 :=
  shadow 0x8a9bab89576745130201 false false 0x201 0xa98957674513 0xbcac9a8c false [8]
    h.p0 (by decide +kernel)

theorem end3553 (h : Pending) : Excludes 13 6 29 0x13ab89576745022301 :=
  shadow 0x13ab89576745022301 false true 0x201 0x9a78465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3554 (h : Pending) : Excludes 13 6 29 0x2ab8937576745132301 :=
  shadow 0x2ab8937576745132301 false true 0x201 0x9a7806465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3555 : Excludes 13 6 29 0x3b688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3b688c3a6a166aacbc9a68785614132301 0x688c3a6a166aacbc9a68785614132301 0 (0x3b,4,4,false,[]) (by decide +kernel)

theorem end3556 : Excludes 13 6 29 0x3b38688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3b38688c3a6a166aacbc9a68785614132301 0x38688c3a6a166aacbc9a68785614132301 0 (0x3b,4,4,false,[]) (by decide +kernel)

theorem end3557 : Excludes 13 6 29 0x6b363a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b363a8a688c6a166aacbc9a68785614132301 0x363a8a688c6a166aacbc9a68785614132301 0 (0x6b,16,16,false,[]) (by decide +kernel)

theorem end3558 : Excludes 13 6 29 0x3b3a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3b3a8a688c6a166aacbc9a68785614132301 0x3a8a688c6a166aacbc9a68785614132301 0 (0x3b,4,4,false,[]) (by decide +kernel)

theorem end3559 : Excludes 13 6 29 0x9a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a3a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end3560 : Excludes 13 6 29 0x9a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a36166a3cacbc9a3868785614132301 0x36166a3cacbc9a3868785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end3561 : Excludes 13 6 29 0x3b6aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b6aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x3b,4,4,false,[]) (by decide +kernel)

theorem end3562 (h : Pending) : Excludes 13 6 29 0x6b6a36166a3cacbc9a3868785614132301 :=
  shadow 0x6b6a36166a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a35155a3bab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end3563 (h : Pending) : Excludes 13 6 29 0x3b6a166a3cacbc9a3868785614132301 :=
  shadow 0x3b6a166a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a155a3bab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end3564 (h : Pending) : Excludes 13 6 29 0x35688c3a166aacbc9a68785614132301 :=
  shadow 0x35688c3a166aacbc9a68785614132301 false true 0x201 0x200b6942299bab8947465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end3565 : Excludes 13 6 29 0x3b3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b3a6a166a3cacbc9a3868785614132301 0x3a6a166a3cacbc9a3868785614132301 0 (0x3b,21,23,true,[10]) (by decide +kernel)

theorem end3566 : Excludes 13 6 29 0x7aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7aac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x7a,21,21,false,[]) (by decide +kernel)

theorem end3567 : Excludes 13 6 29 0x7a3aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7a3aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x7a,4,4,false,[]) (by decide +kernel)

theorem end3568 : Excludes 13 6 29 0x5a366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5a366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x5a,23,23,false,[]) (by decide +kernel)

theorem end3569 (h : Pending) : Excludes 13 6 29 0x2b16699a68785614132301 :=
  shadow 0x2b16699a68785614132301 false true 0x32301 0x355889576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end3570 (h : Pending) : Excludes 13 6 29 0x34ab89474656341201 :=
  shadow 0x34ab89474656341201 true false 0x3656341201 0x9a78 0xbcac9c8c7c6c true [6]
    h.p10 (by decide +kernel)

theorem end3572 (h : Pending) : Excludes 13 6 29 0x6b9a78155614132301 :=
  shadow 0x6b9a78155614132301 true false 0x5114132301 0x8967 0xbc9a8a7a6a15 true [11]
    h.p15 (by decide +kernel)

theorem end3573 : Excludes 13 6 29 0x9a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a6c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end3574 (h : Pending) : Excludes 13 6 29 0xbc7aab7989671445132301 :=
  shadow 0xbc7aab7989671445132301 false false 0xab89670335452301 0x79 0xbcac7c4535241202 false [7]
    h.p65 (by decide +kernel)

theorem end3575 (h : Pending) : Excludes 13 6 29 0x9c9a784656340201 :=
  shadow 0x9c9a784656340201 false false 0x201 0x78465634 0xac9c2a190c false [0]
    h.p0 (by decide +kernel)

theorem end3576 : Excludes 13 6 29 0x4bbc699a68785614132301 :=
  shadow 0x4bbc699a68785614132301 false false 0x455614132301 0x8a9a78 0xab9a8a796c57 false [6]
    f26 (by decide +kernel)

theorem end3577 : Excludes 13 6 29 0x4c7aab7989671445132301 :=
  shadow 0x4c7aab7989671445132301 false false 0x360335452301 0x8a9a78 0x9a897c674535241202 false [7]
    f20 (by decide +kernel)

theorem end3578 : Excludes 13 6 29 0x6a7aab7989671445132301 :=
  early ThreeLayers.validThirteen 0x6a7aab7989671445132301 0x7aab7989671445132301 0 (0x6a,24,24,true,[9]) (by decide +kernel)

theorem end3579 (h : Pending) : Excludes 13 6 29 0x4bbc9a784656341201 :=
  shadow 0x4bbc9a784656341201 true false 0x3656341201 0x9a78 0xbc6c4b3b true [6]
    h.p10 (by decide +kernel)

theorem end3580 (h : Pending) : Excludes 13 6 29 0x2b699a68785614132301 :=
  shadow 0x2b699a68785614132301 false true 0x32301 0x5889576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end3581 (h : Pending) : Excludes 13 6 29 0xbcab89671514132301 :=
  shadow 0xbcab89671514132301 true false 0x5114132301 0x8967 0x15 true [12]
    h.p15 (by decide +kernel)

theorem end3582 (h : Pending) : Excludes 13 6 29 0x6bab89671514132301 :=
  shadow 0x6bab89671514132301 true false 0x5114132301 0x8967 0xbc15 true [11]
    h.p15 (by decide +kernel)

theorem end3583 : Excludes 13 6 29 0x9a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a6a166aacbc9a3868785614132301 0x6a166aacbc9a3868785614132301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end3584 : Excludes 13 6 29 0x5a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5a6c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x5a,23,23,false,[]) (by decide +kernel)

theorem end3585 (h : Pending) : Excludes 13 6 29 0xa16699a68785614132301 :=
  shadow 0xa16699a68785614132301 true false 0x144656341201 0x818978 0xbcac7c685c493c2718 true [3]
    h.p22 (by decide +kernel)

theorem end3586 : Excludes 13 6 29 0x48acbc9a58576745022301 :=
  early ThreeLayers.validThirteen 0x48acbc9a58576745022301 0xacbc9a58576745022301 0 (0x48,22,22,true,[7]) (by decide +kernel)

theorem end3587 : Excludes 13 6 29 0x48acbc9a0558576745022301 :=
  early ThreeLayers.validThirteen 0x48acbc9a0558576745022301 0xacbc9a0558576745022301 0 (0x48,22,22,true,[7]) (by decide +kernel)

theorem end3589 : Excludes 13 6 29 0x28acbc9a0558576745022301 :=
  shadow 0x28acbc9a0558576745022301 false false 0x455614132301 0x8a9a78 0xbcab9c8b7c6c5b4c36241b0c false []
    f26 (by decide +kernel)

theorem end3590 (h : Pending) : Excludes 13 6 29 0x8a9a1778155614132301 :=
  shadow 0x8a9a1778155614132301 true false 0x155614132301 0x8917 0xbcac89 true [10]
    h.p31 (by decide +kernel)

theorem end3591 : Excludes 13 6 29 0x9a38688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9a38688c166aacbc9a68785614132301 0x38688c166aacbc9a68785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end3592 : Excludes 13 6 29 0xab38688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0xab38688c6a166aacbc9a68785614132301 0x38688c6a166aacbc9a68785614132301 0 (0xab,4,4,false,[]) (by decide +kernel)

theorem end3593 : Excludes 13 6 29 0x788c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x788c3a6a166aacbc9a68785614132301 0x8c3a6a166aacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end3594 : Excludes 13 6 29 0x1289576745022301 :=
  early ThreeLayers.validThirteen 0x1289576745022301 0x89576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end3595 : Excludes 13 6 29 0x476c34464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x476c34464a6a36166aacbc9a3868785614132301 0x6c34464a6a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end3596 : Excludes 13 6 29 0x476c464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x476c464a6a3a36166aacbc9a3868785614132301 0x6c464a6a3a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end3597 : Excludes 13 6 29 0x2b6c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end3598 : Excludes 13 6 29 0x246c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x246c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end3599 : Excludes 13 6 29 0x476c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x476c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end3600 : Excludes 13 6 29 0x2b6aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b6aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end3601 (h : Pending) : Excludes 13 6 29 0x574a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x574a6a6c36166aacbc9a3868785614132301 false true 0x201 0x79292b6242299bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end3602 (h : Pending) : Excludes 13 6 29 0x5b4a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x5b4a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x8a5a5b35155aab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end3603 : Excludes 13 6 29 0xbc288c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0xbc288c6b6a8a9a78462445022301 0x288c6b6a8a9a78462445022301 0 (0xbc,23,23,true,[12]) (by decide +kernel)

theorem end3605 : Excludes 13 6 29 0xbc088c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0xbc088c6b6a8a9a78462445022301 0x88c6b6a8a9a78462445022301 0 (0xbc,23,23,true,[12]) (by decide +kernel)

theorem end3607 (h : Pending) : Excludes 13 6 29 0x4538688c166aacbc9a68785614132301 :=
  shadow 0x4538688c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x37577b1559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end3608 : Excludes 13 6 29 0x476a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x476a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[7,10]) (by decide +kernel)

theorem end3609 : Excludes 13 6 29 0x474a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x474a6a6c3a36166aacbc9a3868785614132301 0x4a6a6c3a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[7]) (by decide +kernel)

theorem end3610 : Excludes 13 6 29 0x4b38688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b38688c6a166aacbc9a68785614132301 0x38688c6a166aacbc9a68785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end3611 : Excludes 13 6 29 0x4b688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b688c3a6a166aacbc9a68785614132301 0x688c3a6a166aacbc9a68785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end3612 (h : Pending) : Excludes 13 6 29 0x458c3a6a166aacbc9a68785614132301 :=
  shadow 0x458c3a6a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b39591559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end3613 : Excludes 13 6 29 0x4b38688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b38688c3a6a166aacbc9a68785614132301 0x38688c3a6a166aacbc9a68785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end3614 : Excludes 13 6 29 0x9b4838688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9b4838688c3a6a166aacbc9a68785614132301 0x4838688c3a6a166aacbc9a68785614132301 0 (0x9b,4,4,false,[]) (by decide +kernel)

theorem end3615 : Excludes 13 6 29 0x244a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x244a6a6c3a36166aacbc9a3868785614132301 0x4a6a6c3a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end3616 : Excludes 13 6 29 0x9b4a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9b4a3a6a166a3cacbc9a3868785614132301 0x4a3a6a166a3cacbc9a3868785614132301 0 (0x9b,0,1,false,[0]) (by decide +kernel)

theorem end3617 : Excludes 13 6 29 0x274a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x274a6a6c36166aacbc9a3868785614132301 0x4a6a6c36166aacbc9a3868785614132301 0 (0x27,2,3,false,[2]) (by decide +kernel)

theorem end3618 : Excludes 13 6 29 0x46c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46c36166aacbc9a3868785614132301 0x6c36166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end3619 : Excludes 13 6 29 0x5a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5a6c36166aacbc9a3868785614132301 0x6c36166aacbc9a3868785614132301 0 (0x5a,23,23,false,[]) (by decide +kernel)

theorem end3622 : Excludes 13 6 29 0x37166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37166aacbc9a3868785614132301 0x166aacbc9a3868785614132301 0 (0x37,16,16,false,[]) (by decide +kernel)

theorem end3623 (h : Pending) : Excludes 13 6 29 0x45166aacbc9a68785614132301 :=
  shadow 0x45166aacbc9a68785614132301 true false 0x9bab89576745132301 0x1559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end3624 (h : Pending) : Excludes 13 6 29 0x45166aacbc9a3868785614132301 :=
  shadow 0x45166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x155937 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end3625 (h : Pending) : Excludes 13 6 29 0x458c166aacbc9a68785614132301 :=
  shadow 0x458c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b1559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end3626 (h : Pending) : Excludes 13 6 29 0x354a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x354a6a6c36166aacbc9a3868785614132301 false true 0x201 0x79292b6242299bab896047465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end3627 (h : Pending) : Excludes 13 6 29 0x36088b6a8a9a78462445022301 :=
  shadow 0x36088b6a8a9a78462445022301 true false 0x2445131201 0x177a49798967 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end3628 (h : Pending) : Excludes 13 6 29 0x36288b6a8a9a78462445022301 :=
  shadow 0x36288b6a8a9a78462445022301 true false 0x2445131201 0x277a49798967 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end3629 (h : Pending) : Excludes 13 6 29 0x56088b6a8a9a78462445022301 :=
  shadow 0x56088b6a8a9a78462445022301 true false 0x568978462445022301 8 0xbcac9a7a true []
    h.p90 (by decide +kernel)

theorem end3630 : Excludes 13 6 29 0x476c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x476c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x47,16,4,false,[]) (by decide +kernel)

theorem end3631 : Excludes 13 6 29 0x47344a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47344a6a6c3a36166aacbc9a3868785614132301 0x344a6a6c3a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end3632 : Excludes 13 6 29 0x24344a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24344a6a6c3a36166aacbc9a3868785614132301 0x344a6a6c3a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end3633 : Excludes 13 6 29 0x46c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end3634 : Excludes 13 6 29 0x46a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end3635 : Excludes 13 6 29 0x23166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23166aacbc9a3868785614132301 0x166aacbc9a3868785614132301 0 (0x23,21,21,false,[]) (by decide +kernel)

theorem end3636 : Excludes 13 6 29 0x269a1778155614132301 :=
  early ThreeLayers.validThirteen 0x269a1778155614132301 0x9a1778155614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end3637 : Excludes 13 6 29 0x45bc699a68785614132301 :=
  shadow 0x45bc699a68785614132301 false false 0x455614132301 0x9a6878 0xbcab9c6c false [6]
    f26 (by decide +kernel)

theorem end3638 : Excludes 13 6 29 0x345bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x345bbc055bbc8c6b6a8a9a78462445022301 0x5bbc055bbc8c6b6a8a9a78462445022301 0 (0x34,0,0,false,[]) (by decide +kernel)

theorem end3639 : Excludes 13 6 29 0x269a78155614132301 :=
  early ThreeLayers.validThirteen 0x269a78155614132301 0x9a78155614132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end3640 (h : Pending) : Excludes 13 6 29 0x36ab89576745022301 :=
  shadow 0x36ab89576745022301 false true 0x32301 0x89675245 0xbcac9a8c7a6c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end3641 (h : Pending) : Excludes 13 6 29 0x5cbc699a68785614132301 :=
  shadow 0x5cbc699a68785614132301 true false 0x3656341201 0x499a4878 0xbc6b5c4b3c2b0b true [3]
    h.p10 (by decide +kernel)

theorem end3642 : Excludes 13 6 29 0x2bab89671514132301 :=
  early ThreeLayers.validThirteen 0x2bab89671514132301 0xab89671514132301 0 (0x2b,2,3,false,[1,2]) (by decide +kernel)

theorem end3643 : Excludes 13 6 29 0x3c088c6b6a8a9a78462445022301 :=
  shadow 0x3c088c6b6a8a9a78462445022301 false false 0x5414132301 0xaba38a688967 0x9a8c7c6a59483526170c false []
    f12 (by decide +kernel)

theorem end3644 : Excludes 13 6 29 0x3c288c6b6a8a9a78462445022301 :=
  shadow 0x3c288c6b6a8a9a78462445022301 false false 0x5414132301 0x61aba38a688967 0x9a8c7c6a59483526170c false [0]
    f12 (by decide +kernel)

theorem end3645 (h : Pending) : Excludes 13 6 29 0x5c9a784656340201 :=
  shadow 0x5c9a784656340201 false false 0x201 0x78564134 0xac9c897c695c2a190c false [0]
    h.p0 (by decide +kernel)

theorem end3646 (h : Pending) : Excludes 13 6 29 0xa89671445132301 :=
  shadow 0xa89671445132301 false true 0x201 0x78562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3647 : Excludes 13 6 29 0x2c89671514132301 :=
  early ThreeLayers.validThirteen 0x2c89671514132301 0x89671514132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end3648 (h : Pending) : Excludes 13 6 29 0x5cbc16699a68785614132301 :=
  shadow 0x5cbc16699a68785614132301 true false 0x3656341201 0x14499a4878 0xbc6b5c4b3c2b0b true [3]
    h.p10 (by decide +kernel)

theorem end3649 (h : Pending) : Excludes 13 6 29 0xa166aacbc9a3868785614132301 :=
  shadow 0xa166aacbc9a3868785614132301 true false 0x36671335452301 0x717a7989 0xbcac9c8c79675b4a39281703 true []
    h.p43 (by decide +kernel)

theorem end3650 (h : Pending) : Excludes 13 6 29 0x4bab89576745022301 :=
  shadow 0x4bab89576745022301 false true 0x32301 0x89276745 0xbc4535241a0c false [0]
    h.p1 (by decide +kernel)

theorem end3651 (h : Pending) : Excludes 13 6 29 0x9bab5889576745022301 :=
  shadow 0x9bab5889576745022301 false true 0x201 0x8a9a78355634 0xbc9c7a695c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end3652 : Excludes 13 6 29 0x5c088c6b6a8a9a78462445022301 :=
  shadow 0x5c088c6b6a8a9a78462445022301 false false 0x5414132301 0x61aba38a688967 0xac9c8a7a6a48392c1706 false [2]
    f12 (by decide +kernel)

theorem end3653 : Excludes 13 6 29 0x4a077a7989672445022301 :=
  shadow 0x4a077a7989672445022301 false false 0x2858576745022301 0 0xbcac8c796c594c392c190c false []
    f77 (by decide +kernel)

theorem end3654 : Excludes 13 6 29 0x2b38688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b38688c3a6a166aacbc9a68785614132301 0x38688c3a6a166aacbc9a68785614132301 0 (0x2b,4,4,false,[]) (by decide +kernel)

theorem end3655 : Excludes 13 6 29 0x6b3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b3a6a166a3cacbc9a3868785614132301 0x3a6a166a3cacbc9a3868785614132301 0 (0x6b,21,23,true,[10]) (by decide +kernel)

theorem end3656 : Excludes 13 6 29 0x2b3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b3a6a166a3cacbc9a3868785614132301 0x3a6a166a3cacbc9a3868785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end3657 (h : Pending) : Excludes 13 6 29 0x6b288b6a8a9a78462445022301 :=
  shadow 0x6b288b6a8a9a78462445022301 true false 0x698978462445022301 0x28 0xbcac9a7a true []
    h.p91 (by decide +kernel)

theorem end3658 : Excludes 13 6 29 0x488947672445022301 :=
  shadow 0x488947672445022301 false true 0x37670335452301 0 0xbcac9c8c7c6857473525180c false [0]
    f44 (by decide +kernel)

theorem end3659 (h : Pending) : Excludes 13 6 29 0x69892604466745022301 :=
  shadow 0x69892604466745022301 false true 0x3376735452301 0 0xbcac9c57453627180c false []
    h.p47 (by decide +kernel)

theorem end3660 (h : Pending) : Excludes 13 6 29 0x6b088b6a8a9a78462445022301 :=
  shadow 0x6b088b6a8a9a78462445022301 true false 0x698978462445022301 8 0xbcac9a7a true []
    h.p91 (by decide +kernel)

theorem end3661 : Excludes 13 6 29 0x4b6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b6a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[10,11]) (by decide +kernel)

theorem end3662 : Excludes 13 6 29 0x4b4a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b4a6a6c3a36166aacbc9a3868785614132301 0x4a6a6c3a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end3663 : Excludes 13 6 29 0x438688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x438688c6a166aacbc9a68785614132301 0x38688c6a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end3664 : Excludes 13 6 29 0x438688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x438688c166aacbc9a68785614132301 0x38688c166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end3665 : Excludes 13 6 29 0x2b4838688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2b4838688c3a6a166aacbc9a68785614132301 0x4838688c3a6a166aacbc9a68785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end3666 : Excludes 13 6 29 0x438688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x438688c3a6a166aacbc9a68785614132301 0x38688c3a6a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end3667 : Excludes 13 6 29 0x2b4a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4a6a6c36166aacbc9a3868785614132301 0x4a6a6c36166aacbc9a3868785614132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end3668 : Excludes 13 6 29 0x2b4a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2b4a3a6a166a3cacbc9a3868785614132301 0x4a3a6a166a3cacbc9a3868785614132301 0 (0x2b,2,2,false,[2]) (by decide +kernel)

theorem end3669 (h : Pending) : Excludes 13 6 29 0x6b088b8a9a78462445022301 :=
  shadow 0x6b088b8a9a78462445022301 true false 0x698978462445022301 8 0xbcac9a7a true [10]
    h.p91 (by decide +kernel)

theorem end3671 : Excludes 13 6 29 0x8b688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0x8b,4,4,false,[]) (by decide +kernel)

theorem end3674 : Excludes 13 6 29 0x788c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x788c6a166aacbc9a68785614132301 0x8c6a166aacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end3675 : Excludes 13 6 29 0x263a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x263a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (0x26,16,4,false,[]) (by decide +kernel)

theorem end3676 : Excludes 13 6 29 0x266c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x26,16,4,false,[]) (by decide +kernel)

theorem end3677 : Excludes 13 6 29 0x78688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x78688c166aacbc9a68785614132301 0x688c166aacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end3679 (h : Pending) : Excludes 13 6 29 0x2636166a3cacbc9a3868785614132301 :=
  shadow 0x2636166a3cacbc9a3868785614132301 false true 0x32301 0x535590b9bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end3681 : Excludes 13 6 29 0x788c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x788c166aacbc9a68785614132301 0x8c166aacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end3682 (h : Pending) : Excludes 13 6 29 0x9b3cacbc9a3868785614132301 :=
  shadow 0x9b3cacbc9a3868785614132301 false false 0x37576745132301 0x3aba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end3684 (h : Pending) : Excludes 13 6 29 0x268c363a166aacbc9a68785614132301 :=
  shadow 0x268c363a166aacbc9a68785614132301 false false 0x37576745132301 0xa1a591159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end3685 : Excludes 13 6 29 0x9a8c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9a8c166aacbc9a68785614132301 0x8c166aacbc9a68785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end3687 : Excludes 13 6 29 0xab688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0xab688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0xab,4,4,false,[]) (by decide +kernel)

theorem end3688 : Excludes 13 6 29 0x9a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9a6a166aacbc9a68785614132301 0x6a166aacbc9a68785614132301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end3690 : Excludes 13 6 29 0x26388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x26388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (0x26,16,4,false,[]) (by decide +kernel)

theorem end3691 : Excludes 13 6 29 0x9a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9a166aacbc9a68785614132301 0x166aacbc9a68785614132301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end3692 (h : Pending) : Excludes 13 6 29 0x13acbc9a58576745022301 :=
  shadow 0x13acbc9a58576745022301 false true 0x201 0x9bab8947465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3693 (h : Pending) : Excludes 13 6 29 0x9bacbc9a3868785614132301 :=
  shadow 0x9bacbc9a3868785614132301 false false 0x37576745132301 0xba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end3694 (h : Pending) : Excludes 13 6 29 0x57acbc9a3868785614132301 :=
  shadow 0x57acbc9a3868785614132301 false true 0x201 0x9bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end3695 : Excludes 13 6 29 0x355bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x355bbc055bbc8c6b6a8a9a78462445022301 0x5bbc055bbc8c6b6a8a9a78462445022301 0 (0x35,0,0,false,[]) (by decide +kernel)

theorem end3696 : Excludes 13 6 29 0x35bc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x35bc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x35,23,23,false,[]) (by decide +kernel)

theorem end3697 (h : Pending) : Excludes 13 6 29 0x798a9a784656340201 :=
  shadow 0x798a9a784656340201 false false 0x201 0x9878465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end3698 : Excludes 13 6 29 0x4bbc16699a68785614132301 :=
  shadow 0x4bbc16699a68785614132301 false false 0x455614132301 0x8a9a78 0xab9a8a796c571c false []
    f26 (by decide +kernel)

theorem end3699 : Excludes 13 6 29 0x8b8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b8a8c6a166aacbc9a68785614132301 0x8a8c6a166aacbc9a68785614132301 0 (0x8b,21,23,false,[]) (by decide +kernel)

theorem end3700 : Excludes 13 6 29 0x8b3a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b3a8a8c6a166aacbc9a68785614132301 0x3a8a8c6a166aacbc9a68785614132301 0 (0x8b,0,1,false,[0]) (by decide +kernel)

theorem end3701 : Excludes 13 6 29 0x26363a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x26363a8a688c6a166aacbc9a68785614132301 0x363a8a688c6a166aacbc9a68785614132301 0 (0x26,0,0,false,[0]) (by decide +kernel)

theorem end3703 : Excludes 13 6 29 0x2a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2a8a688c6a166aacbc9a68785614132301 0x8a688c6a166aacbc9a68785614132301 0 (0x2a,4,4,false,[]) (by decide +kernel)

theorem end3704 : Excludes 13 6 29 0xab8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0xab8a688c6a166aacbc9a68785614132301 0x8a688c6a166aacbc9a68785614132301 0 (0xab,4,4,false,[]) (by decide +kernel)

theorem end3709 : Excludes 13 6 29 0x28388c363a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x28388c363a166aacbc9a68785614132301 0x388c363a166aacbc9a68785614132301 0 (0x28,16,4,false,[]) (by decide +kernel)

theorem end3710 (h : Pending) : Excludes 13 6 29 0x288c363a166aacbc9a68785614132301 :=
  shadow 0x288c363a166aacbc9a68785614132301 false false 0x37576745132301 0xa1a591159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end3711 : Excludes 13 6 29 0x2a3aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a3aac6a3a36166aacbc9a3868785614132301 0x3aac6a3a36166aacbc9a3868785614132301 0 (0x2a,2,2,false,[2]) (by decide +kernel)

theorem end3712 : Excludes 13 6 29 0x2aac6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2aac6a3a36166aacbc9a3868785614132301 0xac6a3a36166aacbc9a3868785614132301 0 (0x2a,2,2,false,[2]) (by decide +kernel)

theorem end3713 : Excludes 13 6 29 0x2a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a3a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (0x2a,16,4,false,[]) (by decide +kernel)

theorem end3714 (h : Pending) : Excludes 13 6 29 0xa36166a3cacbc9a3868785614132301 :=
  shadow 0xa36166a3cacbc9a3868785614132301 true false 0x36671335452301 0x9171957a7989 0xbcac9c8c79675b4a39281703 true []
    h.p43 (by decide +kernel)

theorem end3716 : Excludes 13 6 29 0x2a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a6a3a36166a3cacbc9a3868785614132301 0x6a3a36166a3cacbc9a3868785614132301 0 (0x2a,0,1,false,[0]) (by decide +kernel)

theorem end3717 : Excludes 13 6 29 0xab6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab6a3a36166a3cacbc9a3868785614132301 0x6a3a36166a3cacbc9a3868785614132301 0 (0xab,20,20,true,[4,11]) (by decide +kernel)

theorem end3719 : Excludes 13 6 29 0x2a366a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a366a6c36166aacbc9a3868785614132301 0x366a6c36166aacbc9a3868785614132301 0 (0x2a,4,4,true,[10]) (by decide +kernel)

theorem end3720 : Excludes 13 6 29 0x4abc16699a68785614132301 :=
  shadow 0x4abc16699a68785614132301 false false 0x5414132301 0xab798967 0xbcac89786c56451c false []
    f12 (by decide +kernel)

theorem end3722 (h : Pending) : Excludes 13 6 29 0x79bc6a8a9a784656341201 :=
  shadow 0x79bc6a8a9a784656341201 false true 0x201 0xab689878465634 0xbcac9c897c1201 false [7]
    h.p0 (by decide +kernel)

theorem end3723 (h : Pending) : Excludes 13 6 29 0x79bc8a9a784656341201 :=
  shadow 0x79bc8a9a784656341201 false true 0x201 0xab9878465634 0xbcac9c897c1201 false [7]
    h.p0 (by decide +kernel)

theorem end3724 : Excludes 13 6 29 0x12acbc9a58576745022301 :=
  early ThreeLayers.validThirteen 0x12acbc9a58576745022301 0xacbc9a58576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end3725 : Excludes 13 6 29 0x18acbc9a0558576745022301 :=
  shadow 0x18acbc9a0558576745022301 false false 0x5414132301 0x9bab8967 0xbcac9c8c4c3726150c false []
    f12 (by decide +kernel)

theorem end3726 (h : Pending) : Excludes 13 6 29 0x1b6aacbc9a68785614132301 :=
  shadow 0x1b6aacbc9a68785614132301 true false 0x155614132301 0x8aa69a78 0x8c685b true [8]
    h.p31 (by decide +kernel)

theorem end3727 (h : Pending) : Excludes 13 6 29 0x1b6aacbc9a3868785614132301 :=
  shadow 0x1b6aacbc9a3868785614132301 true false 0x155614132301 0x8aa69a78 0x8c685b true []
    h.p31 (by decide +kernel)

theorem end3728 (h : Pending) : Excludes 13 6 29 0x1b8c6aacbc9a68785614132301 :=
  shadow 0x1b8c6aacbc9a68785614132301 true false 0x155614132301 0x8aa69a78 0x685b true []
    h.p31 (by decide +kernel)

theorem end3729 : Excludes 13 6 29 0x467aab7989671445132301 :=
  shadow 0x467aab7989671445132301 false false 0x36670335452301 0x7989 0xbcac7c4535241202 false [7]
    f42 (by decide +kernel)

theorem end3730 (h : Pending) : Excludes 13 6 29 0x6cbc16699a68785614132301 :=
  shadow 0x6cbc16699a68785614132301 false false 0x465641132301 0x8a9a78 0xab9a8a796c574c1c false []
    h.p25 (by decide +kernel)

theorem end3731 (h : Pending) : Excludes 13 6 29 0xac16699a68785614132301 :=
  shadow 0xac16699a68785614132301 true false 0x144656341201 0x818978 0x7c685c493c27180a true [3]
    h.p22 (by decide +kernel)

theorem end3732 (h : Pending) : Excludes 13 6 29 0x16ab6968785614132301 :=
  shadow 0x16ab6968785614132301 true false 0x155614132301 0x8967 0xbcac9a8c7a6a5a473c260a true [3]
    h.p31 (by decide +kernel)

theorem end3733 (h : Pending) : Excludes 13 6 29 0x16ab693868785614132301 :=
  shadow 0x16ab693868785614132301 false false 0x37576745132301 0x9a58 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end3734 (h : Pending) : Excludes 13 6 29 0x6a16699a68785614132301 :=
  shadow 0x6a16699a68785614132301 false false 0x4541132301 0x798967 0xbcac89786c564c1c false []
    h.p11 (by decide +kernel)

theorem end3735 (h : Pending) : Excludes 13 6 29 0x8a3c3b9bab8937576745132301 :=
  shadow 0x8a3c3b9bab8937576745132301 false false 0x37576745132301 0x3b39a989 0xbcac9a8c false [8]
    h.p53 (by decide +kernel)

theorem end3736 : Excludes 13 6 29 0x9a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a166aacbc9a3868785614132301 0x166aacbc9a3868785614132301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end3737 : Excludes 13 6 29 0x2a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a6c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x2a,16,4,false,[]) (by decide +kernel)

theorem end3738 : Excludes 13 6 29 0x2a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a6a6c3a36166aacbc9a3868785614132301 0x6a6c3a36166aacbc9a3868785614132301 0 (0x2a,0,1,false,[0]) (by decide +kernel)

theorem end3740 (h : Pending) : Excludes 13 6 29 0x8cbc9a0558576745022301 :=
  shadow 0x8cbc9a0558576745022301 true false 0x24341201 0x9a51577856 0xbc8c7c564b38271605 true [7]
    h.p8 (by decide +kernel)

theorem end3741 (h : Pending) : Excludes 13 6 29 0x8cbc9a58576745022301 :=
  shadow 0x8cbc9a58576745022301 true false 0x24341201 0x9a577856 0xbc8c7c564b38271605 true [7]
    h.p8 (by decide +kernel)

theorem end3744 (h : Pending) : Excludes 13 6 29 0x9bbc9a3868785614132301 :=
  shadow 0x9bbc9a3868785614132301 false false 0x37576745132301 0x9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end3745 (h : Pending) : Excludes 13 6 29 0x9bbc9a784656341201 :=
  shadow 0x9bbc9a784656341201 false true 0x201 0x9a78465634 0xbcab9c1201 false [9]
    h.p0 (by decide +kernel)

theorem end3747 (h : Pending) : Excludes 13 6 29 0x7cacbc9a0558576745022301 :=
  shadow 0x7cacbc9a0558576745022301 false false 0x37576745132301 0x1a89 0xab9c8a79685b4c39281b0c false []
    h.p53 (by decide +kernel)

theorem end3748 (h : Pending) : Excludes 13 6 29 0x1389576745022301 :=
  shadow 0x1389576745022301 false true 0x201 0x78465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3749 (h : Pending) : Excludes 13 6 29 0x28937576745132301 :=
  shadow 0x28937576745132301 false true 0x201 0x7806465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3750 : Excludes 13 6 29 0x8b688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b688c3a6a166aacbc9a68785614132301 0x688c3a6a166aacbc9a68785614132301 0 (0x8b,4,4,false,[]) (by decide +kernel)

theorem end3757 (h : Pending) : Excludes 13 6 29 0x39892604466745022301 :=
  shadow 0x39892604466745022301 false true 0x6376735452301 0 0xbcac9c57453627180c false []
    h.p48 (by decide +kernel)

theorem end3758 : Excludes 13 6 29 0x26363a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x26363a8a8c6a166aacbc9a68785614132301 0x363a8a8c6a166aacbc9a68785614132301 0 (0x26,0,0,false,[0]) (by decide +kernel)

theorem end3763 : Excludes 13 6 29 0x416699a68785614132301 :=
  early ThreeLayers.validThirteen 0x416699a68785614132301 0x16699a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end3765 (h : Pending) : Excludes 13 6 29 0x3816699a68785614132301 :=
  shadow 0x3816699a68785614132301 false false 0x37576745132301 0x18 0xbcac9c8c7c6c58481c false []
    h.p53 (by decide +kernel)

theorem end3766 (h : Pending) : Excludes 13 6 29 0x155c5b9bab893715576745132301 :=
  shadow 0x155c5b9bab893715576745132301 false false 0x37576745132301 0x5b9bab8915 0x5c1c false [1]
    h.p53 (by decide +kernel)

theorem end3767 : Excludes 13 6 29 0x12576745022301 :=
  early ThreeLayers.validThirteen 0x12576745022301 0x576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end3768 : Excludes 13 6 29 0x4b6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b6c3a36166aacbc9a3868785614132301 0x6c3a36166aacbc9a3868785614132301 0 (0x4b,16,4,false,[]) (by decide +kernel)

theorem end3769 (h : Pending) : Excludes 13 6 29 0x4638688c166aacbc9a68785614132301 :=
  shadow 0x4638688c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x37577b1559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end3770 : Excludes 13 6 29 0x4b344a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b344a6a6c3a36166aacbc9a3868785614132301 0x344a6a6c3a36166aacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end3773 (h : Pending) : Excludes 13 6 29 0x468c3a6a166aacbc9a68785614132301 :=
  shadow 0x468c3a6a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b39591559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end3777 : Excludes 13 6 29 0x6b4a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b4a3a6a166a3cacbc9a3868785614132301 0x4a3a6a166a3cacbc9a3868785614132301 0 (0x6b,0,1,false,[0]) (by decide +kernel)

theorem end3778 : Excludes 13 6 29 0x234a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x234a6a6c36166aacbc9a3868785614132301 0x4a6a6c36166aacbc9a3868785614132301 0 (0x23,16,4,false,[2]) (by decide +kernel)

theorem end3779 (h : Pending) : Excludes 13 6 29 0x346c36166aacbc9a3868785614132301 :=
  shadow 0x346c36166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x5b35155937 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end3780 : Excludes 13 6 29 0x8b38688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b38688c3a6a166aacbc9a68785614132301 0x38688c3a6a166aacbc9a68785614132301 0 (0x8b,4,4,false,[]) (by decide +kernel)

theorem end3782 : Excludes 13 6 29 0x28688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x28688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0x28,4,4,false,[]) (by decide +kernel)

theorem end3783 : Excludes 13 6 29 0x2a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2a688c6a166aacbc9a68785614132301 0x688c6a166aacbc9a68785614132301 0 (0x2a,4,4,false,[]) (by decide +kernel)

theorem end3784 : Excludes 13 6 29 0x288a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x288a688c6a166aacbc9a68785614132301 0x8a688c6a166aacbc9a68785614132301 0 (0x28,4,4,false,[]) (by decide +kernel)

theorem end3785 : Excludes 13 6 29 0x236a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x236a166aacbc9a3868785614132301 0x6a166aacbc9a3868785614132301 0 (0x23,21,21,false,[]) (by decide +kernel)

theorem end3786 : Excludes 13 6 29 0x2a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a6a166aacbc9a3868785614132301 0x6a166aacbc9a3868785614132301 0 (0x2a,2,3,false,[2]) (by decide +kernel)

theorem end3788 : Excludes 13 6 29 0x28363a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x28363a8a688c6a166aacbc9a68785614132301 0x363a8a688c6a166aacbc9a68785614132301 0 (0x28,16,16,false,[]) (by decide +kernel)

theorem end3789 : Excludes 13 6 29 0x264a6a3a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264a6a3a36166a3cacbc9a3868785614132301 0x4a6a3a36166a3cacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3790 : Excludes 13 6 29 0x365bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x365bbc055bbc8c6b6a8a9a78462445022301 0x5bbc055bbc8c6b6a8a9a78462445022301 0 (0x36,0,0,false,[]) (by decide +kernel)

theorem end3791 : Excludes 13 6 29 0x36055b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x36055b1cbc8c6b6a8a9a78462445022301 0x55b1cbc8c6b6a8a9a78462445022301 0 (0x36,23,23,false,[]) (by decide +kernel)

theorem end3792 : Excludes 13 6 29 0x36055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x36055bbc8c6b6a8a9a78462445022301 0x55bbc8c6b6a8a9a78462445022301 0 (0x36,23,23,true,[12]) (by decide +kernel)

theorem end3793 : Excludes 13 6 29 0x36bc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x36bc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x36,23,23,false,[]) (by decide +kernel)

theorem end3794 : Excludes 13 6 29 0x39055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x39055bbc8c6b6a8a9a78462445022301 0x55bbc8c6b6a8a9a78462445022301 0 (0x39,23,23,true,[12]) (by decide +kernel)

theorem end3795 : Excludes 13 6 29 0x395bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x395bbc055bbc8c6b6a8a9a78462445022301 0x5bbc055bbc8c6b6a8a9a78462445022301 0 (0x39,0,0,false,[]) (by decide +kernel)

theorem end3796 : Excludes 13 6 29 0x39055b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x39055b1cbc8c6b6a8a9a78462445022301 0x55b1cbc8c6b6a8a9a78462445022301 0 (0x39,23,23,false,[]) (by decide +kernel)

theorem end3797 : Excludes 13 6 29 0x39bc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x39bc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x39,23,23,false,[]) (by decide +kernel)

theorem end3798 : Excludes 13 6 29 0x35055b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x35055b1cbc8c6b6a8a9a78462445022301 0x55b1cbc8c6b6a8a9a78462445022301 0 (0x35,23,23,false,[]) (by decide +kernel)

theorem end3799 : Excludes 13 6 29 0x35055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x35055bbc8c6b6a8a9a78462445022301 0x55bbc8c6b6a8a9a78462445022301 0 (0x35,23,23,true,[12]) (by decide +kernel)

theorem end3800 : Excludes 13 6 29 0x34055b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x34055b1cbc8c6b6a8a9a78462445022301 0x55b1cbc8c6b6a8a9a78462445022301 0 (0x34,23,23,false,[]) (by decide +kernel)

theorem end3801 : Excludes 13 6 29 0x34055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x34055bbc8c6b6a8a9a78462445022301 0x55bbc8c6b6a8a9a78462445022301 0 (0x34,23,23,true,[12]) (by decide +kernel)

theorem end3802 : Excludes 13 6 29 0x34bc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x34bc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x34,23,23,false,[]) (by decide +kernel)

theorem end3803 : Excludes 13 6 29 0x45bc16699a68785614132301 :=
  shadow 0x45bc16699a68785614132301 false false 0x455614132301 0x9a6878 0xbcab9c6c1c false []
    f26 (by decide +kernel)

theorem end3804 : Excludes 13 6 29 0x264a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264a6a6c3a36166aacbc9a3868785614132301 0x4a6a6c3a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3805 : Excludes 13 6 29 0x283a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x283a8a688c6a166aacbc9a68785614132301 0x3a8a688c6a166aacbc9a68785614132301 0 (0x28,2,2,false,[2]) (by decide +kernel)

theorem end3806 : Excludes 13 6 29 0x23688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x23688c3a6a166aacbc9a68785614132301 0x688c3a6a166aacbc9a68785614132301 0 (0x23,4,4,false,[]) (by decide +kernel)

theorem end3807 : Excludes 13 6 29 0x2338688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2338688c6a166aacbc9a68785614132301 0x38688c6a166aacbc9a68785614132301 0 (0x23,4,4,false,[]) (by decide +kernel)

theorem end3808 : Excludes 13 6 29 0x2338688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2338688c3a6a166aacbc9a68785614132301 0x38688c3a6a166aacbc9a68785614132301 0 (0x23,4,4,false,[]) (by decide +kernel)

theorem end3809 : Excludes 13 6 29 0x28363a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x28363a8a8c6a166aacbc9a68785614132301 0x363a8a8c6a166aacbc9a68785614132301 0 (0x28,16,16,false,[]) (by decide +kernel)

theorem end3810 : Excludes 13 6 29 0x23688c3a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x23688c3a166aacbc9a68785614132301 0x688c3a166aacbc9a68785614132301 0 (0x23,2,3,false,[2]) (by decide +kernel)

theorem end3811 : Excludes 13 6 29 0x236aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x236aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end3812 : Excludes 13 6 29 0x264a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x264a6a36166a3cacbc9a3868785614132301 0x4a6a36166a3cacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3813 : Excludes 13 6 29 0x236a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x236a166a3cacbc9a3868785614132301 0x6a166a3cacbc9a3868785614132301 0 (0x23,2,3,false,[2]) (by decide +kernel)

theorem end3814 : Excludes 13 6 29 0x233a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x233a6a166a3cacbc9a3868785614132301 0x3a6a166a3cacbc9a3868785614132301 0 (0x23,2,3,false,[2]) (by decide +kernel)

theorem end3815 : Excludes 13 6 29 0x3b088b8a9a78462445022301 :=
  shadow 0x3b088b8a9a78462445022301 false false 0x5414132301 0x8a688967 0xbc9a8c7c6a59483526170c false []
    f12 (by decide +kernel)

theorem end3816 : Excludes 13 6 29 0x3b088b6a8a9a78462445022301 :=
  shadow 0x3b088b6a8a9a78462445022301 false false 0x5414132301 0xa38a688967 0xbc9a8c7c6a59483526170c false []
    f12 (by decide +kernel)

theorem end3817 (h : Pending) : Excludes 13 6 29 0x5b16699a68785614132301 :=
  shadow 0x5b16699a68785614132301 false true 0x201 0x42288947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end3818 : Excludes 13 6 29 0x2c1778155614132301 :=
  early ThreeLayers.validThirteen 0x2c1778155614132301 0x1778155614132301 0 (0x2c,2,3,false,[2]) (by decide +kernel)

theorem end3819 (h : Pending) : Excludes 13 6 29 0x5b699a68785614132301 :=
  shadow 0x5b699a68785614132301 false true 0x201 0x288947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end3820 : Excludes 13 6 29 0x28688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x28688c3a6a166aacbc9a68785614132301 0x688c3a6a166aacbc9a68785614132301 0 (0x28,4,4,false,[]) (by decide +kernel)

theorem end3821 : Excludes 13 6 29 0x2a38688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2a38688c6a166aacbc9a68785614132301 0x38688c6a166aacbc9a68785614132301 0 (0x2a,4,4,false,[]) (by decide +kernel)

theorem end3822 : Excludes 13 6 29 0x8bacbc9a58576745022301 :=
  shadow 0x8bacbc9a58576745022301 false false 0x455614132301 0xa69a78 0x8c78675b4c38271b0c false [0]
    f26 (by decide +kernel)

theorem end3823 : Excludes 13 6 29 0x8bacbc9a0558576745022301 :=
  shadow 0x8bacbc9a0558576745022301 false false 0x455614132301 0xa69a78 0x8c78675b4c38271b0c false []
    f26 (by decide +kernel)

theorem end3824 (h : Pending) : Excludes 13 6 29 0x2989466745022301 :=
  shadow 0x2989466745022301 false true 0x32301 0x466745 0xbcac9c23180c false [0]
    h.p1 (by decide +kernel)

theorem end3825 (h : Pending) : Excludes 13 6 29 0x298904466745022301 :=
  shadow 0x298904466745022301 false true 0x32301 0x466745 0xbcac9c23180c false []
    h.p1 (by decide +kernel)

theorem end3829 : Excludes 13 6 29 0x5b088b6a8a9a78462445022301 :=
  shadow 0x5b088b6a8a9a78462445022301 false false 0x5414132301 0x61a38a688967 0xbcac9c8a7a6a48392c1706 false [2]
    f12 (by decide +kernel)

theorem end3831 : Excludes 13 6 29 0x289a1778155614132301 :=
  early ThreeLayers.validThirteen 0x289a1778155614132301 0x9a1778155614132301 0 (0x28,2,3,false,[2]) (by decide +kernel)

theorem end3832 : Excludes 13 6 29 0x2a9a78155614132301 :=
  early ThreeLayers.validThirteen 0x2a9a78155614132301 0x9a78155614132301 0 (0x2a,2,3,false,[1,2]) (by decide +kernel)

theorem end3833 : Excludes 13 6 29 0x2a9a1778155614132301 :=
  early ThreeLayers.validThirteen 0x2a9a1778155614132301 0x9a1778155614132301 0 (0x2a,2,3,false,[2]) (by decide +kernel)

theorem end3834 : Excludes 13 6 29 0x28688c3a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x28688c3a166aacbc9a68785614132301 0x688c3a166aacbc9a68785614132301 0 (0x28,2,3,false,[2]) (by decide +kernel)

theorem end3835 : Excludes 13 6 29 0x2a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a6a166a3cacbc9a3868785614132301 0x6a166a3cacbc9a3868785614132301 0 (0x2a,2,3,false,[2]) (by decide +kernel)

theorem end3837 : Excludes 13 6 29 0x9a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9a8c6a166aacbc9a68785614132301 0x8c6a166aacbc9a68785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end3838 : Excludes 13 6 29 0x288c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x288c6a166aacbc9a68785614132301 0x8c6a166aacbc9a68785614132301 0 (0x28,2,3,false,[2]) (by decide +kernel)

theorem end3839 : Excludes 13 6 29 0x28688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x28688c166aacbc9a68785614132301 0x688c166aacbc9a68785614132301 0 (0x28,2,3,false,[2]) (by decide +kernel)

theorem end3840 : Excludes 13 6 29 0x2338688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2338688c166aacbc9a68785614132301 0x38688c166aacbc9a68785614132301 0 (0x23,2,3,false,[2]) (by decide +kernel)

theorem end3841 (h : Pending) : Excludes 13 6 29 0x23166a3cacbc9a3868785614132301 :=
  shadow 0x23166a3cacbc9a3868785614132301 false true 0x32301 0x35590b9bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end3842 : Excludes 13 6 29 0x2a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2a8c6a166aacbc9a68785614132301 0x8c6a166aacbc9a68785614132301 0 (0x2a,2,3,false,[2]) (by decide +kernel)

theorem end3845 : Excludes 13 6 29 0x2a688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2a688c166aacbc9a68785614132301 0x688c166aacbc9a68785614132301 0 (0x2a,2,3,false,[2]) (by decide +kernel)

theorem end3846 : Excludes 13 6 29 0x2a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2a6a166aacbc9a68785614132301 0x6a166aacbc9a68785614132301 0 (0x2a,2,3,false,[2]) (by decide +kernel)

theorem end3847 : Excludes 13 6 29 0x8b8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b8a688c6a166aacbc9a68785614132301 0x8a688c6a166aacbc9a68785614132301 0 (0x8b,4,4,false,[]) (by decide +kernel)

theorem end3848 : Excludes 13 6 29 0x284a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x284a8a688c6a166aacbc9a68785614132301 0x4a8a688c6a166aacbc9a68785614132301 0 (0x28,2,2,false,[2]) (by decide +kernel)

theorem end3849 : Excludes 13 6 29 0x8b3a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b3a8a688c6a166aacbc9a68785614132301 0x3a8a688c6a166aacbc9a68785614132301 0 (0x8b,4,4,false,[]) (by decide +kernel)

theorem end3850 (h : Pending) : Excludes 13 6 29 0xa166aacbc9a68785614132301 :=
  shadow 0xa166aacbc9a68785614132301 true false 0x36671335452301 0x717a7989 0xbcac9c8c79675b4a39281703 true [8]
    h.p43 (by decide +kernel)

theorem end3851 : Excludes 13 6 29 0x283a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x283a8a8c6a166aacbc9a68785614132301 0x3a8a8c6a166aacbc9a68785614132301 0 (0x28,2,2,false,[2]) (by decide +kernel)

theorem end3852 : Excludes 13 6 29 0x233a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x233a6a166aacbc9a68785614132301 0x3a6a166aacbc9a68785614132301 0 (0x23,2,3,false,[2]) (by decide +kernel)

theorem end3853 : Excludes 13 6 29 0x238c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x238c3a6a166aacbc9a68785614132301 0x8c3a6a166aacbc9a68785614132301 0 (0x23,2,3,false,[2]) (by decide +kernel)

theorem end3854 : Excludes 13 6 29 0x234838688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x234838688c3a6a166aacbc9a68785614132301 0x4838688c3a6a166aacbc9a68785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end3855 : Excludes 13 6 29 0x284a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x284a8a8c6a166aacbc9a68785614132301 0x4a8a8c6a166aacbc9a68785614132301 0 (0x28,2,2,false,[2]) (by decide +kernel)

theorem end3856 : Excludes 13 6 29 0x288a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x288a8c6a166aacbc9a68785614132301 0x8a8c6a166aacbc9a68785614132301 0 (0x28,2,3,false,[2]) (by decide +kernel)

theorem end3857 : Excludes 13 6 29 0x38055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x38055bbc8c6b6a8a9a78462445022301 0x55bbc8c6b6a8a9a78462445022301 0 (0x38,23,23,true,[12]) (by decide +kernel)

theorem end3858 : Excludes 13 6 29 0x385bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x385bbc055bbc8c6b6a8a9a78462445022301 0x5bbc055bbc8c6b6a8a9a78462445022301 0 (0x38,0,0,false,[]) (by decide +kernel)

theorem end3859 : Excludes 13 6 29 0x38055b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x38055b1cbc8c6b6a8a9a78462445022301 0x55b1cbc8c6b6a8a9a78462445022301 0 (0x38,23,23,false,[]) (by decide +kernel)

theorem end3860 : Excludes 13 6 29 0x38bc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x38bc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x38,23,23,false,[]) (by decide +kernel)

theorem end3861 (h : Pending) : Excludes 13 6 29 0x238c3a166aacbc9a68785614132301 :=
  shadow 0x238c3a166aacbc9a68785614132301 false false 0x37576745132301 0xa591159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end3862 : Excludes 13 6 29 0x234a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x234a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end3863 : Excludes 13 6 29 0x234a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x234a3a6a166a3cacbc9a3868785614132301 0x4a3a6a166a3cacbc9a3868785614132301 0 (0x23,2,2,false,[2]) (by decide +kernel)

theorem end3864 (h : Pending) : Excludes 13 6 29 0x288c166aacbc9a68785614132301 :=
  shadow 0x288c166aacbc9a68785614132301 false false 0x37576745132301 0x91159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end3866 (h : Pending) : Excludes 13 6 29 0xa8c166aacbc9a68785614132301 :=
  shadow 0xa8c166aacbc9a68785614132301 true false 0x36671335452301 0x717a7989 0xab9b8b79675b4a39281703 true []
    h.p43 (by decide +kernel)

theorem end3867 (h : Pending) : Excludes 13 6 29 0xacbc16699a68785614132301 :=
  shadow 0xacbc16699a68785614132301 false true 0x201 0x9bab8947465634 0xbcab8b7a67584736251c03 false []
    h.p0 (by decide +kernel)

theorem end3868 (h : Pending) : Excludes 13 6 29 0x5a16699a68785614132301 :=
  shadow 0x5a16699a68785614132301 true false 0x3656341201 0x14454878 0xbcac9c695c493c2909 true [3]
    h.p10 (by decide +kernel)

theorem end3869 : Excludes 13 6 29 0x288c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x288c3a6a166aacbc9a68785614132301 0x8c3a6a166aacbc9a68785614132301 0 (0x28,2,3,false,[2]) (by decide +kernel)

theorem end3870 : Excludes 13 6 29 0x2a38688c166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2a38688c166aacbc9a68785614132301 0x38688c166aacbc9a68785614132301 0 (0x2a,2,3,false,[2]) (by decide +kernel)

theorem end3871 : Excludes 13 6 29 0x2838688c3a6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2838688c3a6a166aacbc9a68785614132301 0x38688c3a6a166aacbc9a68785614132301 0 (0x28,4,4,false,[]) (by decide +kernel)

theorem end3872 (h : Pending) : Excludes 13 6 29 0x356889672445022301 :=
  shadow 0x356889672445022301 true false 0x13340201 0x577856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end3874 (h : Pending) : Excludes 13 6 29 0x35892604466745022301 :=
  shadow 0x35892604466745022301 false true 0x201 0x7835155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end3876 : Excludes 13 6 29 0x9b5bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x9b5bbc055bbc8c6b6a8a9a78462445022301 0x5bbc055bbc8c6b6a8a9a78462445022301 0 (0x9b,0,0,false,[]) (by decide +kernel)

theorem end3882 : Excludes 13 6 29 0x3bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x3bbc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x3b,20,20,true,[11]) (by decide +kernel)

theorem end3884 : Excludes 13 6 29 0x9bbc055bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x9bbc055bbc8c6b6a8a9a78462445022301 0xbc055bbc8c6b6a8a9a78462445022301 0 (0x9b,20,20,false,[]) (by decide +kernel)

theorem end3885 (h : Pending) : Excludes 13 6 29 0x13576745022301 :=
  shadow 0x13576745022301 false true 0x201 0x465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3886 (h : Pending) : Excludes 13 6 29 0x237576745132301 :=
  shadow 0x237576745132301 false true 0x201 0x6465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3887 (h : Pending) : Excludes 13 6 29 0x8a9a0558576745022301 :=
  shadow 0x8a9a0558576745022301 true false 0x24341201 0x51577856 0xbcac9c8c7c564938271605 true [7]
    h.p8 (by decide +kernel)

theorem end3888 (h : Pending) : Excludes 13 6 29 0x8cbc04488a9a784656340201 :=
  shadow 0x8cbc04488a9a784656340201 true false 0x488a9a784656340201 4 0 true [12]
    h.p84 (by decide +kernel)

theorem end3889 (h : Pending) : Excludes 13 6 29 0x796a8a9a784656341201 :=
  shadow 0x796a8a9a784656341201 false true 0x201 0x689878465634 0xbcac9c897c1201 false [7]
    h.p0 (by decide +kernel)

theorem end3890 (h : Pending) : Excludes 13 6 29 0x798a9a784656341201 :=
  shadow 0x798a9a784656341201 false true 0x201 0x9878465634 0xbcac9c897c1201 false [7]
    h.p0 (by decide +kernel)

theorem end3891 : Excludes 13 6 29 0x2a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x2a8a8c6a166aacbc9a68785614132301 0x8a8c6a166aacbc9a68785614132301 0 (0x2a,0,1,false,[0]) (by decide +kernel)

theorem end3892 : Excludes 13 6 29 0xab8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0xab8a8c6a166aacbc9a68785614132301 0x8a8c6a166aacbc9a68785614132301 0 (0xab,20,20,true,[4,11]) (by decide +kernel)

theorem end3896 : Excludes 13 6 29 0x4c16699a68785614132301 :=
  shadow 0x4c16699a68785614132301 false false 0x5414132301 0x798967 0x89786c56451c false []
    f12 (by decide +kernel)

theorem end3897 : Excludes 13 6 29 0x4516699a68785614132301 :=
  shadow 0x4516699a68785614132301 false false 0x455614132301 0x6878 0xbcac9c6c1c false []
    f26 (by decide +kernel)

theorem end3898 (h : Pending) : Excludes 13 6 29 0x343a6a166aacbc9a68785614132301 :=
  shadow 0x343a6a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x39591559 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end3899 (h : Pending) : Excludes 13 6 29 0x346a166a3cacbc9a3868785614132301 :=
  shadow 0x346a166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x5915593b37 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end3900 (h : Pending) : Excludes 13 6 29 0x466a6c36166aacbc9a3868785614132301 :=
  shadow 0x466a6c36166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x595b35155937 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end3903 (h : Pending) : Excludes 13 6 29 0x34688c3a166aacbc9a68785614132301 :=
  shadow 0x34688c3a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x577b391559 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end3907 (h : Pending) : Excludes 13 6 29 0x4a166aacbc9a68785614132301 :=
  shadow 0x4a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x1559 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end3908 : Excludes 13 6 29 0x24344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end3909 : Excludes 13 6 29 0x47344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end3910 (h : Pending) : Excludes 13 6 29 0x488c6a166aacbc9a68785614132301 :=
  shadow 0x488c6a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b591559 0xbcac9c8c675747 true [8]
    h.p109 (by decide +kernel)

theorem end3912 : Excludes 13 6 29 0x4b6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b6a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[10,11]) (by decide +kernel)

theorem end3913 : Excludes 13 6 29 0x4bac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4bac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end3914 : Excludes 13 6 29 0x476a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x476a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[7,10]) (by decide +kernel)

theorem end3915 : Excludes 13 6 29 0x47ac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47ac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[7]) (by decide +kernel)

theorem end3916 (h : Pending) : Excludes 13 6 29 0x463a166aacbc9a68785614132301 :=
  shadow 0x463a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x391559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end3917 (h : Pending) : Excludes 13 6 29 0x46688c3a166aacbc9a68785614132301 :=
  shadow 0x46688c3a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x577b391559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end3918 (h : Pending) : Excludes 13 6 29 0x456a6c36166aacbc9a3868785614132301 :=
  shadow 0x456a6c36166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x595b35155937 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end3919 (h : Pending) : Excludes 13 6 29 0x496a6c36166aacbc9a3868785614132301 :=
  shadow 0x496a6c36166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x595b35155937 0xbcac9c78685848 true [9]
    h.p109 (by decide +kernel)

theorem end3920 : Excludes 13 6 29 0x4b4a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b4a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end3921 : Excludes 13 6 29 0x474a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x474a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[7]) (by decide +kernel)

theorem end3922 : Excludes 13 6 29 0x12599bab89576745022301 :=
  early ThreeLayers.validThirteen 0x12599bab89576745022301 0x599bab89576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end3923 : Excludes 13 6 29 0x1205599bab89576745022301 :=
  early ThreeLayers.validThirteen 0x1205599bab89576745022301 0x5599bab89576745022301 0 (0x12,2,2,false,[]) (by decide +kernel)

theorem end3924 (h : Pending) : Excludes 13 6 29 0x3438688c166aacbc9a68785614132301 :=
  shadow 0x3438688c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x37577b1559 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end3928 (h : Pending) : Excludes 13 6 29 0x348c3a6a166aacbc9a68785614132301 :=
  shadow 0x348c3a6a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b39591559 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end3929 (h : Pending) : Excludes 13 6 29 0x1204488a9a784656340201 :=
  shadow 0x1204488a9a784656340201 true false 0x4878465634120201 4 0xbcac796c5739 true [6]
    h.p66 (by decide +kernel)

theorem end3930 (h : Pending) : Excludes 13 6 29 0x9a16699a68785614132301 :=
  shadow 0x9a16699a68785614132301 true false 0x23131201 0x5158576745 0xbcac8c7869594837261504 true [8]
    h.p6 (by decide +kernel)

theorem end3932 : Excludes 13 6 29 0x47344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end3935 : Excludes 13 6 29 0x6b464a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b464a6a36166a3cacbc9a3868785614132301 0x464a6a36166a3cacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end3937 : Excludes 13 6 29 0x67464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67464a6a3a36166aacbc9a3868785614132301 0x464a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end3938 : Excludes 13 6 29 0x4b344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b344a3a6a166aacbc9a3868785614132301 0x344a3a6a166aacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end3939 (h : Pending) : Excludes 13 6 29 0x46363a166aacbc9a68785614132301 :=
  shadow 0x46363a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x35391559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end3942 (h : Pending) : Excludes 13 6 29 0x4a36166aacbc9a3868785614132301 :=
  shadow 0x4a36166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x35155937 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end3943 (h : Pending) : Excludes 13 6 29 0x4a688c166aacbc9a68785614132301 :=
  shadow 0x4a688c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x577b1559 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end3945 : Excludes 13 6 29 0x6b464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b464a6a3a36166aacbc9a3868785614132301 0x464a6a3a36166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end3946 : Excludes 13 6 29 0x4b344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end3947 : Excludes 13 6 29 0x49a1778155614132301 :=
  early ThreeLayers.validThirteen 0x49a1778155614132301 0x9a1778155614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end3948 (h : Pending) : Excludes 13 6 29 0x36ab5989576745022301 :=
  shadow 0x36ab5989576745022301 false true 0x32301 0x8957675245 0xbcac9a8c7a6c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end3949 (h : Pending) : Excludes 13 6 29 0x1aab8925576745130201 :=
  shadow 0x1aab8925576745130201 false true 0x32301 0x8925576745 0xbcac1c03 false [1]
    h.p1 (by decide +kernel)

theorem end3950 (h : Pending) : Excludes 13 6 29 0x68ab8925576745130201 :=
  shadow 0x68ab8925576745130201 false false 0x201 0x9a7825564513 0xbcac9c8c7c6c false [6]
    h.p0 (by decide +kernel)

theorem end3951 (h : Pending) : Excludes 13 6 29 0x49ab8915576745022301 :=
  shadow 0x49ab8915576745022301 false true 0x32301 0x9a82276745 0xbcac9c453524180c false [0]
    h.p1 (by decide +kernel)

theorem end3952 (h : Pending) : Excludes 13 6 29 0x579a7814465634120201 :=
  shadow 0x579a7814465634120201 false false 0x201 0x896714453412 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end3953 (h : Pending) : Excludes 13 6 29 0x5abc9a48784656340201 :=
  shadow 0x5abc9a48784656340201 false false 0x201 0xab8947674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end3954 (h : Pending) : Excludes 13 6 29 0xacab8925576745130201 :=
  shadow 0xacab8925576745130201 false true 0x32301 0x8925576745 0xbcac03 false [10]
    h.p1 (by decide +kernel)

theorem end3955 (h : Pending) : Excludes 13 6 29 0x7c9a7814465634120201 :=
  shadow 0x7c9a7814465634120201 false false 0x201 0x9a3668785634 0x8c7c6857463524130c false [0]
    h.p0 (by decide +kernel)

theorem end3956 : Excludes 13 6 29 0x37ab89474656340201 :=
  early ThreeLayers.validThirteen 0x37ab89474656340201 0xab89474656340201 0 (0x37,21,21,true,[6]) (by decide +kernel)

theorem end3957 : Excludes 13 6 29 0x78bc488a9a784656340201 :=
  early ThreeLayers.validThirteen 0x78bc488a9a784656340201 0xbc488a9a784656340201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end3958 : Excludes 13 6 29 0x67464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end3959 : Excludes 13 6 29 0x6b464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end3960 : Excludes 13 6 29 0x26464a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26464a6a6c36166aacbc9a3868785614132301 0x464a6a6c36166aacbc9a3868785614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end3961 : Excludes 13 6 29 0x4b344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b344a3a6a166a3cacbc9a3868785614132301 0x344a3a6a166a3cacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end3962 : Excludes 13 6 29 0x676c464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676c464a6a3a36166aacbc9a3868785614132301 0x6c464a6a3a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end3963 : Excludes 13 6 29 0x474c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x474c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x47,20,20,false,[]) (by decide +kernel)

theorem end3964 : Excludes 13 6 29 0x6b464a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b464a8a8c6a166aacbc9a68785614132301 0x464a8a8c6a166aacbc9a68785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end3965 : Excludes 13 6 29 0x6b464a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b464a6a6c36166aacbc9a3868785614132301 0x464a6a6c36166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end3966 : Excludes 13 6 29 0x24344a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24344a3a6a166a3cacbc9a3868785614132301 0x344a3a6a166a3cacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end3968 : Excludes 13 6 29 0x6b6c464a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b6c464a6a3a36166aacbc9a3868785614132301 0x6c464a6a3a36166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end3969 : Excludes 13 6 29 0x26464a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x26464a8a8c6a166aacbc9a68785614132301 0x464a8a8c6a166aacbc9a68785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3970 : Excludes 13 6 29 0x6b4a6a3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b4a6a3a36166aacbc9a3868785614132301 0x4a6a3a36166aacbc9a3868785614132301 0 (0x6b,21,21,false,[]) (by decide +kernel)

theorem end3971 : Excludes 13 6 29 0x26464a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26464a3a6a166aacbc9a3868785614132301 0x464a3a6a166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3972 : Excludes 13 6 29 0x24344a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24344a6a36166aacbc9a3868785614132301 0x344a6a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end3973 : Excludes 13 6 29 0x26464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x26464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end3974 : Excludes 13 6 29 0x6b464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end3975 : Excludes 13 6 29 0x67464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x67464a6a36166aacbc9a3868785614132301 0x464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end3976 (h : Pending) : Excludes 13 6 29 0x343a166aacbc9a68785614132301 :=
  shadow 0x343a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x391559 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end3977 : Excludes 13 6 29 0x4b344a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b344a6a36166a3cacbc9a3868785614132301 0x344a6a36166a3cacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end3979 : Excludes 13 6 29 0x28484a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x28484a8a8c6a166aacbc9a68785614132301 0x484a8a8c6a166aacbc9a68785614132301 0 (0x28,2,2,false,[2]) (by decide +kernel)

theorem end3980 : Excludes 13 6 29 0x8b484a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b484a8a8c6a166aacbc9a68785614132301 0x484a8a8c6a166aacbc9a68785614132301 0 (0x8b,20,20,false,[]) (by decide +kernel)

theorem end3984 : Excludes 13 6 29 0x8b4a8a688c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b4a8a688c6a166aacbc9a68785614132301 0x4a8a688c6a166aacbc9a68785614132301 0 (0x8b,4,4,false,[]) (by decide +kernel)

theorem end3986 (h : Pending) : Excludes 13 6 29 0x8a5c5b9bab8915576745132301 :=
  shadow 0x8a5c5b9bab8915576745132301 true false 0x488a9a784656340201 0x8b 0xbc897a69584736251403 true []
    h.p84 (by decide +kernel)

theorem end3987 (h : Pending) : Excludes 13 6 29 0x8a5c5b9bab893715576745132301 :=
  shadow 0x8a5c5b9bab893715576745132301 false false 0x37576745132301 0x5b59a98915 0xbcac9a8c false [8]
    h.p53 (by decide +kernel)

theorem end3988 (h : Pending) : Excludes 13 6 29 0x9bbc288a9a78144656340201 :=
  shadow 0x9bbc288a9a78144656340201 false false 0x201 0xab28897814465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end3989 : Excludes 13 6 29 0x243aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x243aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x24,16,16,false,[]) (by decide +kernel)

theorem end3990 (h : Pending) : Excludes 13 6 29 0x36ab055989576745022301 :=
  shadow 0x36ab055989576745022301 false true 0x32301 0x8957675245 0xbcac9a8c7a6c2a1a0c false []
    h.p1 (by decide +kernel)

theorem end3991 (h : Pending) : Excludes 13 6 29 0x38ab055989576745022301 :=
  shadow 0x38ab055989576745022301 false true 0x32301 0x8952576745 0xbcac9a8c2a1a0c false []
    h.p1 (by decide +kernel)

theorem end3992 : Excludes 13 6 29 0x29ab188916671545132301 :=
  early ThreeLayers.validThirteen 0x29ab188916671545132301 0xab188916671545132301 0 (0x29,2,3,false,[2]) (by decide +kernel)

theorem end3993 (h : Pending) : Excludes 13 6 29 0x49ab188916671545132301 :=
  shadow 0x49ab188916671545132301 true false 0x16671335452301 0x9a18 0xbcac9c352402 true [9]
    h.p38 (by decide +kernel)

theorem end3995 : Excludes 13 6 29 0x78bc04488a9a784656340201 :=
  early ThreeLayers.validThirteen 0x78bc04488a9a784656340201 0xbc04488a9a784656340201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end3996 (h : Pending) : Excludes 13 6 29 0x15ab055989576745022301 :=
  shadow 0x15ab055989576745022301 false false 0x17671545132301 0x89 0xbcac9a8c7a574c3a260c false []
    h.p52 (by decide +kernel)

theorem end3997 (h : Pending) : Excludes 13 6 29 0x579a68785624130201 :=
  shadow 0x579a68785624130201 false false 0x201 0x8976562413 0xbcac9c8c7c675c false [5]
    h.p0 (by decide +kernel)

theorem end3998 (h : Pending) : Excludes 13 6 29 0x139a58576745022301 :=
  shadow 0x139a58576745022301 false true 0x201 0x8947465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end3999 (h : Pending) : Excludes 13 6 29 0x579a3868785614132301 :=
  shadow 0x579a3868785614132301 false true 0x201 0x896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end4000 : Excludes 13 6 29 0x469a1778155614132301 :=
  shadow 0x469a1778155614132301 false false 0x5414132301 0x8967 0xbcac9c8c7c6c5c451c false []
    f12 (by decide +kernel)

theorem end4002 : Excludes 13 6 29 0x199a7814465634120201 :=
  early ThreeLayers.validThirteen 0x199a7814465634120201 0x9a7814465634120201 0 (0x19,0,1,false,[0,1]) (by decide +kernel)

theorem end4003 : Excludes 13 6 29 0x49a78155614132301 :=
  early ThreeLayers.validThirteen 0x49a78155614132301 0x9a78155614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end4004 : Excludes 13 6 29 0x129a58576745022301 :=
  early ThreeLayers.validThirteen 0x129a58576745022301 0x9a58576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end4005 (h : Pending) : Excludes 13 6 29 0x369a0558576745022301 :=
  shadow 0x369a0558576745022301 false true 0x32301 0x78565245 0xbcac8c796c29190c false []
    h.p1 (by decide +kernel)

theorem end4006 : Excludes 13 6 29 0x27188916671545132301 :=
  early ThreeLayers.validThirteen 0x27188916671545132301 0x188916671545132301 0 (0x27,2,3,false,[2]) (by decide +kernel)

theorem end4007 (h : Pending) : Excludes 13 6 29 0x47188916671545132301 :=
  shadow 0x47188916671545132301 true false 0x161335452301 0x1778 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end4008 : Excludes 13 6 29 0x2bab8916671545132301 :=
  early ThreeLayers.validThirteen 0x2bab8916671545132301 0xab8916671545132301 0 (0x2b,2,3,false,[1,2]) (by decide +kernel)

theorem end4009 (h : Pending) : Excludes 13 6 29 0x4bab8916671545132301 :=
  shadow 0x4bab8916671545132301 true false 0x16671335452301 0x89 0xbc352402 true [11]
    h.p38 (by decide +kernel)

theorem end4011 : Excludes 13 6 29 0x2bab188916671545132301 :=
  early ThreeLayers.validThirteen 0x2bab188916671545132301 0xab188916671545132301 0 (0x2b,2,3,false,[2]) (by decide +kernel)

theorem end4012 (h : Pending) : Excludes 13 6 29 0x4bab188916671545132301 :=
  shadow 0x4bab188916671545132301 true false 0x16671335452301 0x1889 0xbc352402 true [11]
    h.p38 (by decide +kernel)

theorem end4013 : Excludes 13 6 29 0x4c9a1778155614132301 :=
  shadow 0x4c9a1778155614132301 false false 0x5414132301 0x8967 0x9a8a7a6a5c451c false []
    f12 (by decide +kernel)

theorem end4014 (h : Pending) : Excludes 13 6 29 0x369a58576745022301 :=
  shadow 0x369a58576745022301 false true 0x32301 0x78565245 0xbcac8c796c29190c false [0]
    h.p1 (by decide +kernel)

theorem end4015 (h : Pending) : Excludes 13 6 29 0x59bc9a48784656341201 :=
  shadow 0x59bc9a48784656341201 false true 0x201 0xab8947674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end4016 (h : Pending) : Excludes 13 6 29 0x79bc9a48784656341201 :=
  shadow 0x79bc9a48784656341201 false true 0x201 0xab8947465634 0xbcac9c8c7c1201 false [7]
    h.p0 (by decide +kernel)

theorem end4017 : Excludes 13 6 29 0x2aab8967161545132301 :=
  early ThreeLayers.validThirteen 0x2aab8967161545132301 0xab8967161545132301 0 (0x2a,2,3,false,[1,2]) (by decide +kernel)

theorem end4018 (h : Pending) : Excludes 13 6 29 0xacab8967161545132301 :=
  shadow 0xacab8967161545132301 false false 0x17671545132301 0x89 0xbcac false [10]
    h.p52 (by decide +kernel)

theorem end4019 (h : Pending) : Excludes 13 6 29 0x9b9a785624130201 :=
  shadow 0x9b9a785624130201 false true 0x32301 0x785624 0xbcac9c03 false [9]
    h.p1 (by decide +kernel)

theorem end4020 (h : Pending) : Excludes 13 6 29 0x259a785624130201 :=
  shadow 0x259a785624130201 false false 0x201 0x89674513 0xbcac9c8c7c6c5c4c2c false [2]
    h.p0 (by decide +kernel)

theorem end4022 (h : Pending) : Excludes 13 6 29 0x259a785614132301 :=
  shadow 0x259a785614132301 false true 0x32301 0x896745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end4023 (h : Pending) : Excludes 13 6 29 0x4aab8967161545132301 :=
  shadow 0x4aab8967161545132301 false false 0x17671545132301 0x89 0xbcac4c false [4]
    h.p52 (by decide +kernel)

theorem end4024 (h : Pending) : Excludes 13 6 29 0x6aab8967161545132301 :=
  shadow 0x6aab8967161545132301 false false 0x17671545132301 0x89 0xbcac6c false [6]
    h.p52 (by decide +kernel)

theorem end4026 (h : Pending) : Excludes 13 6 29 0xacab893715576745132301 :=
  shadow 0xacab893715576745132301 false false 0x37576745132301 0x8915 0xbcac false [10]
    h.p53 (by decide +kernel)

theorem end4027 (h : Pending) : Excludes 13 6 29 0x9c488a9a784656340201 :=
  shadow 0x9c488a9a784656340201 false false 0x201 0x488178465634 0xac9c2a190c false [0]
    h.p0 (by decide +kernel)

theorem end4028 (h : Pending) : Excludes 13 6 29 0x68ab8915576745132301 :=
  shadow 0x68ab8915576745132301 false true 0x201 0x9a7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end4029 (h : Pending) : Excludes 13 6 29 0xaab89474656341201 :=
  shadow 0xaab89474656341201 false true 0x201 0x8947465634 0xbcac2c120c false [0]
    h.p0 (by decide +kernel)

theorem end4030 (h : Pending) : Excludes 13 6 29 0xaab893715576745132301 :=
  shadow 0xaab893715576745132301 false false 0x37576745132301 0x8915 0xbcac0c false [0]
    h.p53 (by decide +kernel)

theorem end4031 (h : Pending) : Excludes 13 6 29 0xbcab89474656340201 :=
  shadow 0xbcab89474656340201 false true 0x201 0x8947465634 0x2b1a0c false [0]
    h.p0 (by decide +kernel)

theorem end4032 : Excludes 13 6 29 0x463a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x463a36166a3cacbc9a3868785614132301 0x3a36166a3cacbc9a3868785614132301 0 (0x46,16,4,false,[]) (by decide +kernel)

theorem end4033 (h : Pending) : Excludes 13 6 29 0x453a166aacbc9a68785614132301 :=
  shadow 0x453a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x391559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end4034 : Excludes 13 6 29 0x473aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x473aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x47,20,20,true,[7]) (by decide +kernel)

theorem end4035 : Excludes 13 6 29 0x476aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x476aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x47,4,4,false,[]) (by decide +kernel)

theorem end4036 : Excludes 13 6 29 0x473a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x473a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x47,20,20,true,[7,10]) (by decide +kernel)

theorem end4037 : Excludes 13 6 29 0x47ac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x47ac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x47,20,20,true,[7]) (by decide +kernel)

theorem end4038 : Excludes 13 6 29 0x474a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x474a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x47,20,20,true,[7]) (by decide +kernel)

theorem end4039 (h : Pending) : Excludes 13 6 29 0x346a6c36166aacbc9a3868785614132301 :=
  shadow 0x346a6c36166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x595b35155937 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end4040 (h : Pending) : Excludes 13 6 29 0x474a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x474a6a6c36166aacbc9a3868785614132301 false true 0x201 0x79292b6242299bab896047465634 0xbcac9c8c6c5c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end4043 : Excludes 13 6 29 0x244c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x244c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end4044 : Excludes 13 6 29 0x4b4c344a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b4c344a3a6a166aacbc9a3868785614132301 0x4c344a3a6a166aacbc9a3868785614132301 0 (0x4b,20,20,false,[]) (by decide +kernel)

theorem end4045 : Excludes 13 6 29 0x46a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46a6c36166aacbc9a3868785614132301 0x6a6c36166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4047 (h : Pending) : Excludes 13 6 29 0x13599bab89576745022301 :=
  shadow 0x13599bab89576745022301 true false 0x488a9a784656340201 0 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p84 (by decide +kernel)

theorem end4048 (h : Pending) : Excludes 13 6 29 0x8a3b9bab8915576745132301 :=
  shadow 0x8a3b9bab8915576745132301 true false 0x488a9a784656340201 0 0xbc897a69584736251403 true []
    h.p84 (by decide +kernel)

theorem end4049 (h : Pending) : Excludes 13 6 29 0x8a9bab893715576745132301 :=
  shadow 0x8a9bab893715576745132301 false false 0x37576745132301 0xa98915 0xbcac9a8c false [8]
    h.p53 (by decide +kernel)

theorem end4050 (h : Pending) : Excludes 13 6 29 0x1305599bab89576745022301 :=
  shadow 0x1305599bab89576745022301 true false 0x488a9a784656340201 4 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p84 (by decide +kernel)

theorem end4051 : Excludes 13 6 29 0x4b3aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b3aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end4052 : Excludes 13 6 29 0x4b6aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b6aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x4b,4,4,false,[]) (by decide +kernel)

theorem end4053 : Excludes 13 6 29 0x4b3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b3a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x4b,20,20,true,[10,11]) (by decide +kernel)

theorem end4054 : Excludes 13 6 29 0x4bac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4bac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end4055 : Excludes 13 6 29 0x4b4a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b4a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end4056 : Excludes 13 6 29 0x343aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x343aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x34,20,20,true,[4]) (by decide +kernel)

theorem end4063 (h : Pending) : Excludes 13 6 29 0x4b4a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x4b4a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x8a5a5b35155aab9a18 0xbc8c7c6c5c4c false [4]
    h.p53 (by decide +kernel)

theorem end4064 : Excludes 13 6 29 0x266c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x266c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x26,2,2,false,[2]) (by decide +kernel)

theorem end4065 : Excludes 13 6 29 0x676c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x676c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x67,20,20,false,[]) (by decide +kernel)

theorem end4067 (h : Pending) : Excludes 13 6 29 0x1bbc288a9a78144656340201 :=
  shadow 0x1bbc288a9a78144656340201 false false 0x201 0x288a9a7814465634 0xbc1c false [1]
    h.p0 (by decide +kernel)

theorem end4068 : Excludes 13 6 29 0x4b363a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b363a8a8c6a166aacbc9a68785614132301 0x363a8a8c6a166aacbc9a68785614132301 0 (0x4b,16,16,false,[]) (by decide +kernel)

theorem end4069 : Excludes 13 6 29 0x4b6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b6a36166a3cacbc9a3868785614132301 0x6a36166a3cacbc9a3868785614132301 0 (0x4b,20,20,true,[10,11]) (by decide +kernel)

theorem end4070 : Excludes 13 6 29 0x4b4a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b4a6a36166a3cacbc9a3868785614132301 0x4a6a36166a3cacbc9a3868785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end4071 (h : Pending) : Excludes 13 6 29 0x456a166a3cacbc9a3868785614132301 :=
  shadow 0x456a166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x5915593b37 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end4072 (h : Pending) : Excludes 13 6 29 0x45688c3a166aacbc9a68785614132301 :=
  shadow 0x45688c3a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x577b391559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end4073 : Excludes 13 6 29 0x4b3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b3a6a166a3cacbc9a3868785614132301 0x3a6a166a3cacbc9a3868785614132301 0 (0x4b,20,20,true,[10,11]) (by decide +kernel)

theorem end4074 : Excludes 13 6 29 0x4b4a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4b4a3a6a166a3cacbc9a3868785614132301 0x4a3a6a166a3cacbc9a3868785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end4075 : Excludes 13 6 29 0x674a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x674a6a6c3a36166aacbc9a3868785614132301 0x4a6a6c3a36166aacbc9a3868785614132301 0 (0x67,0,1,false,[0]) (by decide +kernel)

theorem end4076 : Excludes 13 6 29 0x6b6c464a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b6c464a6a36166aacbc9a3868785614132301 0x6c464a6a36166aacbc9a3868785614132301 0 (0x6b,20,20,false,[]) (by decide +kernel)

theorem end4080 : Excludes 13 6 29 0x4b8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b8a8c6a166aacbc9a68785614132301 0x8a8c6a166aacbc9a68785614132301 0 (0x4b,20,20,true,[10,11]) (by decide +kernel)

theorem end4081 : Excludes 13 6 29 0x4b3a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b3a8a8c6a166aacbc9a68785614132301 0x3a8a8c6a166aacbc9a68785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end4082 : Excludes 13 6 29 0x4b4a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4b4a8a8c6a166aacbc9a68785614132301 0x4a8a8c6a166aacbc9a68785614132301 0 (0x4b,20,20,true,[11]) (by decide +kernel)

theorem end4087 : Excludes 13 6 29 0x6b4a6a6c3a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b4a6a6c3a36166aacbc9a3868785614132301 0x4a6a6c3a36166aacbc9a3868785614132301 0 (0x6b,0,1,false,[0]) (by decide +kernel)

theorem end4088 (h : Pending) : Excludes 13 6 29 0x466a166a3cacbc9a3868785614132301 :=
  shadow 0x466a166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x5915593b37 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end4089 : Excludes 13 6 29 0x346a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x346a36166a3cacbc9a3868785614132301 0x6a36166a3cacbc9a3868785614132301 0 (0x34,20,20,true,[4,10]) (by decide +kernel)

theorem end4090 : Excludes 13 6 29 0x43a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x43a166aacbc9a68785614132301 0x3a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4091 : Excludes 13 6 29 0x6b4a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x6b4a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x6b,21,21,false,[]) (by decide +kernel)

theorem end4092 : Excludes 13 6 29 0x243a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x243a8a8c6a166aacbc9a68785614132301 0x3a8a8c6a166aacbc9a68785614132301 0 (0x24,16,16,false,[]) (by decide +kernel)

theorem end4093 : Excludes 13 6 29 0x3b4a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b4a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x3b,21,21,false,[]) (by decide +kernel)

theorem end4094 : Excludes 13 6 29 0x244a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x244a6a36166aacbc9a3868785614132301 0x4a6a36166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end4095 : Excludes 13 6 29 0x46a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4096 : Excludes 13 6 29 0x24ac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24ac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x24,16,16,false,[]) (by decide +kernel)

theorem end4097 : Excludes 13 6 29 0x8b4a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x8b4a8a8c6a166aacbc9a68785614132301 0x4a8a8c6a166aacbc9a68785614132301 0 (0x8b,0,1,false,[0]) (by decide +kernel)

theorem end4098 : Excludes 13 6 29 0x4688c3a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4688c3a166aacbc9a68785614132301 0x688c3a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4099 : Excludes 13 6 29 0x244a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x244a3a6a166aacbc9a3868785614132301 0x4a3a6a166aacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end4100 : Excludes 13 6 29 0x246aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x246aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x24,16,16,false,[]) (by decide +kernel)

theorem end4101 : Excludes 13 6 29 0x43a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x43a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4102 : Excludes 13 6 29 0x24ac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x24ac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x24,16,16,false,[]) (by decide +kernel)

theorem end4103 : Excludes 13 6 29 0x46a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46a166a3cacbc9a3868785614132301 0x6a166a3cacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4104 (h : Pending) : Excludes 13 6 29 0x488c363a166aacbc9a68785614132301 :=
  shadow 0x488c363a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b35391559 0xbcac9c8c675747 true [8]
    h.p109 (by decide +kernel)

theorem end4105 : Excludes 13 6 29 0x24363a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x24363a8a8c6a166aacbc9a68785614132301 0x363a8a8c6a166aacbc9a68785614132301 0 (0x24,16,16,false,[]) (by decide +kernel)

theorem end4106 : Excludes 13 6 29 0x244a6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x244a6a36166a3cacbc9a3868785614132301 0x4a6a36166a3cacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end4107 : Excludes 13 6 29 0x46a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46a36166a3cacbc9a3868785614132301 0x6a36166a3cacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4108 (h : Pending) : Excludes 13 6 29 0x4a36166a3cacbc9a3868785614132301 :=
  shadow 0x4a36166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x3515593b37 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end4109 : Excludes 13 6 29 0x244a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x244a6a6c36166aacbc9a3868785614132301 0x4a6a6c36166aacbc9a3868785614132301 0 (0x24,2,3,false,[2]) (by decide +kernel)

theorem end4110 : Excludes 13 6 29 0x3b4a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x3b4a3a6a166a3cacbc9a3868785614132301 0x4a3a6a166a3cacbc9a3868785614132301 0 (0x3b,0,1,false,[0]) (by decide +kernel)

theorem end4111 (h : Pending) : Excludes 13 6 29 0x6b4a6a6c36166aacbc9a3868785614132301 :=
  shadow 0x6b4a6a6c36166aacbc9a3868785614132301 false false 0x37576745132301 0x8a5a5b35155aab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end4112 : Excludes 13 6 29 0x244a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x244a3a6a166a3cacbc9a3868785614132301 0x4a3a6a166a3cacbc9a3868785614132301 0 (0x24,2,2,false,[2]) (by decide +kernel)

theorem end4113 : Excludes 13 6 29 0x43a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x43a6a166a3cacbc9a3868785614132301 0x3a6a166a3cacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4114 : Excludes 13 6 29 0x49bc16699a68785614132301 :=
  shadow 0x49bc16699a68785614132301 false false 0x4668785614132301 0x9a 0xbcab9c6c1c false []
    f71 (by decide +kernel)

theorem end4115 (h : Pending) : Excludes 13 6 29 0x3cab055989576745022301 :=
  shadow 0x3cab055989576745022301 false false 0xab89376735452301 0 0xbcac9a8c7a6c5a4c3a2c0c false []
    h.p67 (by decide +kernel)

theorem end4116 : Excludes 13 6 29 0x12ab055989576745022301 :=
  early ThreeLayers.validThirteen 0x12ab055989576745022301 0xab055989576745022301 0 (0x12,2,2,false,[]) (by decide +kernel)

theorem end4120 (h : Pending) : Excludes 13 6 29 0x13ab055989576745022301 :=
  shadow 0x13ab055989576745022301 false true 0x201 0x9a4878465634 0xbcac9c8c7c6c5c4c3c120c false []
    h.p0 (by decide +kernel)

theorem end4121 (h : Pending) : Excludes 13 6 29 0x79ab188916671545132301 :=
  shadow 0x79ab188916671545132301 true false 0x16671335452301 0x9a18 0xbcac9c352402 true [9]
    h.p38 (by decide +kernel)

theorem end4122 (h : Pending) : Excludes 13 6 29 0x9aab188916671545132301 :=
  shadow 0x9aab188916671545132301 true false 0x16671335452301 0x9a18 0xbcac352402 true [10]
    h.p38 (by decide +kernel)

theorem end4123 (h : Pending) : Excludes 13 6 29 0x9cab188916671545132301 :=
  shadow 0x9cab188916671545132301 true false 0x16671335452301 0x9a18 0xab9b352402 true [12]
    h.p38 (by decide +kernel)

theorem end4125 : Excludes 13 6 29 0x28bc04488a9a784656340201 :=
  shadow 0x28bc04488a9a784656340201 false false 0x8515576745132301 0x9a 0xbcab9c7b6c584b3c281b0c false []
    f73 (by decide +kernel)

theorem end4126 (h : Pending) : Excludes 13 6 29 0x69ab188916671545132301 :=
  shadow 0x69ab188916671545132301 true false 0x16671335452301 0x9a18 0xbcac9c352402 true [9]
    h.p38 (by decide +kernel)

theorem end4127 : Excludes 13 6 29 0x129a0558576745022301 :=
  early ThreeLayers.validThirteen 0x129a0558576745022301 0x9a0558576745022301 0 (0x12,2,2,false,[]) (by decide +kernel)

theorem end4128 (h : Pending) : Excludes 13 6 29 0x139a0558576745022301 :=
  shadow 0x139a0558576745022301 false true 0x201 0x8947465634 0xbcac9c8c7c6c5c4c3c120c false []
    h.p0 (by decide +kernel)

theorem end4129 (h : Pending) : Excludes 13 6 29 0x399a0558576745022301 :=
  shadow 0x399a0558576745022301 false true 0x32301 0x58576745 0xbcac9c29190c false []
    h.p1 (by decide +kernel)

theorem end4130 : Excludes 13 6 29 0x499a1778155614132301 :=
  shadow 0x499a1778155614132301 false false 0x455614132301 0x78 0xbcac9c695c1c false []
    f26 (by decide +kernel)

theorem end4131 (h : Pending) : Excludes 13 6 29 0x8bbc04488a9a784656340201 :=
  shadow 0x8bbc04488a9a784656340201 false false 0x201 0x4488a9a78465634 0xbc8c false [8]
    h.p0 (by decide +kernel)

theorem end4133 (h : Pending) : Excludes 13 6 29 0x6abc04488a9a784656340201 :=
  shadow 0x6abc04488a9a784656340201 false false 0x37576745132301 0x8915 0x9c8b7a6c5b4a3c2b1a0c false []
    h.p53 (by decide +kernel)

theorem end4134 (h : Pending) : Excludes 13 6 29 0x9c04488a9a784656340201 :=
  shadow 0x9c04488a9a784656340201 false false 0x201 0x488178465634 0xac9c2a190c false []
    h.p0 (by decide +kernel)

theorem end4135 (h : Pending) : Excludes 13 6 29 0x1c9a0558576745022301 :=
  shadow 0x1c9a0558576745022301 false true 0x201 0x8947465634 0x9a8a7a6a5a4a3a120c false []
    h.p0 (by decide +kernel)

theorem end4136 (h : Pending) : Excludes 13 6 29 0x4c04488a9a784656340201 :=
  shadow 0x4c04488a9a784656340201 false false 0x8115576745132301 0 0x9c8a786c5a483c2a190c false []
    h.p72 (by decide +kernel)

theorem end4137 (h : Pending) : Excludes 13 6 29 0x2404488a9a784656340201 :=
  shadow 0x2404488a9a784656340201 false false 0x8115576745132301 0 0xbcac9c796c58493c28190c false []
    h.p72 (by decide +kernel)

theorem end4138 : Excludes 13 6 29 0x5916699a68785614132301 :=
  early ThreeLayers.validThirteen 0x5916699a68785614132301 0x16699a68785614132301 0 (0x59,23,23,true,[8]) (by decide +kernel)

theorem end4139 (h : Pending) : Excludes 13 6 29 0x899a1778155614132301 :=
  shadow 0x899a1778155614132301 true false 0x155614132301 0x8917 0xbcac9c true [9]
    h.p31 (by decide +kernel)

theorem end4140 (h : Pending) : Excludes 13 6 29 0x35784656340201 :=
  shadow 0x35784656340201 false false 0x201 0x675434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4141 (h : Pending) : Excludes 13 6 29 0x4689576745130201 :=
  shadow 0x4689576745130201 false false 0x201 0x78654513 0xbcac9c8c7c6c564c false [4]
    h.p0 (by decide +kernel)

theorem end4142 (h : Pending) : Excludes 13 6 29 0x13896745022301 :=
  shadow 0x13896745022301 false true 0x201 0x785634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4143 (h : Pending) : Excludes 13 6 29 0x135889576745022301 :=
  shadow 0x135889576745022301 false true 0x201 0x4778465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4144 (h : Pending) : Excludes 13 6 29 0x798a9a78144656340201 :=
  shadow 0x798a9a78144656340201 false false 0x201 0x987814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end4145 : Excludes 13 6 29 0x469a78155614132301 :=
  shadow 0x469a78155614132301 false false 0x5414132301 0x8967 0xbcac9c8c7c6c5c451c false [1]
    f12 (by decide +kernel)

theorem end4146 (h : Pending) : Excludes 13 6 29 0x359a784656341201 :=
  shadow 0x359a784656341201 false true 0x201 0x89675434 0xbcac9c8c7c6c5c453c1201 false [3]
    h.p0 (by decide +kernel)

theorem end4147 (h : Pending) : Excludes 13 6 29 0x794a8a9a78144656340201 :=
  shadow 0x794a8a9a78144656340201 false false 0x201 0x48987814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end4148 (h : Pending) : Excludes 13 6 29 0x68ab397989671545132301 :=
  shadow 0x68ab397989671545132301 false true 0x201 0x9a604878465634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end4149 (h : Pending) : Excludes 13 6 29 0x68ab597989671545132301 :=
  shadow 0x68ab597989671545132301 false true 0x201 0x9a804878465634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end4150 (h : Pending) : Excludes 13 6 29 0x13ab5989576745022301 :=
  shadow 0x13ab5989576745022301 false true 0x201 0x9a4878465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4151 (h : Pending) : Excludes 13 6 29 0x68ab79896745341201 :=
  shadow 0x68ab79896745341201 false true 0x201 0x9a87674534 0xbcac9c8c786c1201 false [6]
    h.p0 (by decide +kernel)

theorem end4152 (h : Pending) : Excludes 13 6 29 0x2704466745022301 :=
  shadow 0x2704466745022301 false true 0x32301 0x4145 0xbcac9c8c7c23160c false []
    h.p1 (by decide +kernel)

theorem end4153 : Excludes 13 6 29 0x12ab5989576745022301 :=
  early ThreeLayers.validThirteen 0x12ab5989576745022301 0xab5989576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end4155 (h : Pending) : Excludes 13 6 29 0x572604466745022301 :=
  shadow 0x572604466745022301 false true 0x201 0x51355634 0xbcac9c8c7c463625140c false []
    h.p0 (by decide +kernel)

theorem end4156 : Excludes 13 6 29 0x12896745022301 :=
  early ThreeLayers.validThirteen 0x12896745022301 0x896745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end4157 : Excludes 13 6 29 0x125889576745022301 :=
  early ThreeLayers.validThirteen 0x125889576745022301 0x5889576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end4158 (h : Pending) : Excludes 13 6 29 0x671778155614132301 :=
  shadow 0x671778155614132301 true false 0x5114132301 0x5667 0xbcac9c8c7c15 true [7]
    h.p15 (by decide +kernel)

theorem end4159 : Excludes 13 6 29 0x471778155614132301 :=
  shadow 0x471778155614132301 false false 0x455614132301 0 0xbcac9c8c7c675c1c false []
    f26 (by decide +kernel)

theorem end4160 (h : Pending) : Excludes 13 6 29 0x199a78044656341201 :=
  shadow 0x199a78044656341201 false true 0x201 0x7814465634 0xbcac9c2c1c01 false [1]
    h.p0 (by decide +kernel)

theorem end4161 (h : Pending) : Excludes 13 6 29 0x599a78561514132301 :=
  shadow 0x599a78561514132301 false false 0x465641132301 0x78 0xbcac9c5c14 false [5]
    h.p25 (by decide +kernel)

theorem end4163 : Excludes 13 6 29 0x129a78161545132301 :=
  early ThreeLayers.validThirteen 0x129a78161545132301 0x9a78161545132301 0 (0x12,0,1,false,[0,1]) (by decide +kernel)

theorem end4164 (h : Pending) : Excludes 13 6 29 0x159a0558576745022301 :=
  shadow 0x159a0558576745022301 false false 0x4541132301 0x8967 0xbcac9c8c4c3726140c false []
    h.p11 (by decide +kernel)

theorem end4165 (h : Pending) : Excludes 13 6 29 0x8c188916671545132301 :=
  shadow 0x8c188916671545132301 false false 0x201 0x4878465634 0x9c897967584736251c03 false []
    h.p0 (by decide +kernel)

theorem end4166 (h : Pending) : Excludes 13 6 29 0x7a9a1778155614132301 :=
  shadow 0x7a9a1778155614132301 true false 0x155614132301 0x1778 0xbcac true [10]
    h.p31 (by decide +kernel)

theorem end4167 (h : Pending) : Excludes 13 6 29 0x8a5b9bab893715576745132301 :=
  shadow 0x8a5b9bab893715576745132301 false false 0x37576745132301 0x59a98915 0xbcac9a8c false [8]
    h.p53 (by decide +kernel)

theorem end4168 (h : Pending) : Excludes 13 6 29 0x8a3b9bab893715576745132301 :=
  shadow 0x8a3b9bab893715576745132301 false false 0x37576745132301 0x39a98915 0xbcac9a8c false [8]
    h.p53 (by decide +kernel)

theorem end4169 (h : Pending) : Excludes 13 6 29 0x9aab8915576745022301 :=
  shadow 0x9aab8915576745022301 false false 0x6376735452301 0x89 0xbcac9c57462613 false [9]
    h.p48 (by decide +kernel)

theorem end4170 (h : Pending) : Excludes 13 6 29 0x8bab8916671545132301 :=
  shadow 0x8bab8916671545132301 true false 0x16671335452301 0x89 0xbc352402 true [11]
    h.p38 (by decide +kernel)

theorem end4172 : Excludes 13 6 29 0x1aab8967161545132301 :=
  early ThreeLayers.validThirteen 0x1aab8967161545132301 0xab8967161545132301 0 (0x1a,0,1,false,[0,1]) (by decide +kernel)

theorem end4173 : Excludes 13 6 29 0x4c9a78155614132301 :=
  shadow 0x4c9a78155614132301 false false 0x5414132301 0x8967 0x9a8a7a6a5c451c false [1]
    f12 (by decide +kernel)

theorem end4174 (h : Pending) : Excludes 13 6 29 0x1aab893715576745132301 :=
  shadow 0x1aab893715576745132301 false false 0x37576745132301 0x8915 0xbcac1c false [1]
    h.p53 (by decide +kernel)

theorem end4175 (h : Pending) : Excludes 13 6 29 0x8bab188916671545132301 :=
  shadow 0x8bab188916671545132301 true false 0x16671335452301 0x1889 0xbc352402 true [11]
    h.p38 (by decide +kernel)

theorem end4176 : Excludes 13 6 29 0x3905599bab89576745022301 :=
  shadow 0x3905599bab89576745022301 false false 0x8515576745132301 0x9a 0xbc9a8c78695a4c38291a0c false []
    f73 (by decide +kernel)

theorem end4177 (h : Pending) : Excludes 13 6 29 0x3bab055989576745022301 :=
  shadow 0x3bab055989576745022301 false true 0x201 0x6a9a68785634 0xbc9a897867564523140c false []
    h.p0 (by decide +kernel)

theorem end4178 (h : Pending) : Excludes 13 6 29 0x8a3c3b9bab893715576745132301 :=
  shadow 0x8a3c3b9bab893715576745132301 false false 0x37576745132301 0x3b39a98915 0xbcac9a8c false [8]
    h.p53 (by decide +kernel)

theorem end4179 (h : Pending) : Excludes 13 6 29 0x3c599bab89576745022301 :=
  shadow 0x3c599bab89576745022301 true false 0x488a9a784656340201 0 0xab9b8b7b6b5b4b3b true [12]
    h.p84 (by decide +kernel)

theorem end4180 (h : Pending) : Excludes 13 6 29 0x3cbc488a9a784656340201 :=
  shadow 0x3cbc488a9a784656340201 true false 0x488a9a784656340201 0 0 true [12]
    h.p84 (by decide +kernel)

theorem end4181 (h : Pending) : Excludes 13 6 29 0x8a5b9bab8915576745132301 :=
  shadow 0x8a5b9bab8915576745132301 true false 0x488a9a784656340201 0 0xbc897a69584736251403 true []
    h.p84 (by decide +kernel)

theorem end4182 : Excludes 13 6 29 0x8c9c9bab89474656340201 :=
  early ThreeLayers.validThirteen 0x8c9c9bab89474656340201 0x9c9bab89474656340201 0 (0x8c,26,26,true,[11]) (by decide +kernel)

theorem end4183 (h : Pending) : Excludes 13 6 29 0x34599bab89576745022301 :=
  shadow 0x34599bab89576745022301 true false 0x488a9a784656340201 0 0xbcac9c8c7c6c5c4c true [4]
    h.p84 (by decide +kernel)

theorem end4184 (h : Pending) : Excludes 13 6 29 0x59ab89474656340201 :=
  shadow 0x59ab89474656340201 false false 0x201 0x9a78464534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end4185 (h : Pending) : Excludes 13 6 29 0x1aacbc9a58576745022301 :=
  shadow 0x1aacbc9a58576745022301 true false 0x78671335452301 0x99a 0x7c574b3a29 true [7]
    h.p46 (by decide +kernel)

theorem end4186 (h : Pending) : Excludes 13 6 29 0x699bab8915576745022301 :=
  shadow 0x699bab8915576745022301 false true 0x201 0x8a9a7842355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end4188 (h : Pending) : Excludes 13 6 29 0xacab693868785614132301 :=
  shadow 0xacab693868785614132301 false false 0x37576745132301 0x5918 0xbcac78685848 false [10]
    h.p53 (by decide +kernel)

theorem end4189 : Excludes 13 6 29 0x5c9c9bab89474656340201 :=
  shadow 0x5c9c9bab89474656340201 false false 0x455614132301 0x898678 0xab9a8c795848372b1a0c false [0]
    f26 (by decide +kernel)

theorem end4190 : Excludes 13 6 29 0x63a6aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x63a6aacbc9a68785614132301 0x3a6aacbc9a68785614132301 0 (6,18,18,false,[0]) (by decide +kernel)

theorem end4191 (h : Pending) : Excludes 13 6 29 0x579a78044656341201 :=
  shadow 0x579a78044656341201 false true 0x201 0x8967144534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end4192 : Excludes 13 6 29 0x299a78561514132301 :=
  early ThreeLayers.validThirteen 0x299a78561514132301 0x9a78561514132301 0 (0x29,2,3,false,[1,2]) (by decide +kernel)

theorem end4193 (h : Pending) : Excludes 13 6 29 0x7aab6968785614132301 :=
  shadow 0x7aab6968785614132301 false true 0x32301 0x9a58576745 0xbcac9c7c674837261504 false [7]
    h.p1 (by decide +kernel)

theorem end4194 (h : Pending) : Excludes 13 6 29 0xaab693868785614132301 :=
  shadow 0xaab693868785614132301 false false 0x37576745132301 0x5918 0xbcac786858480c false [0]
    h.p53 (by decide +kernel)

theorem end4195 (h : Pending) : Excludes 13 6 29 0x58ab89474656341201 :=
  shadow 0x58ab89474656341201 false true 0x201 0x9a78464534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end4196 (h : Pending) : Excludes 13 6 29 0x6aab5989576745130201 :=
  shadow 0x6aab5989576745130201 false false 0x201 0x9a5878564513 0xbcac9c8c7c6c false [6]
    h.p0 (by decide +kernel)

theorem end4197 (h : Pending) : Excludes 13 6 29 0x6ab89671545132301 :=
  shadow 0x6ab89671545132301 false true 0x201 0x9a78562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4199 (h : Pending) : Excludes 13 6 29 0xabbc9a48784656340201 :=
  shadow 0xabbc9a48784656340201 false false 0x201 0x9a4878465634 0xbcac false [10]
    h.p0 (by decide +kernel)

theorem end4200 (h : Pending) : Excludes 13 6 29 0xbbc9a48784656341201 :=
  shadow 0xbbc9a48784656341201 false true 0x201 0x9a4878465634 0xbc2c120c false [0]
    h.p0 (by decide +kernel)

theorem end4202 : Excludes 13 6 29 0x1c9a78161545132301 :=
  early ThreeLayers.validThirteen 0x1c9a78161545132301 0x9a78161545132301 0 (0x1c,0,1,false,[0,1]) (by decide +kernel)

theorem end4203 (h : Pending) : Excludes 13 6 29 0x9c9a48784656340201 :=
  shadow 0x9c9a48784656340201 false false 0x201 0x4878465634 0xac9c2a190c false [0]
    h.p0 (by decide +kernel)

theorem end4204 (h : Pending) : Excludes 13 6 29 0xbcab8916671545132301 :=
  shadow 0xbcab8916671545132301 true false 0x16671335452301 0x89 0x352402 true [12]
    h.p38 (by decide +kernel)

theorem end4205 (h : Pending) : Excludes 13 6 29 0x579a78144656340201 :=
  shadow 0x579a78144656340201 false false 0x201 0x8967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end4206 (h : Pending) : Excludes 13 6 29 0x4c8915576745022301 :=
  shadow 0x4c8915576745022301 false false 0x201 0x8971165634 0x67574c3423170c false [0]
    h.p0 (by decide +kernel)

theorem end4207 (h : Pending) : Excludes 13 6 29 0x5c9a48784656340201 :=
  shadow 0x5c9a48784656340201 false false 0x201 0x7846564134 0xac9c897c695c2a190c false [0]
    h.p0 (by decide +kernel)

theorem end4208 (h : Pending) : Excludes 13 6 29 0x7c9a78144656340201 :=
  shadow 0x7c9a78144656340201 false false 0x201 0x8974465634 0xac9c8c7c2a170c false [0]
    h.p0 (by decide +kernel)

theorem end4209 : Excludes 13 6 29 0x7aab89474656340201 :=
  shadow 0x7aab89474656340201 false false 0x455614132301 0x78 0xbc89796c5a493c2a190c false [0]
    f26 (by decide +kernel)

theorem end4210 (h : Pending) : Excludes 13 6 29 0x8bbc488a9a784656340201 :=
  shadow 0x8bbc488a9a784656340201 false false 0x201 0x488a9a78465634 0xbc8c false [8]
    h.p0 (by decide +kernel)

theorem end4211 (h : Pending) : Excludes 13 6 29 0x79bc9a786745341201 :=
  shadow 0x79bc9a786745341201 false true 0x201 0xab89674534 0xbcac9c8c7c1201 false [7]
    h.p0 (by decide +kernel)

theorem end4212 (h : Pending) : Excludes 13 6 29 0x9aab89474656340201 :=
  shadow 0x9aab89474656340201 false false 0x201 0x8947465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end4213 (h : Pending) : Excludes 13 6 29 0x5c89474656340201 :=
  shadow 0x5c89474656340201 false false 0x201 0x67454134 0x9c7c685c29180c false [0]
    h.p0 (by decide +kernel)

theorem end4214 : Excludes 13 6 29 0x7cab89474656340201 :=
  shadow 0x7cab89474656340201 false false 0x5414132301 0x8967 0xac9b8c7b6c5b4a3c2b1a0c false [0]
    f12 (by decide +kernel)

theorem end4215 (h : Pending) : Excludes 13 6 29 0xacab896745341201 :=
  shadow 0xacab896745341201 false true 0x201 0x89674534 0xbcac1201 false [10]
    h.p0 (by decide +kernel)

theorem end4216 (h : Pending) : Excludes 13 6 29 0x6ab896745341201 :=
  shadow 0x6ab896745341201 false true 0x201 0x9a785634 0xbcac9c8c7c6c5c24130c false [0]
    h.p0 (by decide +kernel)

theorem end4217 (h : Pending) : Excludes 13 6 29 0xac9a7856340201 :=
  shadow 0xac9a7856340201 false true 0x201 0x785634 0x2a190c false [0]
    h.p0 (by decide +kernel)

theorem end4218 (h : Pending) : Excludes 13 6 29 0x499a7856340201 :=
  shadow 0x499a7856340201 false false 0x201 0x785634 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end4219 (h : Pending) : Excludes 13 6 29 0x99a7856341201 :=
  shadow 0x99a7856341201 false true 0x201 0x785634 0xbcac9c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end4221 (h : Pending) : Excludes 13 6 29 0x18896745130201 :=
  shadow 0x18896745130201 false true 0x32301 0x6745 0xbcac9c8c1c03 false [1]
    h.p1 (by decide +kernel)

theorem end4222 (h : Pending) : Excludes 13 6 29 0x4778462445022301 :=
  shadow 0x4778462445022301 false true 0x611545132301 0 0xbcac9c8c7c5c4c35251303 false [4]
    h.p27 (by decide +kernel)

theorem end4223 (h : Pending) : Excludes 13 6 29 0x8c89474656340201 :=
  shadow 0x8c89474656340201 false false 0x201 0x47465634 0x9c8c29180c false [0]
    h.p0 (by decide +kernel)

theorem end4224 (h : Pending) : Excludes 13 6 29 0x7c7856340201 :=
  shadow 0x7c7856340201 false false 0x201 0x5634 0x8c7c28170c false [0]
    h.p0 (by decide +kernel)

theorem end4225 (h : Pending) : Excludes 13 6 29 0x3cbc04488a9a784656340201 :=
  shadow 0x3cbc04488a9a784656340201 true false 0x488a9a784656340201 4 0 true [12]
    h.p84 (by decide +kernel)

theorem end4226 (h : Pending) : Excludes 13 6 29 0x3c05599bab89576745022301 :=
  shadow 0x3c05599bab89576745022301 true false 0x488a9a784656340201 4 0xab9b8b7b6b5b4b3b true [12]
    h.p84 (by decide +kernel)

theorem end4227 (h : Pending) : Excludes 13 6 29 0x488c166aacbc9a68785614132301 :=
  shadow 0x488c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b1559 0xbcac9c8c675747 true [8]
    h.p109 (by decide +kernel)

theorem end4230 : Excludes 13 6 29 0x7aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7aac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x7a,21,21,false,[]) (by decide +kernel)

theorem end4231 (h : Pending) : Excludes 13 6 29 0x4a8c166aacbc9a68785614132301 :=
  shadow 0x4a8c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b1559 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end4232 (h : Pending) : Excludes 13 6 29 0x4a166aacbc9a3868785614132301 :=
  shadow 0x4a166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x155937 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end4233 (h : Pending) : Excludes 13 6 29 0x6a9a1778155614132301 :=
  shadow 0x6a9a1778155614132301 true false 0x155614132301 0x1778 0xbcac true [10]
    h.p31 (by decide +kernel)

theorem end4234 (h : Pending) : Excludes 13 6 29 0x4a9a1778155614132301 :=
  shadow 0x4a9a1778155614132301 true false 0x155614132301 0x1778 0xbcac true [10]
    h.p31 (by decide +kernel)

theorem end4235 (h : Pending) : Excludes 13 6 29 0x3a9a0558576745022301 :=
  shadow 0x3a9a0558576745022301 false true 0x201 0x6968785634 0xbcac897867564523140c false []
    h.p0 (by decide +kernel)

theorem end4237 (h : Pending) : Excludes 13 6 29 0x3405599bab89576745022301 :=
  shadow 0x3405599bab89576745022301 true false 0x488a9a784656340201 4 0xbcac9c8c7c6c5c4c true [4]
    h.p84 (by decide +kernel)

theorem end4238 (h : Pending) : Excludes 13 6 29 0x1aacbc9a0558576745022301 :=
  shadow 0x1aacbc9a0558576745022301 true false 0x78671335452301 0x7099a 0x7c574b3a29 true [7]
    h.p46 (by decide +kernel)

theorem end4239 (h : Pending) : Excludes 13 6 29 0x6bab188916671545132301 :=
  shadow 0x6bab188916671545132301 true false 0x16671335452301 0x1889 0xbc352402 true [11]
    h.p38 (by decide +kernel)

theorem end4240 : Excludes 13 6 29 0x189a0558576745022301 :=
  shadow 0x189a0558576745022301 false false 0x5414132301 0x8967 0xbcac9c8c4c3726150c false []
    f12 (by decide +kernel)

theorem end4241 (h : Pending) : Excludes 13 6 29 0x4cbc04488a9a784656340201 :=
  shadow 0x4cbc04488a9a784656340201 true false 0x488a9a784656340201 4 0 true [12]
    h.p84 (by decide +kernel)

theorem end4242 (h : Pending) : Excludes 13 6 29 0x3505599bab89576745022301 :=
  shadow 0x3505599bab89576745022301 true false 0x488a9a784656340201 4 0xbcac9c8c7c6c5c34 true [5]
    h.p84 (by decide +kernel)

theorem end4243 (h : Pending) : Excludes 13 6 29 0x1cbc04488a9a784656340201 :=
  shadow 0x1cbc04488a9a784656340201 true false 0x488a9a784656340201 4 0 true [12]
    h.p84 (by decide +kernel)

theorem end4245 (h : Pending) : Excludes 13 6 29 0xbcab188916671545132301 :=
  shadow 0xbcab188916671545132301 true false 0x16671335452301 0x1889 0x352402 true [12]
    h.p38 (by decide +kernel)

theorem end4246 (h : Pending) : Excludes 13 6 29 0x1c04488a9a784656340201 :=
  shadow 0x1c04488a9a784656340201 true false 0x6989671335452301 0x61 0xac9a8a6c56483a271806 true [6]
    h.p64 (by decide +kernel)

theorem end4247 (h : Pending) : Excludes 13 6 29 0x1aab8915576745132301 :=
  shadow 0x1aab8915576745132301 true false 0x16671335452301 0x89 0xbc7c6a5c4a3c2a0a true [3]
    h.p38 (by decide +kernel)

theorem end4248 (h : Pending) : Excludes 13 6 29 0x4636166a3cacbc9a3868785614132301 :=
  shadow 0x4636166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x3515593b37 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end4249 (h : Pending) : Excludes 13 6 29 0x46166a3cacbc9a3868785614132301 :=
  shadow 0x46166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x15593b37 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end4250 : Excludes 13 6 29 0x4166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4166a3cacbc9a3868785614132301 0x166a3cacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4251 : Excludes 13 6 29 0x66a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x66a3cacbc9a3868785614132301 0x6a3cacbc9a3868785614132301 0 (6,18,18,false,[0]) (by decide +kernel)

theorem end4252 (h : Pending) : Excludes 13 6 29 0x466c36166aacbc9a3868785614132301 :=
  shadow 0x466c36166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x5b35155937 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end4253 (h : Pending) : Excludes 13 6 29 0x34166a3cacbc9a3868785614132301 :=
  shadow 0x34166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x15593b37 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end4254 (h : Pending) : Excludes 13 6 29 0x689a1778155614132301 :=
  shadow 0x689a1778155614132301 true false 0x155614132301 0x8917 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end4256 : Excludes 13 6 29 0xab3aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab3aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0xab,0,0,false,[0]) (by decide +kernel)

theorem end4258 : Excludes 13 6 29 0x2a6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a6a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0x2a,21,21,false,[]) (by decide +kernel)

theorem end4259 : Excludes 13 6 29 0xab6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab6a36166aacbc9a3868785614132301 0x6a36166aacbc9a3868785614132301 0 (0xab,20,20,true,[4,11]) (by decide +kernel)

theorem end4261 : Excludes 13 6 29 0xabac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xabac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0xab,0,0,false,[0]) (by decide +kernel)

theorem end4264 (h : Pending) : Excludes 13 6 29 0x7bab188916671545132301 :=
  shadow 0x7bab188916671545132301 true false 0x16671335452301 0x1889 0xbc352402 true [11]
    h.p38 (by decide +kernel)

theorem end4265 : Excludes 13 6 29 0xab6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab6a6c36166aacbc9a3868785614132301 0x6a6c36166aacbc9a3868785614132301 0 (0xab,21,21,false,[]) (by decide +kernel)

theorem end4268 (h : Pending) : Excludes 13 6 29 0x489a1778155614132301 :=
  shadow 0x489a1778155614132301 true false 0x155614132301 0x8917 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end4269 (h : Pending) : Excludes 13 6 29 0x468c363a166aacbc9a68785614132301 :=
  shadow 0x468c363a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b35391559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end4270 (h : Pending) : Excludes 13 6 29 0x468c3a166aacbc9a68785614132301 :=
  shadow 0x468c3a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b391559 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end4271 : Excludes 13 6 29 0x48c3a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x48c3a166aacbc9a68785614132301 0x8c3a166aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4272 : Excludes 13 6 29 0x68c3a6aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x68c3a6aacbc9a68785614132301 0x8c3a6aacbc9a68785614132301 0 (6,18,18,false,[0]) (by decide +kernel)

theorem end4273 (h : Pending) : Excludes 13 6 29 0x348c3a166aacbc9a68785614132301 :=
  shadow 0x348c3a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b391559 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end4274 (h : Pending) : Excludes 13 6 29 0x1904488a9a784656340201 :=
  shadow 0x1904488a9a784656340201 true false 0x13340201 0x668847856 0xbcac6c4639 true [6]
    h.p3 (by decide +kernel)

theorem end4275 : Excludes 13 6 29 0x2aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2aac6a36166aacbc9a3868785614132301 0xac6a36166aacbc9a3868785614132301 0 (0x2a,2,2,false,[2]) (by decide +kernel)

theorem end4276 (h : Pending) : Excludes 13 6 29 0x458c3a166aacbc9a68785614132301 :=
  shadow 0x458c3a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b391559 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end4277 (h : Pending) : Excludes 13 6 29 0x34166aacbc9a3868785614132301 :=
  shadow 0x34166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x155937 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end4278 (h : Pending) : Excludes 13 6 29 0x45166a3cacbc9a3868785614132301 :=
  shadow 0x45166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x15593b37 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end4279 : Excludes 13 6 29 0x6b363a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x6b363a8a8c6a166aacbc9a68785614132301 0x363a8a8c6a166aacbc9a68785614132301 0 (0x6b,16,16,false,[]) (by decide +kernel)

theorem end4280 : Excludes 13 6 29 0x3b3a8a8c6a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x3b3a8a8c6a166aacbc9a68785614132301 0x3a8a8c6a166aacbc9a68785614132301 0 (0x3b,0,1,false,[0]) (by decide +kernel)

theorem end4285 : Excludes 13 6 29 0x9a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a6a166a3cacbc9a3868785614132301 0x6a166a3cacbc9a3868785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end4286 : Excludes 13 6 29 0x78688c3a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x78688c3a166aacbc9a68785614132301 0x688c3a166aacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end4287 : Excludes 13 6 29 0x7a3aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7a3aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x7a,21,21,false,[]) (by decide +kernel)

theorem end4288 : Excludes 13 6 29 0x5a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5a6a6c36166aacbc9a3868785614132301 0x6a6c36166aacbc9a3868785614132301 0 (0x5a,23,23,false,[]) (by decide +kernel)

theorem end4289 (h : Pending) : Excludes 13 6 29 0x589a1778155614132301 :=
  shadow 0x589a1778155614132301 true false 0x155614132301 0x8917 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end4290 (h : Pending) : Excludes 13 6 29 0x5a9a1778155614132301 :=
  shadow 0x5a9a1778155614132301 true false 0x155614132301 0x1778 0xbcac true [10]
    h.p31 (by decide +kernel)

theorem end4293 (h : Pending) : Excludes 13 6 29 0x3a166a3cacbc9a3868785614132301 :=
  shadow 0x3a166a3cacbc9a3868785614132301 true false 0x35397989671545132301 0x717a 0xab9c8c675b4a281706 true []
    h.p125 (by decide +kernel)

theorem end4294 (h : Pending) : Excludes 13 6 29 0x9cbc16699a68785614132301 :=
  shadow 0x9cbc16699a68785614132301 false false 0x6a9a68785641132301 0 0xbcab9c6c4c1c false []
    h.p83 (by decide +kernel)

theorem end4295 (h : Pending) : Excludes 13 6 29 0x8b9a1778155614132301 :=
  shadow 0x8b9a1778155614132301 true false 0x155614132301 0x8917 0xbc9a8a true [11]
    h.p31 (by decide +kernel)

theorem end4296 (h : Pending) : Excludes 13 6 29 0x1aab6968785614132301 :=
  shadow 0x1aab6968785614132301 true false 0x155614132301 0x8978 0xbc8c685a true [8]
    h.p31 (by decide +kernel)

theorem end4297 (h : Pending) : Excludes 13 6 29 0x1aab693868785614132301 :=
  shadow 0x1aab693868785614132301 true false 0x155614132301 0x8978 0xbc8c685a true []
    h.p31 (by decide +kernel)

theorem end4298 (h : Pending) : Excludes 13 6 29 0xab9a78155614132301 :=
  shadow 0xab9a78155614132301 true false 0x155614132301 0x78 0xbc true [11]
    h.p31 (by decide +kernel)

theorem end4299 (h : Pending) : Excludes 13 6 29 0xab9a1778155614132301 :=
  shadow 0xab9a1778155614132301 true false 0x155614132301 0x1778 0xbc true [11]
    h.p31 (by decide +kernel)

theorem end4301 (h : Pending) : Excludes 13 6 29 0x9c16699a68785614132301 :=
  shadow 0x9c16699a68785614132301 true false 0x231201 0x616968785614 0x9a8c7a5a4938271605 true [8]
    h.p2 (by decide +kernel)

theorem end4302 : Excludes 13 6 29 0x2a3aac6a36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a3aac6a36166aacbc9a3868785614132301 0x3aac6a36166aacbc9a3868785614132301 0 (0x2a,2,2,false,[2]) (by decide +kernel)

theorem end4303 : Excludes 13 6 29 0x9a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a166a3cacbc9a3868785614132301 0x166a3cacbc9a3868785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end4304 : Excludes 13 6 29 0x788c3a166aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x788c3a166aacbc9a68785614132301 0x8c3a166aacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end4306 : Excludes 13 6 29 0xab6aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab6aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0xab,0,0,false,[0]) (by decide +kernel)

theorem end4308 : Excludes 13 6 29 0x2a3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a3a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0x2a,21,21,false,[]) (by decide +kernel)

theorem end4309 : Excludes 13 6 29 0xab3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab3a6a166aacbc9a3868785614132301 0x3a6a166aacbc9a3868785614132301 0 (0xab,20,20,true,[4,11]) (by decide +kernel)

theorem end4311 : Excludes 13 6 29 0xabac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xabac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0xab,0,0,false,[0]) (by decide +kernel)

theorem end4314 (h : Pending) : Excludes 13 6 29 0x2a6a36166a3cacbc9a3868785614132301 :=
  shadow 0x2a6a36166a3cacbc9a3868785614132301 false true 0x32301 0x590535590b9bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end4315 : Excludes 13 6 29 0x2a6a6c36166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a6a6c36166aacbc9a3868785614132301 0x6a6c36166aacbc9a3868785614132301 0 (0x2a,25,25,true,[10]) (by decide +kernel)

theorem end4316 : Excludes 13 6 29 0xab6a36166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab6a36166a3cacbc9a3868785614132301 0x6a36166a3cacbc9a3868785614132301 0 (0xab,20,20,true,[4,11]) (by decide +kernel)

theorem end4318 (h : Pending) : Excludes 13 6 29 0x6916699a68785614132301 :=
  shadow 0x6916699a68785614132301 false false 0x4668785641132301 0 0xbcac9c6c4c1c false []
    h.p68 (by decide +kernel)

theorem end4319 (h : Pending) : Excludes 13 6 29 0x5c1778155614132301 :=
  shadow 0x5c1778155614132301 false false 0x4541132301 0x67 0x78685c4c1c false []
    h.p11 (by decide +kernel)

theorem end4321 : Excludes 13 6 29 0x7aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7aac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x7a,21,21,false,[]) (by decide +kernel)

theorem end4322 : Excludes 13 6 29 0x7a6aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x7a6aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x7a,4,4,false,[]) (by decide +kernel)

theorem end4323 : Excludes 13 6 29 0xab3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0xab3a6a166a3cacbc9a3868785614132301 0x3a6a166a3cacbc9a3868785614132301 0 (0xab,20,20,true,[4,11]) (by decide +kernel)

theorem end4325 (h : Pending) : Excludes 13 6 29 0x691778155614132301 :=
  shadow 0x691778155614132301 true false 0x5114132301 0x5667 0xbcac9c786815 true [9]
    h.p15 (by decide +kernel)

theorem end4327 (h : Pending) : Excludes 13 6 29 0x488c3a6a166aacbc9a68785614132301 :=
  shadow 0x488c3a6a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b39591559 0xbcac9c8c675747 true [8]
    h.p109 (by decide +kernel)

theorem end4329 (h : Pending) : Excludes 13 6 29 0x4a6c36166aacbc9a3868785614132301 :=
  shadow 0x4a6c36166aacbc9a3868785614132301 true false 0x9bab89576745132301 0x5b35155937 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end4330 (h : Pending) : Excludes 13 6 29 0x4a38688c166aacbc9a68785614132301 :=
  shadow 0x4a38688c166aacbc9a68785614132301 true false 0x9bab89576745132301 0x37577b1559 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end4331 : Excludes 13 6 29 0x2a6aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a6aac3a6a166aacbc9a3868785614132301 0x6aac3a6a166aacbc9a3868785614132301 0 (0x2a,2,2,false,[2]) (by decide +kernel)

theorem end4332 (h : Pending) : Excludes 13 6 29 0x916699a68785614132301 :=
  shadow 0x916699a68785614132301 true false 0x2445131201 0x32383767 0xbcac9c8c594837261301 true [8]
    h.p16 (by decide +kernel)

theorem end4334 : Excludes 13 6 29 0x261778155614132301 :=
  early ThreeLayers.validThirteen 0x261778155614132301 0x1778155614132301 0 (0x26,2,3,false,[2]) (by decide +kernel)

theorem end4335 (h : Pending) : Excludes 13 6 29 0x8a8c166aacbc9a68785614132301 :=
  shadow 0x8a8c166aacbc9a68785614132301 true false 0x351545132301 0x717a798967 0xab89675b4a39281706 true []
    h.p62 (by decide +kernel)

theorem end4337 (h : Pending) : Excludes 13 6 29 0x288c3a166aacbc9a68785614132301 :=
  shadow 0x288c3a166aacbc9a68785614132301 false false 0x37576745132301 0xa591159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end4338 : Excludes 13 6 29 0x2aac3a6a166aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2aac3a6a166aacbc9a3868785614132301 0xac3a6a166aacbc9a3868785614132301 0 (0x2a,2,2,false,[2]) (by decide +kernel)

theorem end4339 (h : Pending) : Excludes 13 6 29 0xa166a3cacbc9a3868785614132301 :=
  shadow 0xa166a3cacbc9a3868785614132301 true false 0x36671335452301 0x71957a7989 0xbcac9c8c79675b4a39281703 true []
    h.p43 (by decide +kernel)

theorem end4340 : Excludes 13 6 29 0x2a3a6a166a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x2a3a6a166a3cacbc9a3868785614132301 0x3a6a166a3cacbc9a3868785614132301 0 (0x2a,0,1,false,[0]) (by decide +kernel)

theorem end4341 : Excludes 13 6 29 0x4a16699a68785614132301 :=
  shadow 0x4a16699a68785614132301 false false 0x5414132301 0x798967 0xbcac89786c56451c false []
    f12 (by decide +kernel)

theorem end4343 : Excludes 13 6 29 0x281778155614132301 :=
  early ThreeLayers.validThirteen 0x281778155614132301 0x1778155614132301 0 (0x28,2,3,false,[2]) (by decide +kernel)

theorem end4344 (h : Pending) : Excludes 13 6 29 0x352604466745022301 :=
  shadow 0x352604466745022301 false true 0x201 0x35155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end4345 (h : Pending) : Excludes 13 6 29 0x9bbc9a48784656341201 :=
  shadow 0x9bbc9a48784656341201 false true 0x201 0x9a4878465634 0xbcab9c1201 false [9]
    h.p0 (by decide +kernel)

theorem end4346 : Excludes 13 6 29 0x8aacbc9a0558576745022301 :=
  shadow 0x8aacbc9a0558576745022301 false false 0x4668785614132301 0x9a 0xab9b8c7a695b4c3a291b0c false []
    f71 (by decide +kernel)

theorem end4347 (h : Pending) : Excludes 13 6 29 0xbcab055989576745022301 :=
  shadow 0xbcab055989576745022301 false true 0x201 0x6a9a68785634 0xab9a897867564534231b0c false []
    h.p0 (by decide +kernel)

theorem end4348 : Excludes 13 6 29 0x8aacbc9a58576745022301 :=
  shadow 0x8aacbc9a58576745022301 false false 0x4668785614132301 0x9a 0xab9b8c7a695b4c3a291b0c false [0]
    f71 (by decide +kernel)

theorem end4349 : Excludes 13 6 29 0x9c599bab89576745022301 :=
  shadow 0x9c599bab89576745022301 false false 0x8515576745132301 0x9a 0xbcac9c8c7a695b4c3a291b0c false [0]
    f73 (by decide +kernel)

theorem end4350 : Excludes 13 6 29 0x9c05599bab89576745022301 :=
  shadow 0x9c05599bab89576745022301 false false 0x8515576745132301 0x9a 0xbcac9c8c7a695b4c3a291b0c false []
    f73 (by decide +kernel)

theorem end4351 (h : Pending) : Excludes 13 6 29 0x9bbc9a786745341201 :=
  shadow 0x9bbc9a786745341201 false true 0x201 0x9a78674534 0xbcab9c1201 false [9]
    h.p0 (by decide +kernel)

theorem end4353 (h : Pending) : Excludes 13 6 29 0x4bab5989576745022301 :=
  shadow 0x4bab5989576745022301 false true 0x32301 0x2989276745 0xbc4535241a0c false [0]
    h.p1 (by decide +kernel)

theorem end4354 (h : Pending) : Excludes 13 6 29 0x8aab8925576745130201 :=
  shadow 0x8aab8925576745130201 false false 0x201 0x892557674513 0xbcac9a8c false [8]
    h.p0 (by decide +kernel)

theorem end4355 (h : Pending) : Excludes 13 6 29 0x4bab055989576745022301 :=
  shadow 0x4bab055989576745022301 false true 0x32301 0x2989276745 0xbc4535241a0c false []
    h.p1 (by decide +kernel)

theorem end4356 (h : Pending) : Excludes 13 6 29 0x8bab055989576745022301 :=
  shadow 0x8bab055989576745022301 false true 0x32301 0x7279896745 0xbc897968574635241a0c false []
    h.p1 (by decide +kernel)

theorem end4358 (h : Pending) : Excludes 13 6 29 0x5bab055989576745022301 :=
  shadow 0x5bab055989576745022301 false false 0x17671545132301 0x89 0xbcac9a8c79685a4c39281a0c false []
    h.p52 (by decide +kernel)

theorem end4359 : Excludes 13 6 29 0x89599bab89576745022301 :=
  early ThreeLayers.validThirteen 0x89599bab89576745022301 0x599bab89576745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end4360 (h : Pending) : Excludes 13 6 29 0x8aab8967161545132301 :=
  shadow 0x8aab8967161545132301 false false 0x17671545132301 0x89 0xbcac9a8c false [8]
    h.p52 (by decide +kernel)

theorem end4361 : Excludes 13 6 29 0x8905599bab89576745022301 :=
  early ThreeLayers.validThirteen 0x8905599bab89576745022301 0x5599bab89576745022301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end4363 : Excludes 13 6 29 0x8c9a0558576745022301 :=
  shadow 0x8c9a0558576745022301 false false 0x5414132301 0x8967 0x9a8a5a4c37261a0c false []
    f12 (by decide +kernel)

theorem end4365 (h : Pending) : Excludes 13 6 29 0x8aab893715576745132301 :=
  shadow 0x8aab893715576745132301 false false 0x37576745132301 0x8915 0xbcac9a8c false [8]
    h.p53 (by decide +kernel)

theorem end4366 (h : Pending) : Excludes 13 6 29 0x8aab89474656341201 :=
  shadow 0x8aab89474656341201 false true 0x201 0x8947465634 0xbcac9a8c1201 false [8]
    h.p0 (by decide +kernel)

theorem end4367 : Excludes 13 6 29 0x8c9a58576745022301 :=
  shadow 0x8c9a58576745022301 false false 0x5414132301 0x8967 0x9a8a5a4c37261a0c false [0]
    f12 (by decide +kernel)

theorem end4368 (h : Pending) : Excludes 13 6 29 0x8aab896745341201 :=
  shadow 0x8aab896745341201 false true 0x201 0x89674534 0xbcac9a8c1201 false [8]
    h.p0 (by decide +kernel)

theorem end4370 (h : Pending) : Excludes 13 6 29 0x7b05599bab89576745022301 :=
  shadow 0x7b05599bab89576745022301 false false 0x37576745132301 0x1589 0xbcac9a8c79685a4c39281a0c false []
    h.p53 (by decide +kernel)

theorem end4371 (h : Pending) : Excludes 13 6 29 0xac9a0558576745022301 :=
  shadow 0xac9a0558576745022301 false true 0x201 0x6968785634 0x9a897867564534231a0c false []
    h.p0 (by decide +kernel)

theorem end4372 (h : Pending) : Excludes 13 6 29 0x799a7814465634120201 :=
  shadow 0x799a7814465634120201 false false 0x201 0x781446563412 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end4373 : Excludes 13 6 29 0x199a78161545132301 :=
  early ThreeLayers.validThirteen 0x199a78161545132301 0x9a78161545132301 0 (0x19,0,1,false,[0,1]) (by decide +kernel)

theorem end4374 : Excludes 13 6 29 0x489a58576745022301 :=
  early ThreeLayers.validThirteen 0x489a58576745022301 0x9a58576745022301 0 (0x48,22,22,true,[7]) (by decide +kernel)

theorem end4375 : Excludes 13 6 29 0x489a0558576745022301 :=
  early ThreeLayers.validThirteen 0x489a0558576745022301 0x9a0558576745022301 0 (0x48,22,22,true,[7]) (by decide +kernel)

theorem end4377 (h : Pending) : Excludes 13 6 29 0x799a785624130201 :=
  shadow 0x799a785624130201 false false 0x201 0x78562413 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end4379 (h : Pending) : Excludes 13 6 29 0x4a9a0558576745022301 :=
  shadow 0x4a9a0558576745022301 false true 0x32301 0x28276745 0xbcac453524190c false []
    h.p1 (by decide +kernel)

theorem end4380 (h : Pending) : Excludes 13 6 29 0x6c188916671545132301 :=
  shadow 0x6c188916671545132301 false false 0x611545132301 0x78 0x89791c false []
    h.p27 (by decide +kernel)

theorem end4381 (h : Pending) : Excludes 13 6 29 0x5c055989576745022301 :=
  shadow 0x5c055989576745022301 false false 0x611545132301 0x78 0x9c8c7867564c3827190c false []
    h.p27 (by decide +kernel)

theorem end4382 : Excludes 13 6 29 0x899a0558576745022301 :=
  shadow 0x899a0558576745022301 false false 0x455614132301 0x78 0xbcac8c7867594c3827190c false []
    f26 (by decide +kernel)

theorem end4384 (h : Pending) : Excludes 13 6 29 0x799a78044656341201 :=
  shadow 0x799a78044656341201 false true 0x201 0x7814465634 0xbcac9c897c1201 false [7]
    h.p0 (by decide +kernel)

theorem end4385 (h : Pending) : Excludes 13 6 29 0x799a78561514132301 :=
  shadow 0x799a78561514132301 false false 0x465641132301 0x78 0xbcac9c897c14 false [7]
    h.p25 (by decide +kernel)

theorem end4386 (h : Pending) : Excludes 13 6 29 0x4a9a58576745022301 :=
  shadow 0x4a9a58576745022301 false true 0x32301 0x28276745 0xbcac453524190c false [0]
    h.p1 (by decide +kernel)

theorem end4387 (h : Pending) : Excludes 13 6 29 0x799a7856341201 :=
  shadow 0x799a7856341201 false true 0x201 0x785634 0xbcac9c897c1201 false [7]
    h.p0 (by decide +kernel)

theorem end4388 (h : Pending) : Excludes 13 6 29 0x5a9a0558576745022301 :=
  shadow 0x5a9a0558576745022301 false false 0x465641132301 0x78 0xbcac9c8978675c4c3827190c false []
    h.p25 (by decide +kernel)

theorem end4389 (h : Pending) : Excludes 13 6 29 0x68896745130201 :=
  shadow 0x68896745130201 false false 0x201 0x674513 0xbcac9c8c786c false [6]
    h.p0 (by decide +kernel)

theorem end4392 (h : Pending) : Excludes 13 6 29 0x2905599bab89576745022301 :=
  shadow 0x2905599bab89576745022301 true false 0x577989672545022301 5 0xbc9c8a7c6a4a true [7]
    h.p107 (by decide +kernel)

theorem end4393 : Excludes 13 6 29 0x289a0558576745022301 :=
  shadow 0x289a0558576745022301 false false 0x455614132301 0x78 0xbcac9c897c6c594c3624190c false []
    f26 (by decide +kernel)

theorem end4394 : Excludes 13 6 29 0x252604466745022301 :=
  early ThreeLayers.validThirteen 0x252604466745022301 0x2604466745022301 0 (0x25,6,6,false,[]) (by decide +kernel)

theorem end4395 : Excludes 13 6 29 0x342604466745022301 :=
  early ThreeLayers.validThirteen 0x342604466745022301 0x2604466745022301 0 (0x34,4,4,false,[]) (by decide +kernel)

theorem end4396 (h : Pending) : Excludes 13 6 29 0x6c2604466745022301 :=
  shadow 0x6c2604466745022301 false true 0x611545132301 0 0x7c675c3425170c false []
    h.p27 (by decide +kernel)

theorem end4398 : Excludes 13 6 29 0x362604466745022301 :=
  shadow 0x362604466745022301 false true 0x141545132301 0 0xbcac9c8c7c5c3425160c false []
    f29 (by decide +kernel)

theorem end4399 (h : Pending) : Excludes 13 6 29 0x28055989576745022301 :=
  shadow 0x28055989576745022301 false false 0x6376735452301 0 0xbcac9c8c786c584c382c180c false []
    h.p48 (by decide +kernel)

theorem end4400 (h : Pending) : Excludes 13 6 29 0x26055989576745022301 :=
  shadow 0x26055989576745022301 false true 0x201 0x322878355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end4401 (h : Pending) : Excludes 13 6 29 0x2bab055989576745022301 :=
  shadow 0x2bab055989576745022301 false true 0x32301 0x5989576745 0xbc231a0c false []
    h.p1 (by decide +kernel)

theorem end4403 (h : Pending) : Excludes 13 6 29 0x7a188916671545132301 :=
  shadow 0x7a188916671545132301 true false 0x161335452301 0x1778 0xbcac8979352402 true [10]
    h.p19 (by decide +kernel)

theorem end4404 (h : Pending) : Excludes 13 6 29 0x2c055989576745022301 :=
  shadow 0x2c055989576745022301 false false 0x201 0x4878465634 0x8979695949392c190c false []
    h.p0 (by decide +kernel)

theorem end4405 (h : Pending) : Excludes 13 6 29 0x78188916671545132301 :=
  shadow 0x78188916671545132301 true false 0x161335452301 0x1778 0xbcac9c8c352402 true [8]
    h.p19 (by decide +kernel)

theorem end4406 (h : Pending) : Excludes 13 6 29 0x68188916671545132301 :=
  shadow 0x68188916671545132301 false false 0x3376735452301 0 0xbcac9c78574635241c02 false []
    h.p47 (by decide +kernel)

theorem end4407 (h : Pending) : Excludes 13 6 29 0x2c0558576745022301 :=
  shadow 0x2c0558576745022301 false false 0x201 0x47465634 0x78685848382c180c false []
    h.p0 (by decide +kernel)

theorem end4408 (h : Pending) : Excludes 13 6 29 0x260558576745022301 :=
  shadow 0x260558576745022301 false true 0x32301 0x43466745 0xbcac9c8c5745372c1504 false [2]
    h.p1 (by decide +kernel)

theorem end4409 (h : Pending) : Excludes 13 6 29 0x3504466745022301 :=
  shadow 0x3504466745022301 false true 0x201 0x155634 0xbcac9c8c7c6c5c23140c false []
    h.p0 (by decide +kernel)

theorem end4410 (h : Pending) : Excludes 13 6 29 0x2a9a0558576745022301 :=
  shadow 0x2a9a0558576745022301 false true 0x32301 0x58576745 0xbcac23190c false []
    h.p1 (by decide +kernel)

theorem end4411 (h : Pending) : Excludes 13 6 29 0x1c2604466745022301 :=
  shadow 0x1c2604466745022301 false true 0x201 0x15355634 0x67574737120c false []
    h.p0 (by decide +kernel)

theorem end4412 : Excludes 13 6 29 0x562604466745022301 :=
  shadow 0x562604466745022301 false true 0x141545132301 0 0xbcac9c8c7c6c4535251c0c false []
    f29 (by decide +kernel)

theorem end4416 (h : Pending) : Excludes 13 6 29 0x488c3a166aacbc9a68785614132301 :=
  shadow 0x488c3a166aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b391559 0xbcac9c8c675747 true [8]
    h.p109 (by decide +kernel)

theorem end4417 (h : Pending) : Excludes 13 6 29 0x4a166a3cacbc9a3868785614132301 :=
  shadow 0x4a166a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x15593b37 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end4418 : Excludes 13 6 29 0x4916699a68785614132301 :=
  shadow 0x4916699a68785614132301 false false 0x4668785614132301 0 0xbcac9c6c1c false []
    f71 (by decide +kernel)

theorem end4419 (h : Pending) : Excludes 13 6 29 0x1c055989576745022301 :=
  shadow 0x1c055989576745022301 false true 0x201 0x4878465634 0x897969594939120c false []
    h.p0 (by decide +kernel)

theorem end4420 : Excludes 13 6 29 0x12055989576745022301 :=
  early ThreeLayers.validThirteen 0x12055989576745022301 0x55989576745022301 0 (0x12,2,2,false,[]) (by decide +kernel)

theorem end4423 (h : Pending) : Excludes 13 6 29 0x36055989576745022301 :=
  shadow 0x36055989576745022301 false true 0x32301 0x57675245 0xbcac9c8c786c28180c false []
    h.p1 (by decide +kernel)

theorem end4424 (h : Pending) : Excludes 13 6 29 0x38055989576745022301 :=
  shadow 0x38055989576745022301 false true 0x32301 0x52576745 0xbcac9c8c28180c false []
    h.p1 (by decide +kernel)

theorem end4425 (h : Pending) : Excludes 13 6 29 0x13055989576745022301 :=
  shadow 0x13055989576745022301 false true 0x201 0x4878465634 0xbcac9c8c7c6c5c4c3c120c false []
    h.p0 (by decide +kernel)

theorem end4426 : Excludes 13 6 29 0x29188916671545132301 :=
  early ThreeLayers.validThirteen 0x29188916671545132301 0x188916671545132301 0 (0x29,2,3,false,[2]) (by decide +kernel)

theorem end4427 (h : Pending) : Excludes 13 6 29 0x79188916671545132301 :=
  shadow 0x79188916671545132301 true false 0x16671335452301 0x18 0xbcac9c352402 true [9]
    h.p38 (by decide +kernel)

theorem end4428 (h : Pending) : Excludes 13 6 29 0x9a188916671545132301 :=
  shadow 0x9a188916671545132301 true false 0x16671335452301 0x18 0xbcac352402 true [10]
    h.p38 (by decide +kernel)

theorem end4429 (h : Pending) : Excludes 13 6 29 0x49188916671545132301 :=
  shadow 0x49188916671545132301 true false 0x16671335452301 0x18 0xbcac9c352402 true [9]
    h.p38 (by decide +kernel)

theorem end4430 (h : Pending) : Excludes 13 6 29 0x481778155614132301 :=
  shadow 0x481778155614132301 true false 0x155614132301 0x17 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end4432 : Excludes 13 6 29 0x8c04488a9a784656340201 :=
  shadow 0x8c04488a9a784656340201 false false 0x8515576745132301 0 0xac9c796c5a493c2a190c false []
    f73 (by decide +kernel)

theorem end4433 : Excludes 13 6 29 0x2804488a9a784656340201 :=
  shadow 0x2804488a9a784656340201 false false 0x8515576745132301 0 0xbcac9c796c58493c28190c false []
    f73 (by decide +kernel)

theorem end4434 (h : Pending) : Excludes 13 6 29 0x69188916671545132301 :=
  shadow 0x69188916671545132301 true false 0x16671335452301 0x18 0xbcac9c352402 true [9]
    h.p38 (by decide +kernel)

theorem end4435 (h : Pending) : Excludes 13 6 29 0x360558576745022301 :=
  shadow 0x360558576745022301 false true 0x32301 0x565245 0xbcac9c8c6c27170c false []
    h.p1 (by decide +kernel)

theorem end4436 : Excludes 13 6 29 0x41778155614132301 :=
  early ThreeLayers.validThirteen 0x41778155614132301 0x1778155614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end4438 : Excludes 13 6 29 0x7804488a9a784656340201 :=
  early ThreeLayers.validThirteen 0x7804488a9a784656340201 0x4488a9a784656340201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end4439 : Excludes 13 6 29 0x120558576745022301 :=
  early ThreeLayers.validThirteen 0x120558576745022301 0x558576745022301 0 (0x12,2,2,false,[]) (by decide +kernel)

theorem end4440 (h : Pending) : Excludes 13 6 29 0x130558576745022301 :=
  shadow 0x130558576745022301 false true 0x201 0x47465634 0xbcac9c8c7c6c5c4c3c120c false []
    h.p0 (by decide +kernel)

theorem end4441 (h : Pending) : Excludes 13 6 29 0x15055989576745022301 :=
  shadow 0x15055989576745022301 false false 0x17671545132301 0 0xbcac9c8c78574c38260c false []
    h.p52 (by decide +kernel)

theorem end4442 : Excludes 13 6 29 0x461778155614132301 :=
  shadow 0x461778155614132301 false false 0x5414132301 0x67 0xbcac9c8c7c6c5c451c false []
    f12 (by decide +kernel)

theorem end4444 (h : Pending) : Excludes 13 6 29 0x150558576745022301 :=
  shadow 0x150558576745022301 false false 0x4541132301 0x67 0xbcac9c8c4c3726140c false []
    h.p11 (by decide +kernel)

theorem end4445 : Excludes 13 6 29 0x4c1778155614132301 :=
  shadow 0x4c1778155614132301 false false 0x5414132301 0x67 0x78685c451c false []
    f12 (by decide +kernel)

theorem end4447 (h : Pending) : Excludes 13 6 29 0x6a04488a9a784656340201 :=
  shadow 0x6a04488a9a784656340201 false false 0x37576745132301 0x15 0xbcac9c89786c59483c29180c false []
    h.p53 (by decide +kernel)

theorem end4448 : Excludes 13 6 29 0x180558576745022301 :=
  shadow 0x180558576745022301 false false 0x5414132301 0x67 0xbcac9c8c4c3726150c false []
    f12 (by decide +kernel)

theorem end4449 (h : Pending) : Excludes 13 6 29 0x681778155614132301 :=
  shadow 0x681778155614132301 true false 0x155614132301 0x17 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end4450 (h : Pending) : Excludes 13 6 29 0x1c0558576745022301 :=
  shadow 0x1c0558576745022301 false true 0x201 0x47465634 0x7868584838120c false []
    h.p0 (by decide +kernel)

theorem end4453 (h : Pending) : Excludes 13 6 29 0x581778155614132301 :=
  shadow 0x581778155614132301 true false 0x155614132301 0x17 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end4454 (h : Pending) : Excludes 13 6 29 0x891778155614132301 :=
  shadow 0x891778155614132301 true false 0x155614132301 0x17 0xbcac9c true [9]
    h.p31 (by decide +kernel)

theorem end4455 : Excludes 13 6 29 0x8c0558576745022301 :=
  shadow 0x8c0558576745022301 false false 0x5414132301 0x67 0x584c3726180c false []
    f12 (by decide +kernel)

theorem end4456 : Excludes 13 6 29 0x480558576745022301 :=
  early ThreeLayers.validThirteen 0x480558576745022301 0x558576745022301 0 (0x48,22,22,true,[7]) (by decide +kernel)

theorem end4459 : Excludes 13 6 29 0x280558576745022301 :=
  shadow 0x280558576745022301 false false 0x455614132301 0 0xbcac9c8c7c6c574c3624170c false []
    f26 (by decide +kernel)

theorem end4460 (h : Pending) : Excludes 13 6 29 0x13022301 :=
  shadow 0x13022301 false true 0x201 0 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4461 (h : Pending) : Excludes 13 6 29 0x354656340201 :=
  shadow 0x354656340201 false false 0x201 0x5434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4462 (h : Pending) : Excludes 13 6 29 0x1345022301 :=
  shadow 0x1345022301 false true 0x201 0x34 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4463 (h : Pending) : Excludes 13 6 29 0x46576745130201 :=
  shadow 0x46576745130201 false false 0x201 0x654513 0xbcac9c8c7c6c564c false [4]
    h.p0 (by decide +kernel)

theorem end4464 (h : Pending) : Excludes 13 6 29 0x136745022301 :=
  shadow 0x136745022301 false true 0x201 0x5634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4465 : Excludes 13 6 29 0x46155614132301 :=
  shadow 0x46155614132301 false false 0x5414132301 0 0xbcac9c8c7c6c5c451c false [1]
    f12 (by decide +kernel)

theorem end4466 (h : Pending) : Excludes 13 6 29 0x354656341201 :=
  shadow 0x354656341201 false true 0x201 0x5434 0xbcac9c8c7c6c5c453c1201 false [3]
    h.p0 (by decide +kernel)

theorem end4467 (h : Pending) : Excludes 13 6 29 0x5768785624130201 :=
  shadow 0x5768785624130201 false false 0x201 0x76562413 0xbcac9c8c7c675c false [5]
    h.p0 (by decide +kernel)

theorem end4468 (h : Pending) : Excludes 13 6 29 0x1358576745022301 :=
  shadow 0x1358576745022301 false true 0x201 0x47465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4469 (h : Pending) : Excludes 13 6 29 0x573868785614132301 :=
  shadow 0x573868785614132301 false true 0x201 0x6047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end4470 : Excludes 13 6 29 0x4678155614132301 :=
  shadow 0x4678155614132301 false false 0x5414132301 0x67 0xbcac9c8c7c6c5c451c false [1]
    f12 (by decide +kernel)

theorem end4471 (h : Pending) : Excludes 13 6 29 0x35784656341201 :=
  shadow 0x35784656341201 false true 0x201 0x675434 0xbcac9c8c7c6c5c453c1201 false [3]
    h.p0 (by decide +kernel)

theorem end4472 (h : Pending) : Excludes 13 6 29 0x135989576745022301 :=
  shadow 0x135989576745022301 false true 0x201 0x4878465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4473 (h : Pending) : Excludes 13 6 29 0x68397989671545132301 :=
  shadow 0x68397989671545132301 false true 0x201 0x604878465634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end4474 (h : Pending) : Excludes 13 6 29 0x68597989671545132301 :=
  shadow 0x68597989671545132301 false true 0x201 0x804878465634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end4475 (h : Pending) : Excludes 13 6 29 0x6879896745341201 :=
  shadow 0x6879896745341201 false true 0x201 0x87674534 0xbcac9c8c786c1201 false [6]
    h.p0 (by decide +kernel)

theorem end4476 (h : Pending) : Excludes 13 6 29 0x3bbc4a288a9a78144656340201 :=
  shadow 0x3bbc4a288a9a78144656340201 false false 0x597989671545132301 0xa74a 0xbcac9c8c7c6c5a453c2a04 false [3]
    h.p85 (by decide +kernel)

theorem end4477 (h : Pending) : Excludes 13 6 29 0x1bbc4a288a9a78144656340201 :=
  shadow 0x1bbc4a288a9a78144656340201 false false 0x201 0x4a288a9a7814465634 0xbc1c false [1]
    h.p0 (by decide +kernel)

theorem end4478 (h : Pending) : Excludes 13 6 29 0x1bbc684a288a9a78144656340201 :=
  shadow 0x1bbc684a288a9a78144656340201 false false 0x201 0x684a288a9a7814465634 0xbc1c false [1]
    h.p0 (by decide +kernel)

theorem end4479 (h : Pending) : Excludes 13 6 29 0x9bbc4a288a9a78144656340201 :=
  shadow 0x9bbc4a288a9a78144656340201 false false 0x201 0xab4928897814465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end4480 (h : Pending) : Excludes 13 6 29 0x9bbc684a288a9a78144656340201 :=
  shadow 0x9bbc684a288a9a78144656340201 false false 0x201 0xab684928897814465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end4481 (h : Pending) : Excludes 13 6 29 0x2bbc4a288a9a78144656340201 :=
  shadow 0x2bbc4a288a9a78144656340201 false false 0x201 0x4a288a9a7814465634 0xbc2c false [2]
    h.p0 (by decide +kernel)

theorem end4483 : Excludes 13 6 29 0x12022301 :=
  early ThreeLayers.validThirteen 0x12022301 0x22301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end4486 (h : Pending) : Excludes 13 6 29 0x4c45022301 :=
  shadow 0x4c45022301 false false 0x201 0x34 0x4c3423150c false [0]
    h.p0 (by decide +kernel)

theorem end4487 : Excludes 13 6 29 0x125989576745022301 :=
  early ThreeLayers.validThirteen 0x125989576745022301 0x5989576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end4489 (h : Pending) : Excludes 13 6 29 0x132445022301 :=
  shadow 0x132445022301 true false 0x13340201 0 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end4491 : Excludes 13 6 29 0x142445022301 :=
  early ThreeLayers.validThirteen 0x142445022301 0x2445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end4492 (h : Pending) : Excludes 13 6 29 0x34474656341201 :=
  shadow 0x34474656341201 true false 0x3656341201 0 0xbcac9c8c7c6c true [6]
    h.p10 (by decide +kernel)

theorem end4493 : Excludes 13 6 29 0x1245022301 :=
  early ThreeLayers.validThirteen 0x1245022301 0x45022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end4495 (h : Pending) : Excludes 13 6 29 0x214132301 :=
  shadow 0x214132301 false true 0x201 0x23 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4497 (h : Pending) : Excludes 13 6 29 0x114132301 :=
  shadow 0x114132301 false true 0x201 0x23 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4500 (h : Pending) : Excludes 13 6 29 0x1346672445022301 :=
  shadow 0x1346672445022301 true false 0x13340201 0x3556 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end4501 (h : Pending) : Excludes 13 6 29 0x13672445022301 :=
  shadow 0x13672445022301 true false 0x13340201 0x56 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end4503 : Excludes 13 6 29 0x2625576745022301 :=
  early ThreeLayers.validThirteen 0x2625576745022301 0x25576745022301 0 (0x26,0,2,false,[0,2]) (by decide +kernel)

theorem end4504 (h : Pending) : Excludes 13 6 29 0x35474656340201 :=
  shadow 0x35474656340201 false false 0x201 0x565434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4505 (h : Pending) : Excludes 13 6 29 0x45474656340201 :=
  shadow 0x45474656340201 false false 0x201 0x464534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end4506 : Excludes 13 6 29 0x2c155614132301 :=
  early ThreeLayers.validThirteen 0x2c155614132301 0x155614132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end4507 : Excludes 13 6 29 0x45576745022301 :=
  early ThreeLayers.validThirteen 0x45576745022301 0x576745022301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end4508 : Excludes 13 6 29 0x14672445022301 :=
  early ThreeLayers.validThirteen 0x14672445022301 0x672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end4509 (h : Pending) : Excludes 13 6 29 0x3489474656341201 :=
  shadow 0x3489474656341201 true false 0x3656341201 0x78 0xbcac9c8c7c6c true [6]
    h.p10 (by decide +kernel)

theorem end4510 : Excludes 13 6 29 0x126745022301 :=
  early ThreeLayers.validThirteen 0x126745022301 0x6745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end4511 (h : Pending) : Excludes 13 6 29 0x466745130201 :=
  shadow 0x466745130201 false false 0x201 0x4513 0xbcac9c8c7c6c564c false [4]
    h.p0 (by decide +kernel)

theorem end4513 (h : Pending) : Excludes 13 6 29 0x3514465634120201 :=
  shadow 0x3514465634120201 false false 0x201 0x15543412 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4514 (h : Pending) : Excludes 13 6 29 0x21545132301 :=
  shadow 0x21545132301 false true 0x201 0x2434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4515 (h : Pending) : Excludes 13 6 29 0x41545132301 :=
  shadow 0x41545132301 false true 0x201 0x2434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4516 (h : Pending) : Excludes 13 6 29 0x35144656340201 :=
  shadow 0x35144656340201 false false 0x201 0x155434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4517 (h : Pending) : Excludes 13 6 29 0x3545022301 :=
  shadow 0x3545022301 false true 0x201 0x34 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end4518 (h : Pending) : Excludes 13 6 29 0x25614132301 :=
  shadow 0x25614132301 false true 0x201 0x4523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4519 (h : Pending) : Excludes 13 6 29 0x35044656341201 :=
  shadow 0x35044656341201 true false 0x13340201 0x25 0xbcac9c8c7c6c45352512 true [6]
    h.p3 (by decide +kernel)

theorem end4521 : Excludes 13 6 29 0x1514465634120201 :=
  early ThreeLayers.validThirteen 0x1514465634120201 0x14465634120201 0 (0x15,0,1,false,[0,1]) (by decide +kernel)

theorem end4523 : Excludes 13 6 29 0x24161545132301 :=
  early ThreeLayers.validThirteen 0x24161545132301 0x161545132301 0 (0x24,2,3,false,[1,2]) (by decide +kernel)

theorem end4524 : Excludes 13 6 29 0x34465634120201 :=
  early ThreeLayers.validThirteen 0x34465634120201 0x465634120201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end4525 (h : Pending) : Excludes 13 6 29 0x455634120201 :=
  shadow 0x455634120201 false false 0x201 0x3412 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end4526 (h : Pending) : Excludes 13 6 29 0x13462445022301 :=
  shadow 0x13462445022301 true false 0x2445131201 0 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end4528 (h : Pending) : Excludes 13 6 29 0x15144656340201 :=
  shadow 0x15144656340201 false false 0x201 0x144534 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end4529 (h : Pending) : Excludes 13 6 29 0x15614132301 :=
  shadow 0x15614132301 false true 0x201 0x4523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4531 : Excludes 13 6 29 0x26155614132301 :=
  early ThreeLayers.validThirteen 0x26155614132301 0x155614132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end4533 : Excludes 13 6 29 0x12161545132301 :=
  early ThreeLayers.validThirteen 0x12161545132301 0x161545132301 0 (0x12,0,1,false,[0,1]) (by decide +kernel)

theorem end4534 : Excludes 13 6 29 0x4155614132301 :=
  early ThreeLayers.validThirteen 0x4155614132301 0x155614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end4536 (h : Pending) : Excludes 13 6 29 0x5c45022301 :=
  shadow 0x5c45022301 false true 0x201 0x34 0x453423150c false [0]
    h.p0 (by decide +kernel)

theorem end4537 (h : Pending) : Excludes 13 6 29 0x451514132301 :=
  shadow 0x451514132301 true false 0x23131201 0 0xbcac9c8c7c6c5c3c2404 true [3]
    h.p6 (by decide +kernel)

theorem end4538 (h : Pending) : Excludes 13 6 29 0x4c34120201 :=
  shadow 0x4c34120201 false true 0x201 0x34 0x24130c false [0]
    h.p0 (by decide +kernel)

theorem end4539 (h : Pending) : Excludes 13 6 29 0x121545132301 :=
  shadow 0x121545132301 true false 0x23131201 0 0xbcac9c8c7c6c5c3c04 true [3]
    h.p6 (by decide +kernel)

theorem end4540 (h : Pending) : Excludes 13 6 29 0x137989672445022301 :=
  shadow 0x137989672445022301 true false 0x13340201 0x687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end4541 : Excludes 13 6 29 0x147989672445022301 :=
  early ThreeLayers.validThirteen 0x147989672445022301 0x7989672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end4543 (h : Pending) : Excludes 13 6 29 0x268785614132301 :=
  shadow 0x268785614132301 false true 0x201 0x57674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4544 (h : Pending) : Excludes 13 6 29 0x23868785614132301 :=
  shadow 0x23868785614132301 false true 0x201 0x757674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4546 (h : Pending) : Excludes 13 6 29 0x168785614132301 :=
  shadow 0x168785614132301 false true 0x201 0x57674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4547 (h : Pending) : Excludes 13 6 29 0x123868785614132301 :=
  shadow 0x123868785614132301 false false 0x37576745132301 0 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end4548 (h : Pending) : Excludes 13 6 29 0x4c576745022301 :=
  shadow 0x4c576745022301 false false 0x201 0x165634 0x67574c3423170c false [0]
    h.p0 (by decide +kernel)

theorem end4549 (h : Pending) : Excludes 13 6 29 0x1347672445022301 :=
  shadow 0x1347672445022301 true false 0x13340201 0x3656 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end4550 (h : Pending) : Excludes 13 6 29 0x36576745022301 :=
  shadow 0x36576745022301 false true 0x32301 0x5245 0xbcac9c8c7c6c26160c false [0]
    h.p1 (by decide +kernel)

theorem end4551 (h : Pending) : Excludes 13 6 29 0x357814465634120201 :=
  shadow 0x357814465634120201 false false 0x201 0x6715543412 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4552 (h : Pending) : Excludes 13 6 29 0x2785614132301 :=
  shadow 0x2785614132301 false true 0x201 0x674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4553 (h : Pending) : Excludes 13 6 29 0x3578044656341201 :=
  shadow 0x3578044656341201 true false 0x13340201 0x6725 0xbcac9c8c7c6c45352512 true [6]
    h.p3 (by decide +kernel)

theorem end4555 : Excludes 13 6 29 0x157814465634120201 :=
  early ThreeLayers.validThirteen 0x157814465634120201 0x7814465634120201 0 (0x15,0,1,false,[0,1]) (by decide +kernel)

theorem end4557 (h : Pending) : Excludes 13 6 29 0x3548784656340201 :=
  shadow 0x3548784656340201 false false 0x201 0x57675434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4558 : Excludes 13 6 29 0x2478161545132301 :=
  early ThreeLayers.validThirteen 0x2478161545132301 0x78161545132301 0 (0x24,2,3,false,[1,2]) (by decide +kernel)

theorem end4559 (h : Pending) : Excludes 13 6 29 0x3578144656340201 :=
  shadow 0x3578144656340201 false false 0x201 0x67155434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4560 : Excludes 13 6 29 0x3478465634120201 :=
  early ThreeLayers.validThirteen 0x3478465634120201 0x78465634120201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end4561 (h : Pending) : Excludes 13 6 29 0x47785634120201 :=
  shadow 0x47785634120201 false false 0x201 0x563412 0xbcac9c8c7c4c false [4]
    h.p0 (by decide +kernel)

theorem end4562 (h : Pending) : Excludes 13 6 29 0x1378462445022301 :=
  shadow 0x1378462445022301 true false 0x2445131201 0x67 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end4564 (h : Pending) : Excludes 13 6 29 0x1578144656340201 :=
  shadow 0x1578144656340201 false false 0x201 0x67144534 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end4565 : Excludes 13 6 29 0x4748784656340201 :=
  shadow 0x4748784656340201 false false 0x141545132301 0 0xbcac9c8c7c6c57463c27160c false [0]
    f29 (by decide +kernel)

theorem end4566 (h : Pending) : Excludes 13 6 29 0x4548784656340201 :=
  shadow 0x4548784656340201 false false 0x201 0x47674534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end4567 (h : Pending) : Excludes 13 6 29 0x6778155614132301 :=
  shadow 0x6778155614132301 true false 0x5114132301 0x67 0xbcac9c8c7c15 true [7]
    h.p15 (by decide +kernel)

theorem end4568 : Excludes 13 6 29 0x2c16671545132301 :=
  early ThreeLayers.validThirteen 0x2c16671545132301 0x16671545132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end4569 (h : Pending) : Excludes 13 6 29 0x1778144656340201 :=
  shadow 0x1778144656340201 false false 0x201 0x14465634 0xbcac9c8c7c1c false [1]
    h.p0 (by decide +kernel)

theorem end4570 (h : Pending) : Excludes 13 6 29 0x1c15576745022301 :=
  shadow 0x1c15576745022301 false false 0x611545132301 0 0x6c4c3724160c false [0]
    h.p27 (by decide +kernel)

theorem end4571 : Excludes 13 6 29 0x4778155614132301 :=
  shadow 0x4778155614132301 false false 0x455614132301 0 0xbcac9c8c7c675c1c false [1]
    f26 (by decide +kernel)

theorem end4572 (h : Pending) : Excludes 13 6 29 0x1785614132301 :=
  shadow 0x1785614132301 false true 0x201 0x674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4574 : Excludes 13 6 29 0x2678155614132301 :=
  early ThreeLayers.validThirteen 0x2678155614132301 0x78155614132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end4575 : Excludes 13 6 29 0x2878155614132301 :=
  early ThreeLayers.validThirteen 0x2878155614132301 0x78155614132301 0 (0x28,2,3,false,[1,2]) (by decide +kernel)

theorem end4577 : Excludes 13 6 29 0x1278161545132301 :=
  early ThreeLayers.validThirteen 0x1278161545132301 0x78161545132301 0 (0x12,0,1,false,[0,1]) (by decide +kernel)

theorem end4580 : Excludes 13 6 29 0x478155614132301 :=
  early ThreeLayers.validThirteen 0x478155614132301 0x78155614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end4581 : Excludes 13 6 29 0x1258576745022301 :=
  early ThreeLayers.validThirteen 0x1258576745022301 0x58576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end4582 (h : Pending) : Excludes 13 6 29 0x1778044656341201 :=
  shadow 0x1778044656341201 false true 0x201 0x14465634 0xbcac9c8c7c2c1c01 false [1]
    h.p0 (by decide +kernel)

theorem end4583 (h : Pending) : Excludes 13 6 29 0x5778561514132301 :=
  shadow 0x5778561514132301 false false 0x465641132301 0 0xbcac9c8c7c5c14 false [5]
    h.p25 (by decide +kernel)

theorem end4585 : Excludes 13 6 29 0x4858576745022301 :=
  early ThreeLayers.validThirteen 0x4858576745022301 0x58576745022301 0 (0x48,22,22,true,[7]) (by decide +kernel)

theorem end4586 (h : Pending) : Excludes 13 6 29 0x57785624130201 :=
  shadow 0x57785624130201 false false 0x201 0x562413 0xbcac9c8c7c675c false [5]
    h.p0 (by decide +kernel)

theorem end4588 (h : Pending) : Excludes 13 6 29 0x5c6745022301 :=
  shadow 0x5c6745022301 false true 0x201 0x5634 0x6757473423170c false [0]
    h.p0 (by decide +kernel)

theorem end4589 (h : Pending) : Excludes 13 6 29 0x2671545132301 :=
  shadow 0x2671545132301 false true 0x201 0x562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4590 (h : Pending) : Excludes 13 6 29 0x4671545132301 :=
  shadow 0x4671545132301 false true 0x201 0x562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4591 (h : Pending) : Excludes 13 6 29 0x153868785614132301 :=
  shadow 0x153868785614132301 true false 0x155614132301 0 0xbcac9c8c true []
    h.p31 (by decide +kernel)

theorem end4592 (h : Pending) : Excludes 13 6 29 0x356745022301 :=
  shadow 0x356745022301 false true 0x201 0x5634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end4593 (h : Pending) : Excludes 13 6 29 0x4625576745130201 :=
  shadow 0x4625576745130201 false false 0x201 0x26654513 0xbcac9c8c7c6c564c false [4]
    h.p0 (by decide +kernel)

theorem end4594 : Excludes 13 6 29 0x2716671545132301 :=
  early ThreeLayers.validThirteen 0x2716671545132301 0x16671545132301 0 (0x27,2,3,false,[1,2]) (by decide +kernel)

theorem end4595 (h : Pending) : Excludes 13 6 29 0x4716671545132301 :=
  shadow 0x4716671545132301 true false 0x161335452301 0 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end4597 : Excludes 13 6 29 0x1667161545132301 :=
  early ThreeLayers.validThirteen 0x1667161545132301 0x67161545132301 0 (0x16,0,1,false,[0,1]) (by decide +kernel)

theorem end4600 : Excludes 13 6 29 0x2467161545132301 :=
  early ThreeLayers.validThirteen 0x2467161545132301 0x67161545132301 0 (0x24,2,3,false,[1,2]) (by decide +kernel)

theorem end4601 (h : Pending) : Excludes 13 6 29 0x2625576745130201 :=
  shadow 0x2625576745130201 false false 0x201 0x25564513 0xbcac9c8c7c6c2c false [2]
    h.p0 (by decide +kernel)

theorem end4602 (h : Pending) : Excludes 13 6 29 0x1325576745022301 :=
  shadow 0x1325576745022301 false true 0x201 0x14465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4603 (h : Pending) : Excludes 13 6 29 0x23715576745132301 :=
  shadow 0x23715576745132301 false true 0x201 0x624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4605 : Excludes 13 6 29 0x1267161545132301 :=
  early ThreeLayers.validThirteen 0x1267161545132301 0x67161545132301 0 (0x12,0,1,false,[0,1]) (by decide +kernel)

theorem end4606 (h : Pending) : Excludes 13 6 29 0x35474656341201 :=
  shadow 0x35474656341201 true false 0x3656341201 0 0xbcac9c8c7c6c45 true [6]
    h.p10 (by decide +kernel)

theorem end4607 (h : Pending) : Excludes 13 6 29 0x4c465634120201 :=
  shadow 0x4c465634120201 true false 0x4534120201 0 0x6c5636 true [6]
    h.p9 (by decide +kernel)

theorem end4608 (h : Pending) : Excludes 13 6 29 0x45671514132301 :=
  shadow 0x45671514132301 true false 0x23131201 0x45 0xbcac9c8c7c5c463c2606 true [3]
    h.p6 (by decide +kernel)

theorem end4609 (h : Pending) : Excludes 13 6 29 0x4c5634120201 :=
  shadow 0x4c5634120201 false true 0x201 0x5634 0x24130c false [0]
    h.p0 (by decide +kernel)

theorem end4610 (h : Pending) : Excludes 13 6 29 0x12671545132301 :=
  shadow 0x12671545132301 true false 0x23131201 0x45 0xbcac9c8c7c5c463c06 true [3]
    h.p6 (by decide +kernel)

theorem end4611 (h : Pending) : Excludes 13 6 29 0x1615576745132301 :=
  shadow 0x1615576745132301 true false 0x161335452301 0 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end4612 (h : Pending) : Excludes 13 6 29 0x163715576745132301 :=
  shadow 0x163715576745132301 true false 0x161335452301 0 0xbcac9c8c7c352402 true []
    h.p19 (by decide +kernel)

theorem end4613 (h : Pending) : Excludes 13 6 29 0x1215576745132301 :=
  shadow 0x1215576745132301 true false 0x161335452301 0 0xbcac9c8c7c5c463c26 true [3]
    h.p19 (by decide +kernel)

theorem end4614 (h : Pending) : Excludes 13 6 29 0x123715576745132301 :=
  shadow 0x123715576745132301 true false 0x161335452301 0 0xbcac9c8c7c463526 true []
    h.p19 (by decide +kernel)

theorem end4615 (h : Pending) : Excludes 13 6 29 0x67155614132301 :=
  shadow 0x67155614132301 true false 0x5114132301 0 0xbcac9c8c7c15 true [7]
    h.p15 (by decide +kernel)

theorem end4617 : Excludes 13 6 29 0x4c155614132301 :=
  shadow 0x4c155614132301 false false 0x5414132301 0 0x5c451c false [1]
    f12 (by decide +kernel)

theorem end4619 (h : Pending) : Excludes 13 6 29 0x8aab8937576745132301 :=
  shadow 0x8aab8937576745132301 false false 0x37576745132301 0x89 0xbcac9a8c false [8]
    h.p53 (by decide +kernel)

theorem end4621 (h : Pending) : Excludes 13 6 29 0x6a8a9a78465634120201 :=
  shadow 0x6a8a9a78465634120201 false false 0x37576745132301 0x89 0xbcac9c89786c59483c29180c false [0]
    h.p53 (by decide +kernel)

theorem end4622 (h : Pending) : Excludes 13 6 29 0x29a68785614132301 :=
  shadow 0x29a68785614132301 false true 0x201 0x8957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4623 (h : Pending) : Excludes 13 6 29 0x29a3868785614132301 :=
  shadow 0x29a3868785614132301 false true 0x201 0x890757674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4624 (h : Pending) : Excludes 13 6 29 0x899a78465634120201 :=
  shadow 0x899a78465634120201 false false 0x201 0x7846563412 0xbcac9c8c false [8]
    h.p0 (by decide +kernel)

theorem end4625 (h : Pending) : Excludes 13 6 29 0x358a9a78144656340201 :=
  shadow 0x358a9a78144656340201 false false 0x201 0x798967155434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4626 (h : Pending) : Excludes 13 6 29 0x138a9a78462445022301 :=
  shadow 0x138a9a78462445022301 true false 0x2445131201 0x798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end4628 (h : Pending) : Excludes 13 6 29 0x158a9a78144656340201 :=
  shadow 0x158a9a78144656340201 false false 0x201 0x798967144534 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end4629 (h : Pending) : Excludes 13 6 29 0x354a8a9a78144656340201 :=
  shadow 0x354a8a9a78144656340201 false false 0x201 0x59798967155434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4630 (h : Pending) : Excludes 13 6 29 0x136a8a9a78462445022301 :=
  shadow 0x136a8a9a78462445022301 true false 0x2445131201 0x49798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end4631 (h : Pending) : Excludes 13 6 29 0x154a8a9a78144656340201 :=
  shadow 0x154a8a9a78144656340201 true false 0x23131201 0x79896745 0xbcac89796949342504 true []
    h.p6 (by decide +kernel)

theorem end4632 (h : Pending) : Excludes 13 6 29 0x19a68785614132301 :=
  shadow 0x19a68785614132301 false true 0x201 0x8957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4633 (h : Pending) : Excludes 13 6 29 0x129a3868785614132301 :=
  shadow 0x129a3868785614132301 false false 0x37576745132301 0x89 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end4634 (h : Pending) : Excludes 13 6 29 0x8a9a78155614132301 :=
  shadow 0x8a9a78155614132301 true false 0x155614132301 0x78 0xbcac79 true [10]
    h.p31 (by decide +kernel)

theorem end4635 (h : Pending) : Excludes 13 6 29 0x199a3868785614132301 :=
  shadow 0x199a3868785614132301 true false 0x155614132301 0x78 0xbcac8c6859 true []
    h.p31 (by decide +kernel)

theorem end4636 (h : Pending) : Excludes 13 6 29 0x2397989671545132301 :=
  shadow 0x2397989671545132301 false true 0x201 0x86878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4637 (h : Pending) : Excludes 13 6 29 0x457989671445132301 :=
  shadow 0x457989671445132301 true false 0x23131201 0x576745 0xbcac9c7c685c483c2808 true [3]
    h.p6 (by decide +kernel)

theorem end4638 (h : Pending) : Excludes 13 6 29 0x127989671545132301 :=
  shadow 0x127989671545132301 true false 0x23131201 0x576745 0xbcac9c7c685c483c08 true [3]
    h.p6 (by decide +kernel)

theorem end4639 (h : Pending) : Excludes 13 6 29 0x12397989671545132301 :=
  shadow 0x12397989671545132301 true false 0x23131201 0x576745 0xbcac9c6857483708 true []
    h.p6 (by decide +kernel)

theorem end4640 (h : Pending) : Excludes 13 6 29 0x14597989671545132301 :=
  shadow 0x14597989671545132301 true false 0x23131201 0x37576745 0xbcac9c7c685c483c2808 true [3]
    h.p6 (by decide +kernel)

theorem end4641 (h : Pending) : Excludes 13 6 29 0x14397989671545132301 :=
  shadow 0x14397989671545132301 false false 0x37576745132301 0x18 0xbcac9c8c786c584c1c false [1]
    h.p53 (by decide +kernel)

theorem end4642 (h : Pending) : Excludes 13 6 29 0x12597989671545132301 :=
  shadow 0x12597989671545132301 true false 0x23131201 0x37576745 0xbcac9c7c685c483c08 true [3]
    h.p6 (by decide +kernel)

theorem end4643 (h : Pending) : Excludes 13 6 29 0x1889576745130201 :=
  shadow 0x1889576745130201 false true 0x32301 0x576745 0xbcac9c8c1c03 false [1]
    h.p1 (by decide +kernel)

theorem end4644 : Excludes 13 6 29 0x788a9a78465634120201 :=
  early ThreeLayers.validThirteen 0x788a9a78465634120201 0x8a9a78465634120201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end4645 (h : Pending) : Excludes 13 6 29 0x27989671545132301 :=
  shadow 0x27989671545132301 false true 0x201 0x6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4646 (h : Pending) : Excludes 13 6 29 0x2597989671545132301 :=
  shadow 0x2597989671545132301 false true 0x201 0x486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4647 (h : Pending) : Excludes 13 6 29 0x138947672445022301 :=
  shadow 0x138947672445022301 true false 0x13340201 0x783656 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end4648 (h : Pending) : Excludes 13 6 29 0x3689576745022301 :=
  shadow 0x3689576745022301 false true 0x32301 0x675245 0xbcac9c8c786c28180c false [0]
    h.p1 (by decide +kernel)

theorem end4649 (h : Pending) : Excludes 13 6 29 0x4989576745022301 :=
  shadow 0x4989576745022301 false true 0x32301 0x276745 0xbcac9c453524180c false [0]
    h.p1 (by decide +kernel)

theorem end4650 (h : Pending) : Excludes 13 6 29 0x3878465634120201 :=
  shadow 0x3878465634120201 true false 0x4534120201 0x67 0xbcac9c8c6c564734 true [6]
    h.p9 (by decide +kernel)

theorem end4651 (h : Pending) : Excludes 13 6 29 0x8a9a58576745022301 :=
  shadow 0x8a9a58576745022301 true false 0x24341201 0x577856 0xbcac9c8c7c564938271605 true [7]
    h.p8 (by decide +kernel)

theorem end4652 (h : Pending) : Excludes 13 6 29 0x799a784656341201 :=
  shadow 0x799a784656341201 false true 0x201 0x78465634 0xbcac9c897c1201 false [7]
    h.p0 (by decide +kernel)

theorem end4653 (h : Pending) : Excludes 13 6 29 0x179896745341201 :=
  shadow 0x179896745341201 true false 0x4534120201 0x67 0xbcac9c68 true [9]
    h.p9 (by decide +kernel)

theorem end4654 (h : Pending) : Excludes 13 6 29 0x563a6aacbc9a68785614132301 :=
  shadow 0x563a6aacbc9a68785614132301 true false 0x161335452301 0xa38b8a9a78 0x8c584b3a291807 true [8]
    h.p19 (by decide +kernel)

theorem end4655 (h : Pending) : Excludes 13 6 29 0x468925576745130201 :=
  shadow 0x468925576745130201 false false 0x201 0x7826654513 0xbcac9c8c7c6c564c false [4]
    h.p0 (by decide +kernel)

theorem end4656 : Excludes 13 6 29 0x248967161545132301 :=
  early ThreeLayers.validThirteen 0x248967161545132301 0x8967161545132301 0 (0x24,2,3,false,[1,2]) (by decide +kernel)

theorem end4657 (h : Pending) : Excludes 13 6 29 0x289671545132301 :=
  shadow 0x289671545132301 false true 0x201 0x78562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4658 (h : Pending) : Excludes 13 6 29 0x489671545132301 :=
  shadow 0x489671545132301 false true 0x201 0x78562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4659 : Excludes 13 6 29 0x278916671545132301 :=
  early ThreeLayers.validThirteen 0x278916671545132301 0x8916671545132301 0 (0x27,2,3,false,[1,2]) (by decide +kernel)

theorem end4660 (h : Pending) : Excludes 13 6 29 0x478916671545132301 :=
  shadow 0x478916671545132301 true false 0x161335452301 0x78 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end4663 (h : Pending) : Excludes 13 6 29 0x268925576745130201 :=
  shadow 0x268925576745130201 false false 0x201 0x7825564513 0xbcac9c8c7c6c2c false [2]
    h.p0 (by decide +kernel)

theorem end4664 (h : Pending) : Excludes 13 6 29 0x138925576745022301 :=
  shadow 0x138925576745022301 false true 0x201 0x7814465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4665 (h : Pending) : Excludes 13 6 29 0x2893715576745132301 :=
  shadow 0x2893715576745132301 false true 0x201 0x780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4666 (h : Pending) : Excludes 13 6 29 0x3589474656341201 :=
  shadow 0x3589474656341201 true false 0x3656341201 0x78 0xbcac9c8c7c6c45 true [6]
    h.p10 (by decide +kernel)

theorem end4667 (h : Pending) : Excludes 13 6 29 0x4c78465634120201 :=
  shadow 0x4c78465634120201 true false 0x4534120201 0x67 0x8c7c6c5838 true [6]
    h.p9 (by decide +kernel)

theorem end4668 (h : Pending) : Excludes 13 6 29 0x576968785614132301 :=
  shadow 0x576968785614132301 false true 0x32301 0x58576745 0xbcac9c7c675c4837261504 false [5]
    h.p1 (by decide +kernel)

theorem end4669 (h : Pending) : Excludes 13 6 29 0x465989576745130201 :=
  shadow 0x465989576745130201 false false 0x201 0x6878654513 0xbcac9c8c7c6c564c false [4]
    h.p0 (by decide +kernel)

theorem end4670 (h : Pending) : Excludes 13 6 29 0x174a8a9a78144656340201 :=
  shadow 0x174a8a9a78144656340201 true false 0x16671335452301 8 0xbcac786858483828 true []
    h.p38 (by decide +kernel)

theorem end4671 : Excludes 13 6 29 0x168967161545132301 :=
  early ThreeLayers.validThirteen 0x168967161545132301 0x8967161545132301 0 (0x16,0,1,false,[0,1]) (by decide +kernel)

theorem end4672 (h : Pending) : Excludes 13 6 29 0x13477989672445022301 :=
  shadow 0x13477989672445022301 true false 0x13340201 0x36687856 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end4673 : Excludes 13 6 29 0x585989576745130201 :=
  shadow 0x585989576745130201 false false 0x141545132301 0x67 0xbcac9c8c68564c3728160c false [0]
    f29 (by decide +kernel)

theorem end4674 (h : Pending) : Excludes 13 6 29 0x565989576745130201 :=
  shadow 0x565989576745130201 false false 0x201 0x5878564513 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end4676 : Excludes 13 6 29 0x128967161545132301 :=
  early ThreeLayers.validThirteen 0x128967161545132301 0x8967161545132301 0 (0x12,0,1,false,[0,1]) (by decide +kernel)

theorem end4677 (h : Pending) : Excludes 13 6 29 0x4589671514132301 :=
  shadow 0x4589671514132301 true false 0x23131201 0x6745 0xbcac9c7c685c483c2808 true [3]
    h.p6 (by decide +kernel)

theorem end4678 (h : Pending) : Excludes 13 6 29 0x4c785634120201 :=
  shadow 0x4c785634120201 false true 0x201 0x785634 0x24130c false [0]
    h.p0 (by decide +kernel)

theorem end4679 (h : Pending) : Excludes 13 6 29 0x1289671545132301 :=
  shadow 0x1289671545132301 true false 0x23131201 0x6745 0xbcac9c7c685c483c08 true [3]
    h.p6 (by decide +kernel)

theorem end4680 (h : Pending) : Excludes 13 6 29 0x57693868785614132301 :=
  shadow 0x57693868785614132301 false true 0x32301 0x7058576745 0xbcac9c7c675c4837261504 false [5]
    h.p1 (by decide +kernel)

theorem end4681 (h : Pending) : Excludes 13 6 29 0x168915576745132301 :=
  shadow 0x168915576745132301 true false 0x161335452301 0x78 0xbcac9c8c7c352402 true [7]
    h.p19 (by decide +kernel)

theorem end4682 (h : Pending) : Excludes 13 6 29 0x16893715576745132301 :=
  shadow 0x16893715576745132301 true false 0x161335452301 0x78 0xbcac9c8c7c352402 true []
    h.p19 (by decide +kernel)

theorem end4683 (h : Pending) : Excludes 13 6 29 0x159a3868785614132301 :=
  shadow 0x159a3868785614132301 true false 0x155614132301 0x78 0xbcac8c79 true []
    h.p31 (by decide +kernel)

theorem end4684 (h : Pending) : Excludes 13 6 29 0x35896745022301 :=
  shadow 0x35896745022301 false true 0x201 0x785634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end4685 (h : Pending) : Excludes 13 6 29 0x128915576745132301 :=
  shadow 0x128915576745132301 true false 0x161335452301 0x78 0xbcac9c8c7c5c463c26 true [3]
    h.p19 (by decide +kernel)

theorem end4686 (h : Pending) : Excludes 13 6 29 0x12893715576745132301 :=
  shadow 0x12893715576745132301 true false 0x161335452301 0x78 0xbcac9c8c7c463526 true []
    h.p19 (by decide +kernel)

theorem end4687 (h : Pending) : Excludes 13 6 29 0x676968785614132301 :=
  shadow 0x676968785614132301 false true 0x32301 0x58576745 0xbcac9c6c4837261504 false [6]
    h.p1 (by decide +kernel)

theorem end4688 (h : Pending) : Excludes 13 6 29 0x56693868785614132301 :=
  shadow 0x56693868785614132301 false false 0x37576745132301 0x18 0xbcac9c78685c48 false [5]
    h.p53 (by decide +kernel)

theorem end4689 (h : Pending) : Excludes 13 6 29 0x156968785614132301 :=
  shadow 0x156968785614132301 true false 0x155614132301 0x67 0xbcac9c8c78 true [8]
    h.p31 (by decide +kernel)

theorem end4690 (h : Pending) : Excludes 13 6 29 0x15693868785614132301 :=
  shadow 0x15693868785614132301 true false 0x155614132301 0x67 0xbcac9c8c78 true []
    h.p31 (by decide +kernel)

theorem end4691 (h : Pending) : Excludes 13 6 29 0x6978155614132301 :=
  shadow 0x6978155614132301 true false 0x5114132301 0x67 0xbcac9c786815 true [9]
    h.p15 (by decide +kernel)

theorem end4692 (h : Pending) : Excludes 13 6 29 0x166968785614132301 :=
  shadow 0x166968785614132301 true false 0x155614132301 0x67 0xbcac9c8c786858473c2608 true [3]
    h.p31 (by decide +kernel)

theorem end4693 (h : Pending) : Excludes 13 6 29 0x16693868785614132301 :=
  shadow 0x16693868785614132301 false false 0x37576745132301 0x58 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end4696 (h : Pending) : Excludes 13 6 29 0x365989576745022301 :=
  shadow 0x365989576745022301 false true 0x32301 0x57675245 0xbcac9c8c786c28180c false [0]
    h.p1 (by decide +kernel)

theorem end4697 (h : Pending) : Excludes 13 6 29 0x188925576745130201 :=
  shadow 0x188925576745130201 false true 0x32301 0x25576745 0xbcac9c8c1c03 false [1]
    h.p1 (by decide +kernel)

theorem end4698 : Excludes 13 6 29 0x298916671545132301 :=
  early ThreeLayers.validThirteen 0x298916671545132301 0x8916671545132301 0 (0x29,2,3,false,[1,2]) (by decide +kernel)

theorem end4699 (h : Pending) : Excludes 13 6 29 0x498916671545132301 :=
  shadow 0x498916671545132301 true false 0x16671335452301 0 0xbcac9c352402 true [9]
    h.p38 (by decide +kernel)

theorem end4700 (h : Pending) : Excludes 13 6 29 0x488967161545132301 :=
  shadow 0x488967161545132301 false false 0x17671545132301 0 0xbcac9c8c4c false [4]
    h.p52 (by decide +kernel)

theorem end4701 (h : Pending) : Excludes 13 6 29 0x688967161545132301 :=
  shadow 0x688967161545132301 false false 0x17671545132301 0 0xbcac9c8c6c false [6]
    h.p52 (by decide +kernel)

theorem end4703 (h : Pending) : Excludes 13 6 29 0x5889474656341201 :=
  shadow 0x5889474656341201 false true 0x201 0x78464534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end4704 : Excludes 13 6 29 0x4c78155614132301 :=
  shadow 0x4c78155614132301 false false 0x5414132301 0x67 0x78685c451c false [1]
    f12 (by decide +kernel)

theorem end4705 (h : Pending) : Excludes 13 6 29 0x188915576745132301 :=
  shadow 0x188915576745132301 true false 0x16671335452301 0 0xbcac9c7c685c483c2808 true [3]
    h.p38 (by decide +kernel)

theorem end4706 (h : Pending) : Excludes 13 6 29 0x18893715576745132301 :=
  shadow 0x18893715576745132301 false false 0x37576745132301 0x15 0xbcac9c8c1c false [1]
    h.p53 (by decide +kernel)

theorem end4707 (h : Pending) : Excludes 13 6 29 0x8978155614132301 :=
  shadow 0x8978155614132301 true false 0x155614132301 0 0xbcac9c true [9]
    h.p31 (by decide +kernel)

theorem end4708 : Excludes 13 6 29 0x8c58576745022301 :=
  shadow 0x8c58576745022301 false false 0x5414132301 0x67 0x584c3726180c false [0]
    f12 (by decide +kernel)

theorem end4709 (h : Pending) : Excludes 13 6 29 0x68896745341201 :=
  shadow 0x68896745341201 false true 0x201 0x674534 0xbcac9c8c786c1201 false [6]
    h.p0 (by decide +kernel)

theorem end4710 (h : Pending) : Excludes 13 6 29 0x4878155614132301 :=
  shadow 0x4878155614132301 true false 0x155614132301 0 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end4711 (h : Pending) : Excludes 13 6 29 0x6878155614132301 :=
  shadow 0x6878155614132301 true false 0x155614132301 0 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end4712 (h : Pending) : Excludes 13 6 29 0x3548784656341201 :=
  shadow 0x3548784656341201 false true 0x201 0x57675434 0xbcac9c8c7c6c5c453c1201 false [3]
    h.p0 (by decide +kernel)

theorem end4713 (h : Pending) : Excludes 13 6 29 0x5748784656341201 :=
  shadow 0x5748784656341201 false true 0x201 0x47674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end4714 : Excludes 13 6 29 0x1858576745022301 :=
  shadow 0x1858576745022301 false false 0x5414132301 0x67 0xbcac9c8c4c3726150c false [0]
    f12 (by decide +kernel)

theorem end4715 (h : Pending) : Excludes 13 6 29 0x57784656341201 :=
  shadow 0x57784656341201 false true 0x201 0x674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end4717 (h : Pending) : Excludes 13 6 29 0x4748784656341201 :=
  shadow 0x4748784656341201 false true 0x201 0x47465634 0xbcac9c8c7c4c1201 false [4]
    h.p0 (by decide +kernel)

theorem end4718 (h : Pending) : Excludes 13 6 29 0x1786745341201 :=
  shadow 0x1786745341201 true false 0x4534120201 0 0xbcac9c8c5c4736 true [5]
    h.p9 (by decide +kernel)

theorem end4719 (h : Pending) : Excludes 13 6 29 0x4548784656341201 :=
  shadow 0x4548784656341201 false true 0x201 0x47674534 0xbcac9c8c7c6c5c4c1201 false [4]
    h.p0 (by decide +kernel)

theorem end4721 (h : Pending) : Excludes 13 6 29 0x23cacbc9a3868785614132301 :=
  shadow 0x23cacbc9a3868785614132301 false true 0x201 0xb9bab890757674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4722 (h : Pending) : Excludes 13 6 29 0x28cacbc9a68785614132301 :=
  shadow 0x28cacbc9a68785614132301 false false 0x37576745132301 0xaba989 0xbcac9b89786a5c4b39281a0c false [0]
    h.p53 (by decide +kernel)

theorem end4723 (h : Pending) : Excludes 13 6 29 0x2acbc9a68785614132301 :=
  shadow 0x2acbc9a68785614132301 false true 0x201 0x9bab8957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4724 (h : Pending) : Excludes 13 6 29 0x2acbc9a3868785614132301 :=
  shadow 0x2acbc9a3868785614132301 false true 0x201 0x9bab890757674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4726 (h : Pending) : Excludes 13 6 29 0x6abc8a9a78465634120201 :=
  shadow 0x6abc8a9a78465634120201 false false 0x37576745132301 0xab89 0xbcac9c89786c59483c29180c false [0]
    h.p53 (by decide +kernel)

theorem end4727 (h : Pending) : Excludes 13 6 29 0x128cacbc9a68785614132301 :=
  shadow 0x128cacbc9a68785614132301 false false 0x37576745132301 0x9b9a89 0xbc9b8a796c584b3a291c08 false [1]
    h.p53 (by decide +kernel)

theorem end4728 (h : Pending) : Excludes 13 6 29 0x1acbc9a68785614132301 :=
  shadow 0x1acbc9a68785614132301 false true 0x201 0x9bab8957674523 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4729 (h : Pending) : Excludes 13 6 29 0x12acbc9a3868785614132301 :=
  shadow 0x12acbc9a3868785614132301 false false 0x37576745132301 0x9bab89 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end4730 (h : Pending) : Excludes 13 6 29 0x123cacbc9a3868785614132301 :=
  shadow 0x123cacbc9a3868785614132301 false false 0x37576745132301 0x3b9bab89 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end4731 (h : Pending) : Excludes 13 6 29 0x23b9bab8915576745132301 :=
  shadow 0x23b9bab8915576745132301 false true 0x201 0xa8a9a7824465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4732 (h : Pending) : Excludes 13 6 29 0x14ab597989671545132301 :=
  shadow 0x14ab597989671545132301 true false 0x23131201 0x8937576745 0xbc9c8a7c6a5c4a3c2a0a true [3]
    h.p6 (by decide +kernel)

theorem end4733 (h : Pending) : Excludes 13 6 29 0x12ab597989671545132301 :=
  shadow 0x12ab597989671545132301 true false 0x23131201 0x8937576745 0xbc9c8a7c6a5c4a3c0a true [3]
    h.p6 (by decide +kernel)

theorem end4734 (h : Pending) : Excludes 13 6 29 0x2ab397989671545132301 :=
  shadow 0x2ab397989671545132301 false true 0x201 0x9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4735 (h : Pending) : Excludes 13 6 29 0x139bab8925576745022301 :=
  shadow 0x139bab8925576745022301 false true 0x201 0x8a9a7814465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4736 (h : Pending) : Excludes 13 6 29 0x463b9bab8915576745132301 :=
  shadow 0x463b9bab8915576745132301 false false 0x37576745132301 0x1aa989 0xbcac9a8c79685a4c false [4]
    h.p53 (by decide +kernel)

theorem end4737 (h : Pending) : Excludes 13 6 29 0x135b9bab8925576745022301 :=
  shadow 0x135b9bab8925576745022301 false true 0x201 0x4a8a9a7814465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4738 (h : Pending) : Excludes 13 6 29 0x4c8a9a78465634120201 :=
  shadow 0x4c8a9a78465634120201 true false 0x4534120201 0x798967 0xac9c8c7c6c5a3a true [6]
    h.p9 (by decide +kernel)

theorem end4739 (h : Pending) : Excludes 13 6 29 0x12ab397989671545132301 :=
  shadow 0x12ab397989671545132301 true false 0x23131201 0x89576745 0xbc9c8a6a574a370a true []
    h.p6 (by decide +kernel)

theorem end4740 (h : Pending) : Excludes 13 6 29 0x45ab7989671445132301 :=
  shadow 0x45ab7989671445132301 true false 0x23131201 0x89576745 0xbc9c8a7c6a5c4a3c2a0a true [3]
    h.p6 (by decide +kernel)

#print axioms end4740
end Frontier
