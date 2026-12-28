import FrontierImages

/-! Terminal exclusions used in the thirteen-wire reduction. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace Frontier
open LastLayer Packed LayerCuts

theorem end4741 (h : Pending) : Excludes 13 6 29 0x14ab397989671545132301 :=
  shadow 0x14ab397989671545132301 false false 0x37576745132301 0x9a18 0xbcac9c8c786c584c1c false [1]
    h.p53 (by decide +kernel)

theorem end4742 (h : Pending) : Excludes 13 6 29 0x12ab7989671545132301 :=
  shadow 0x12ab7989671545132301 true false 0x23131201 0x89576745 0xbc9c8a7c6a5c4a3c0a true [3]
    h.p6 (by decide +kernel)

theorem end4743 (h : Pending) : Excludes 13 6 29 0x123b9bab893715576745132301 :=
  shadow 0x123b9bab893715576745132301 true false 0x161335452301 0x5a8a9a78 0xbcac9c8c7c463526 true []
    h.p19 (by decide +kernel)

theorem end4744 (h : Pending) : Excludes 13 6 29 0x169bab893715576745132301 :=
  shadow 0x169bab893715576745132301 true false 0x161335452301 0x8a9a78 0xbcac9c8c7c352402 true []
    h.p19 (by decide +kernel)

theorem end4745 (h : Pending) : Excludes 13 6 29 0x125b9bab893715576745132301 :=
  shadow 0x125b9bab893715576745132301 true false 0x161335452301 0x3a8a9a78 0xbcac9c8c7c463526 true []
    h.p19 (by decide +kernel)

theorem end4746 (h : Pending) : Excludes 13 6 29 0x129bab893715576745132301 :=
  shadow 0x129bab893715576745132301 true false 0x161335452301 0x8a9a78 0xbcac9c8c7c463526 true []
    h.p19 (by decide +kernel)

theorem end4747 (h : Pending) : Excludes 13 6 29 0x1aab397989671545132301 :=
  shadow 0x1aab397989671545132301 true false 0x16671335452301 0x89 0xbc9c796a352402 true []
    h.p38 (by decide +kernel)

theorem end4748 (h : Pending) : Excludes 13 6 29 0x1aab597989671545132301 :=
  shadow 0x1aab597989671545132301 false false 0x597989671545132301 0 0xbcac1c false [1]
    h.p85 (by decide +kernel)

theorem end4749 (h : Pending) : Excludes 13 6 29 0x9bab8916671545132301 :=
  shadow 0x9bab8916671545132301 true false 0x16671335452301 0x89 0xbc8a352402 true [11]
    h.p38 (by decide +kernel)

theorem end4750 (h : Pending) : Excludes 13 6 29 0x2ab7989671545132301 :=
  shadow 0x2ab7989671545132301 false true 0x201 0x9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4751 (h : Pending) : Excludes 13 6 29 0x2ab597989671545132301 :=
  shadow 0x2ab597989671545132301 false true 0x201 0x9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4752 (h : Pending) : Excludes 13 6 29 0x136b6a8a9a78462445022301 :=
  shadow 0x136b6a8a9a78462445022301 true false 0x2445131201 0x4a49798967 0xbcac9c8c7c6c4c3c1301 true [3]
    h.p16 (by decide +kernel)

theorem end4753 (h : Pending) : Excludes 13 6 29 0x15acbc9a3868785614132301 :=
  shadow 0x15acbc9a3868785614132301 true false 0x155614132301 0x8a9a78 0xac9b8c7b true []
    h.p31 (by decide +kernel)

theorem end4754 (h : Pending) : Excludes 13 6 29 0x1b3cacbc9a3868785614132301 :=
  shadow 0x1b3cacbc9a3868785614132301 true false 0x155614132301 0x36a69a78 0x8c685b true []
    h.p31 (by decide +kernel)

theorem end4755 (h : Pending) : Excludes 13 6 29 0x299a68785624130201 :=
  shadow 0x299a68785624130201 false false 0x201 0x8957674513 0xbcac9c8c7c6c5c4c2c false [2]
    h.p0 (by decide +kernel)

theorem end4756 (h : Pending) : Excludes 13 6 29 0x299a68785614132301 :=
  shadow 0x299a68785614132301 false true 0x32301 0x89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end4757 (h : Pending) : Excludes 13 6 29 0x99a3868785614132301 :=
  shadow 0x99a3868785614132301 false false 0x37576745132301 0x18 0xbcac9c786858480c false [0]
    h.p53 (by decide +kernel)

theorem end4758 (h : Pending) : Excludes 13 6 29 0x47989671545132301 :=
  shadow 0x47989671545132301 false true 0x201 0x6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4759 (h : Pending) : Excludes 13 6 29 0x4397989671545132301 :=
  shadow 0x4397989671545132301 false false 0x37576745132301 0x18 0xbcac9c8c786c584c0c false [0]
    h.p53 (by decide +kernel)

theorem end4760 (h : Pending) : Excludes 13 6 29 0x4597989671545132301 :=
  shadow 0x4597989671545132301 false true 0x201 0x486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4761 (h : Pending) : Excludes 13 6 29 0x139bab8947672445022301 :=
  shadow 0x139bab8947672445022301 true false 0x13340201 0x8a9a783656 0xbcac9c8c7c6c5c4c3c12 true [3]
    h.p3 (by decide +kernel)

theorem end4762 (h : Pending) : Excludes 13 6 29 0x389a78465634120201 :=
  shadow 0x389a78465634120201 true false 0x4534120201 0x8967 0xbcac9c8c6c564734 true [6]
    h.p9 (by decide +kernel)

theorem end4764 (h : Pending) : Excludes 13 6 29 0x29bab893715576745132301 :=
  shadow 0x29bab893715576745132301 false true 0x201 0x8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4765 (h : Pending) : Excludes 13 6 29 0x1ab79896745341201 :=
  shadow 0x1ab79896745341201 true false 0x4534120201 0x8967 0xbc9c8a6a true [9]
    h.p9 (by decide +kernel)

theorem end4766 (h : Pending) : Excludes 13 6 29 0x23b9bab893715576745132301 :=
  shadow 0x23b9bab893715576745132301 false true 0x201 0xa8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4767 (h : Pending) : Excludes 13 6 29 0x25b9bab893715576745132301 :=
  shadow 0x25b9bab893715576745132301 false true 0x201 0x4a8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4768 (h : Pending) : Excludes 13 6 29 0x3989576745022301 :=
  shadow 0x3989576745022301 false true 0x201 0x68785634 0xbcac9c7867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end4769 (h : Pending) : Excludes 13 6 29 0x88937576745132301 :=
  shadow 0x88937576745132301 false false 0x37576745132301 0 0xbcac9c8c0c false [0]
    h.p53 (by decide +kernel)

theorem end4770 (h : Pending) : Excludes 13 6 29 0x3a9a4878465634120201 :=
  shadow 0x3a9a4878465634120201 true false 0x4878465634120201 0 0xbcac true [10]
    h.p66 (by decide +kernel)

theorem end4771 (h : Pending) : Excludes 13 6 29 0x7a9a4878465634120201 :=
  shadow 0x7a9a4878465634120201 true false 0x4878465634120201 0 0xbcac true [10]
    h.p66 (by decide +kernel)

theorem end4772 (h : Pending) : Excludes 13 6 29 0x79288a9a78144656340201 :=
  shadow 0x79288a9a78144656340201 false false 0x201 0x29987814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end4773 (h : Pending) : Excludes 13 6 29 0x359a48784656341201 :=
  shadow 0x359a48784656341201 false true 0x201 0x8957675434 0xbcac9c8c7c6c5c453c1201 false [3]
    h.p0 (by decide +kernel)

theorem end4774 (h : Pending) : Excludes 13 6 29 0x579a48784656341201 :=
  shadow 0x579a48784656341201 false true 0x201 0x8947674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end4775 (h : Pending) : Excludes 13 6 29 0x29288a9a78144656340201 :=
  shadow 0x29288a9a78144656340201 false false 0x201 0x28897814465634 0xbcac9c2c false [2]
    h.p0 (by decide +kernel)

theorem end4776 (h : Pending) : Excludes 13 6 29 0x12288a9a78144656340201 :=
  shadow 0x12288a9a78144656340201 true false 0x177989671335452301 0 0xbcac9c8969584c3627 true [4]
    h.p81 (by decide +kernel)

theorem end4777 (h : Pending) : Excludes 13 6 29 0x9a699a68785614132301 :=
  shadow 0x9a699a68785614132301 true false 0x23131201 0x58576745 0xbcac8c7869594837261504 true [8]
    h.p6 (by decide +kernel)

theorem end4778 (h : Pending) : Excludes 13 6 29 0x178a9a78144656340201 :=
  shadow 0x178a9a78144656340201 true false 0x16671335452301 8 0xbcac786858483828 true [10]
    h.p38 (by decide +kernel)

theorem end4780 (h : Pending) : Excludes 13 6 29 0x479a48784656341201 :=
  shadow 0x479a48784656341201 false true 0x201 0x8947465634 0xbcac9c8c7c4c1201 false [4]
    h.p0 (by decide +kernel)

theorem end4781 (h : Pending) : Excludes 13 6 29 0x19a786745341201 :=
  shadow 0x19a786745341201 true false 0x4534120201 0x67 0xbcac9c8c79685c4938 true [5]
    h.p9 (by decide +kernel)

theorem end4782 (h : Pending) : Excludes 13 6 29 0x459a48784656341201 :=
  shadow 0x459a48784656341201 false true 0x201 0x8947674534 0xbcac9c8c7c6c5c4c1201 false [4]
    h.p0 (by decide +kernel)

theorem end4783 : Excludes 13 6 29 0x183b9bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x183b9bab8915576745132301 0x3b9bab8915576745132301 0 (0x18,26,26,false,[1]) (by decide +kernel)

theorem end4784 (h : Pending) : Excludes 13 6 29 0x1a9bab8915576745132301 :=
  shadow 0x1a9bab8915576745132301 true false 0x16671335452301 0x9789 0xbc7c6a5c4a3c2a0a true [3]
    h.p38 (by decide +kernel)

theorem end4785 (h : Pending) : Excludes 13 6 29 0x1a9bab893715576745132301 :=
  shadow 0x1a9bab893715576745132301 false false 0x37576745132301 0x9a8915 0xbcac1c false [1]
    h.p53 (by decide +kernel)

theorem end4786 (h : Pending) : Excludes 13 6 29 0x6a9a78155614132301 :=
  shadow 0x6a9a78155614132301 true false 0x155614132301 0x78 0xbcac true [10]
    h.p31 (by decide +kernel)

theorem end4787 (h : Pending) : Excludes 13 6 29 0x4a9a78155614132301 :=
  shadow 0x4a9a78155614132301 true false 0x155614132301 0x78 0xbcac true [10]
    h.p31 (by decide +kernel)

theorem end4788 (h : Pending) : Excludes 13 6 29 0x799a68785624130201 :=
  shadow 0x799a68785624130201 false false 0x201 0x8967562413 0xbcac9c8c7c false [7]
    h.p0 (by decide +kernel)

theorem end4789 (h : Pending) : Excludes 13 6 29 0x3a9a58576745022301 :=
  shadow 0x3a9a58576745022301 false true 0x201 0x6968785634 0xbcac897867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end4790 (h : Pending) : Excludes 13 6 29 0x599a3868785614132301 :=
  shadow 0x599a3868785614132301 false false 0x37576745132301 0x18 0xbcac9c8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end4791 (h : Pending) : Excludes 13 6 29 0x794a288a9a78144656340201 :=
  shadow 0x794a288a9a78144656340201 false false 0x201 0x4829987814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end4792 (h : Pending) : Excludes 13 6 29 0x79684a288a9a78144656340201 :=
  shadow 0x79684a288a9a78144656340201 false false 0x201 0x694829987814465634 0xbcac9c897c false [7]
    h.p0 (by decide +kernel)

theorem end4793 (h : Pending) : Excludes 13 6 29 0x294a288a9a78144656340201 :=
  shadow 0x294a288a9a78144656340201 false false 0x201 0x4928897814465634 0xbcac9c2c false [2]
    h.p0 (by decide +kernel)

theorem end4794 : Excludes 13 6 29 0x189a58576745022301 :=
  shadow 0x189a58576745022301 false false 0x5414132301 0x8967 0xbcac9c8c4c3726150c false [0]
    f12 (by decide +kernel)

theorem end4795 (h : Pending) : Excludes 13 6 29 0x579a784656341201 :=
  shadow 0x579a784656341201 false true 0x201 0x89674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end4796 (h : Pending) : Excludes 13 6 29 0x124a288a9a78144656340201 :=
  shadow 0x124a288a9a78144656340201 true false 0x177989671335452301 0 0xbcac896958453627 true []
    h.p81 (by decide +kernel)

theorem end4797 (h : Pending) : Excludes 13 6 29 0x12684a288a9a78144656340201 :=
  shadow 0x12684a288a9a78144656340201 true false 0x177989671335452301 0x93 0xbcac896958453627 true []
    h.p81 (by decide +kernel)

theorem end4798 : Excludes 13 6 29 0x185b9bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x185b9bab8915576745132301 0x5b9bab8915576745132301 0 (0x18,26,26,false,[1]) (by decide +kernel)

theorem end4799 : Excludes 13 6 29 0x185b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x185b9bab893715576745132301 0x5b9bab893715576745132301 0 (0x18,26,26,false,[1]) (by decide +kernel)

theorem end4800 : Excludes 13 6 29 0x183b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x183b9bab893715576745132301 0x3b9bab893715576745132301 0 (0x18,26,26,false,[1]) (by decide +kernel)

theorem end4801 (h : Pending) : Excludes 13 6 29 0x599a48784656341201 :=
  shadow 0x599a48784656341201 false true 0x201 0x8947674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end4802 (h : Pending) : Excludes 13 6 29 0x799a48784656341201 :=
  shadow 0x799a48784656341201 false true 0x201 0x8947465634 0xbcac9c8c7c1201 false [7]
    h.p0 (by decide +kernel)

theorem end4803 (h : Pending) : Excludes 13 6 29 0x99a48784656341201 :=
  shadow 0x99a48784656341201 false true 0x201 0x4878465634 0xbcac9c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end4804 (h : Pending) : Excludes 13 6 29 0x9a8916671545132301 :=
  shadow 0x9a8916671545132301 true false 0x16671335452301 0 0xbcac352402 true [10]
    h.p38 (by decide +kernel)

theorem end4805 (h : Pending) : Excludes 13 6 29 0x799a786745341201 :=
  shadow 0x799a786745341201 false true 0x201 0x89674534 0xbcac9c8c7c1201 false [7]
    h.p0 (by decide +kernel)

theorem end4806 (h : Pending) : Excludes 13 6 29 0x354a288a9a78144656340201 :=
  shadow 0x354a288a9a78144656340201 false false 0x201 0x5927798967155434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4807 (h : Pending) : Excludes 13 6 29 0x154a288a9a78144656340201 :=
  shadow 0x154a288a9a78144656340201 true false 0x23131201 0x5779896745 0xbcac89796949342504 true []
    h.p6 (by decide +kernel)

theorem end4808 (h : Pending) : Excludes 13 6 29 0x29684a288a9a78144656340201 :=
  shadow 0x29684a288a9a78144656340201 false false 0x201 0x684928897814465634 0xbcac9c2c false [2]
    h.p0 (by decide +kernel)

theorem end4809 (h : Pending) : Excludes 13 6 29 0x798916671545132301 :=
  shadow 0x798916671545132301 true false 0x16671335452301 0 0xbcac9c352402 true [9]
    h.p38 (by decide +kernel)

theorem end4810 (h : Pending) : Excludes 13 6 29 0x16397989671545132301 :=
  shadow 0x16397989671545132301 true false 0x16671335452301 0 0xbcac9c352402 true []
    h.p38 (by decide +kernel)

theorem end4811 (h : Pending) : Excludes 13 6 29 0x16597989671545132301 :=
  shadow 0x16597989671545132301 true false 0x16671335452301 0 0xbcac9c352402 true []
    h.p38 (by decide +kernel)

theorem end4812 (h : Pending) : Excludes 13 6 29 0x125c5b9bab893715576745132301 :=
  shadow 0x125c5b9bab893715576745132301 true false 0x161335452301 0x3b3a8a9a78 0xbcac9c8c7c463526 true []
    h.p19 (by decide +kernel)

theorem end4813 (h : Pending) : Excludes 13 6 29 0x135c5b9bab8925576745022301 :=
  shadow 0x135c5b9bab8925576745022301 false true 0x201 0x4b4a8a9a7814465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4814 (h : Pending) : Excludes 13 6 29 0x123c3b9bab893715576745132301 :=
  shadow 0x123c3b9bab893715576745132301 true false 0x161335452301 0x5b5a8a9a78 0xbcac9c8c7c463526 true []
    h.p19 (by decide +kernel)

theorem end4815 (h : Pending) : Excludes 13 6 29 0x24bc4a8a9a78144656340201 :=
  shadow 0x24bc4a8a9a78144656340201 true false 0x3545132301 0xab798967 0xbcac7869584536231704 true []
    h.p63 (by decide +kernel)

theorem end4816 (h : Pending) : Excludes 13 6 29 0x57bc4a288a9a78144656340201 :=
  shadow 0x57bc4a288a9a78144656340201 false false 0x201 0xab4927798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end4817 (h : Pending) : Excludes 13 6 29 0x57bc684a288a9a78144656340201 :=
  shadow 0x57bc684a288a9a78144656340201 false false 0x201 0xab574927798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end4818 (h : Pending) : Excludes 13 6 29 0x35bc4a288a9a78144656340201 :=
  shadow 0x35bc4a288a9a78144656340201 false false 0x201 0xab5927798967155434 0xbcac9c8c7c6c5c453c false [3]
    h.p0 (by decide +kernel)

theorem end4822 (h : Pending) : Excludes 13 6 29 0x29bc684a288a9a78144656340201 :=
  shadow 0x29bc684a288a9a78144656340201 false false 0x201 0xab684928897814465634 0xbcac9c2c false [2]
    h.p0 (by decide +kernel)

theorem end4823 (h : Pending) : Excludes 13 6 29 0x15bc4a288a9a78144656340201 :=
  shadow 0x15bc4a288a9a78144656340201 true false 0x23131201 0xab5779896745 0xbcac89796949342504 true []
    h.p6 (by decide +kernel)

theorem end4824 (h : Pending) : Excludes 13 6 29 0x573a6aacbc9a68785614132301 :=
  shadow 0x573a6aacbc9a68785614132301 false true 0x201 0x69299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end4825 (h : Pending) : Excludes 13 6 29 0x593a6aacbc9a68785614132301 :=
  shadow 0x593a6aacbc9a68785614132301 false true 0x201 0x69299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end4826 (h : Pending) : Excludes 13 6 29 0x1b3a6aacbc9a68785614132301 :=
  shadow 0x1b3a6aacbc9a68785614132301 true false 0x155614132301 0x3a8aa69a78 0x8c685b true [8]
    h.p31 (by decide +kernel)

theorem end4827 (h : Pending) : Excludes 13 6 29 0x1bacbc9a68785614132301 :=
  shadow 0x1bacbc9a68785614132301 true false 0x155614132301 0xa69a78 0x8c685b true [8]
    h.p31 (by decide +kernel)

theorem end4828 (h : Pending) : Excludes 13 6 29 0x1bacbc9a3868785614132301 :=
  shadow 0x1bacbc9a3868785614132301 true false 0x155614132301 0xa69a78 0x8c685b true []
    h.p31 (by decide +kernel)

theorem end4829 (h : Pending) : Excludes 13 6 29 0x4ab7989671545132301 :=
  shadow 0x4ab7989671545132301 false true 0x201 0x9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4830 (h : Pending) : Excludes 13 6 29 0x4ab397989671545132301 :=
  shadow 0x4ab397989671545132301 false false 0x37576745132301 0x9a18 0xbcac9c8c786c584c0c false [0]
    h.p53 (by decide +kernel)

theorem end4831 (h : Pending) : Excludes 13 6 29 0x45b9bab8915576745132301 :=
  shadow 0x45b9bab8915576745132301 false true 0x201 0x4a8a9a7824465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4832 (h : Pending) : Excludes 13 6 29 0x23bc4a288a9a78144656340201 :=
  shadow 0x23bc4a288a9a78144656340201 true false 0x16671335452301 0xab7989 0xbcac89695845362717 true []
    h.p38 (by decide +kernel)

theorem end4833 (h : Pending) : Excludes 13 6 29 0x9cbc8a9a78465634120201 :=
  shadow 0x9cbc8a9a78465634120201 false false 0x201 0xab897846563412 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end4834 (h : Pending) : Excludes 13 6 29 0x25c5b9bab893715576745132301 :=
  shadow 0x25c5b9bab893715576745132301 false true 0x201 0x4b4a8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4835 (h : Pending) : Excludes 13 6 29 0x1b8cacbc9a68785614132301 :=
  shadow 0x1b8cacbc9a68785614132301 true false 0x155614132301 0xa69a78 0x685b true []
    h.p31 (by decide +kernel)

theorem end4838 (h : Pending) : Excludes 13 6 29 0x3a9bab89576745022301 :=
  shadow 0x3a9bab89576745022301 false true 0x32301 0x9289576745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end4839 (h : Pending) : Excludes 13 6 29 0x9b6a3cacbc9a3868785614132301 :=
  shadow 0x9b6a3cacbc9a3868785614132301 false false 0x37576745132301 0x5b3aba9a18 0xbcab9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end4840 (h : Pending) : Excludes 13 6 29 0x578c3a6aacbc9a68785614132301 :=
  shadow 0x578c3a6aacbc9a68785614132301 false true 0x201 0xb69299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end4841 (h : Pending) : Excludes 13 6 29 0x5b6a3cacbc9a3868785614132301 :=
  shadow 0x5b6a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a3bab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end4842 (h : Pending) : Excludes 13 6 29 0x598c3a6aacbc9a68785614132301 :=
  shadow 0x598c3a6aacbc9a68785614132301 false true 0x201 0xb69299bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end4843 (h : Pending) : Excludes 13 6 29 0x12acbc9a48784656340201 :=
  shadow 0x12acbc9a48784656340201 true false 0x4878465634120201 0x9a 0x9b true [12]
    h.p66 (by decide +kernel)

theorem end4844 (h : Pending) : Excludes 13 6 29 0x39ab89576745022301 :=
  shadow 0x39ab89576745022301 false true 0x201 0x9a68785634 0xbcac9c7867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end4845 (h : Pending) : Excludes 13 6 29 0xaab8937576745132301 :=
  shadow 0xaab8937576745132301 false false 0x37576745132301 0x89 0xbcac0c false [0]
    h.p53 (by decide +kernel)

theorem end4846 : Excludes 13 6 29 0x359bab8925576745022301 :=
  shadow 0x359bab8925576745022301 false false 0x360335452301 0x8a9a78 0xbcac9c8c7c6c564c2c0c false [0]
    f20 (by decide +kernel)

theorem end4847 (h : Pending) : Excludes 13 6 29 0xaab79896745341201 :=
  shadow 0xaab79896745341201 false true 0x201 0x9a68785634 0xbcac9c8c7c6c5c24130c false [0]
    h.p0 (by decide +kernel)

theorem end4848 (h : Pending) : Excludes 13 6 29 0xb6a3cacbc9a3868785614132301 :=
  shadow 0xb6a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a3bab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end4849 (h : Pending) : Excludes 13 6 29 0x1b6a3cacbc9a3868785614132301 :=
  shadow 0x1b6a3cacbc9a3868785614132301 true false 0x155614132301 0x8a36a69a78 0x8c685b true []
    h.p31 (by decide +kernel)

theorem end4850 (h : Pending) : Excludes 13 6 29 0x1b8c3a6aacbc9a68785614132301 :=
  shadow 0x1b8c3a6aacbc9a68785614132301 true false 0x155614132301 0x3a8aa69a78 0x685b true []
    h.p31 (by decide +kernel)

theorem end4851 (h : Pending) : Excludes 13 6 29 0x133c3b9bab893715576745132301 :=
  shadow 0x133c3b9bab893715576745132301 false false 0x37576745132301 0x3b9bab8915 0x3c1c false [1]
    h.p53 (by decide +kernel)

theorem end4852 (h : Pending) : Excludes 13 6 29 0x147bab7989671545132301 :=
  shadow 0x147bab7989671545132301 false false 0x6a9a68785641132301 0 0xbcac9c8c7c6c5c1c false [1]
    h.p83 (by decide +kernel)

theorem end4853 (h : Pending) : Excludes 13 6 29 0xab9a4878465634120201 :=
  shadow 0xab9a4878465634120201 true false 0x4878465634120201 0 0xbc true [11]
    h.p66 (by decide +kernel)

theorem end4854 (h : Pending) : Excludes 13 6 29 0x27bab397989671545132301 :=
  shadow 0x27bab397989671545132301 false true 0x201 0x6a9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4855 (h : Pending) : Excludes 13 6 29 0x127bab397989671545132301 :=
  shadow 0x127bab397989671545132301 true false 0x23131201 0x5989576745 0xbc9c8a6a574a370a true []
    h.p6 (by decide +kernel)

theorem end4856 (h : Pending) : Excludes 13 6 29 0x147bab597989671545132301 :=
  shadow 0x147bab597989671545132301 false false 0x6a9a68785641132301 0x18 0xbcac9c8c7c6c5c1c false [1]
    h.p83 (by decide +kernel)

theorem end4857 (h : Pending) : Excludes 13 6 29 0x7a3b7bab597989671545132301 :=
  shadow 0x7a3b7bab597989671545132301 false false 0x597989671545132301 0x3a7a 0xbcac7c false [7]
    h.p85 (by decide +kernel)

theorem end4858 (h : Pending) : Excludes 13 6 29 0x677bab597989671545132301 :=
  shadow 0x677bab597989671545132301 true false 0x23131201 0x5989576745 0xbc9c8a7969594837261504 true []
    h.p6 (by decide +kernel)

theorem end4859 (h : Pending) : Excludes 13 6 29 0x687bab597989671545132301 :=
  shadow 0x687bab597989671545132301 false true 0x201 0x2a9a804878465634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end4860 (h : Pending) : Excludes 13 6 29 0x145b7bab7989671545132301 :=
  shadow 0x145b7bab7989671545132301 false false 0x6a9a68785641132301 0x1a 0xbcac9c8c7c6c5c1c false [1]
    h.p83 (by decide +kernel)

theorem end4861 (h : Pending) : Excludes 13 6 29 0x145b7bab397989671545132301 :=
  shadow 0x145b7bab397989671545132301 false false 0x6a9a68785641132301 0x1a38 0xbcac9c8c7c6c5c1c false [1]
    h.p83 (by decide +kernel)

theorem end4862 (h : Pending) : Excludes 13 6 29 0x23b7bab597989671545132301 :=
  shadow 0x23b7bab597989671545132301 false true 0x201 0xa6a9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4863 (h : Pending) : Excludes 13 6 29 0x6aab597989671545132301 :=
  shadow 0x6aab597989671545132301 false false 0x597989671545132301 0 0xbcac6c false [6]
    h.p85 (by decide +kernel)

theorem end4864 (h : Pending) : Excludes 13 6 29 0x127bab7989671545132301 :=
  shadow 0x127bab7989671545132301 true false 0x23131201 0x5989576745 0xbc9c8a7c6a5c4a3c0a true [3]
    h.p6 (by decide +kernel)

theorem end4865 (h : Pending) : Excludes 13 6 29 0x568c3a6aacbc9a68785614132301 :=
  shadow 0x568c3a6aacbc9a68785614132301 true false 0x161335452301 0xa38b8a9a78 0x584b3a291807 true []
    h.p19 (by decide +kernel)

theorem end4866 (h : Pending) : Excludes 13 6 29 0x27bab7989671545132301 :=
  shadow 0x27bab7989671545132301 false true 0x201 0x6a9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4867 (h : Pending) : Excludes 13 6 29 0x6aab397989671545132301 :=
  shadow 0x6aab397989671545132301 false false 0x37576745132301 0x1989 0xbcac8c796c5948 false [6]
    h.p53 (by decide +kernel)

theorem end4868 (h : Pending) : Excludes 13 6 29 0x47bab7989671545132301 :=
  shadow 0x47bab7989671545132301 false false 0x6a9a68785641132301 0 0xbcac9c8c7c6c5c4c140c false [0]
    h.p83 (by decide +kernel)

theorem end4869 (h : Pending) : Excludes 13 6 29 0x6b6a3cacbc9a3868785614132301 :=
  shadow 0x6b6a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a3bab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end4870 (h : Pending) : Excludes 13 6 29 0x3bab5989576745022301 :=
  shadow 0x3bab5989576745022301 false true 0x201 0x6a9a68785634 0xbc9a897867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end4871 : Excludes 13 6 29 0x185c5b9bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x185c5b9bab8915576745132301 0x5c5b9bab8915576745132301 0 (0x18,26,26,false,[1]) (by decide +kernel)

theorem end4872 (h : Pending) : Excludes 13 6 29 0x8aab79896745341201 :=
  shadow 0x8aab79896745341201 false true 0x201 0x9a78674534 0xbcac9c8c1201 false [8]
    h.p0 (by decide +kernel)

theorem end4873 : Excludes 13 6 29 0x183c3b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x183c3b9bab893715576745132301 0x3c3b9bab893715576745132301 0 (0x18,26,26,false,[1]) (by decide +kernel)

theorem end4874 : Excludes 13 6 29 0x185c5b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x185c5b9bab893715576745132301 0x5c5b9bab893715576745132301 0 (0x18,26,26,false,[1]) (by decide +kernel)

theorem end4875 (h : Pending) : Excludes 13 6 29 0x147bab397989671545132301 :=
  shadow 0x147bab397989671545132301 false false 0x6a9a68785641132301 0x38 0xbcac9c8c7c6c5c1c false [1]
    h.p83 (by decide +kernel)

theorem end4876 (h : Pending) : Excludes 13 6 29 0x7a7bab597989671545132301 :=
  shadow 0x7a7bab597989671545132301 false false 0x597989671545132301 0x7a 0xbcac7c false [7]
    h.p85 (by decide +kernel)

theorem end4877 (h : Pending) : Excludes 13 6 29 0x27bab597989671545132301 :=
  shadow 0x27bab597989671545132301 false true 0x201 0x6a9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4878 (h : Pending) : Excludes 13 6 29 0x25b7bab7989671545132301 :=
  shadow 0x25b7bab7989671545132301 false true 0x201 0x4a6a9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4879 (h : Pending) : Excludes 13 6 29 0x127bab597989671545132301 :=
  shadow 0x127bab597989671545132301 true false 0x23131201 0x598937576745 0xbc9c8a7c6a5c4a3c0a true [3]
    h.p6 (by decide +kernel)

theorem end4880 (h : Pending) : Excludes 13 6 29 0x125b7bab7989671545132301 :=
  shadow 0x125b7bab7989671545132301 true false 0x23131201 0x395989576745 0xbc9c8a7c6a5c4a3c0a true [3]
    h.p6 (by decide +kernel)

theorem end4881 (h : Pending) : Excludes 13 6 29 0x125b7bab397989671545132301 :=
  shadow 0x125b7bab397989671545132301 true false 0x23131201 0x395989576745 0xbc9c8a6a574a370a true []
    h.p6 (by decide +kernel)

theorem end4882 (h : Pending) : Excludes 13 6 29 0x6a7bab597989671545132301 :=
  shadow 0x6a7bab597989671545132301 false false 0x597989671545132301 0x7a 0xbcac6c false [6]
    h.p85 (by decide +kernel)

theorem end4883 (h : Pending) : Excludes 13 6 29 0x123b7bab597989671545132301 :=
  shadow 0x123b7bab597989671545132301 true false 0x23131201 0x598937576745 0xbc8a796a594a390a true []
    h.p6 (by decide +kernel)

theorem end4884 (h : Pending) : Excludes 13 6 29 0x25b7bab397989671545132301 :=
  shadow 0x25b7bab397989671545132301 false true 0x201 0x4a6a9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4885 (h : Pending) : Excludes 13 6 29 0x353b9bab893715576745132301 :=
  shadow 0x353b9bab893715576745132301 true false 0x35397989671545132301 0 0xbc9c8a7c6a4a2a0a true []
    h.p125 (by decide +kernel)

theorem end4886 (h : Pending) : Excludes 13 6 29 0x488cacbc9a68785614132301 :=
  shadow 0x488cacbc9a68785614132301 true false 0x9bab89576745132301 0x7b 0xbcac9c8c675747 true [8]
    h.p109 (by decide +kernel)

theorem end4887 (h : Pending) : Excludes 13 6 29 0x343cacbc9a3868785614132301 :=
  shadow 0x343cacbc9a3868785614132301 true false 0x9bab89576745132301 0x3b37 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end4888 : Excludes 13 6 29 0x46aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46aacbc9a3868785614132301 0x6aacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4891 (h : Pending) : Excludes 13 6 29 0x3b6a3cacbc9a3868785614132301 :=
  shadow 0x3b6a3cacbc9a3868785614132301 false false 0x37576745132301 0x5a3bab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end4892 (h : Pending) : Excludes 13 6 29 0x695c5b9bab8915576745132301 :=
  shadow 0x695c5b9bab8915576745132301 false true 0x201 0x2b2a8a9a7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end4893 (h : Pending) : Excludes 13 6 29 0x595c5b9bab8915576745132301 :=
  shadow 0x595c5b9bab8915576745132301 false false 0x37ab79896735452301 0x7b1b 0x9c79685c4635241302 false [5]
    h.p80 (by decide +kernel)

theorem end4894 (h : Pending) : Excludes 13 6 29 0x195c5b9bab8915576745132301 :=
  shadow 0x195c5b9bab8915576745132301 true false 0x177989671335452301 0x3a39 0xbcab9c8b7c6b5c4b3c2b0b true [3]
    h.p81 (by decide +kernel)

theorem end4895 (h : Pending) : Excludes 13 6 29 0x195c5b9bab893715576745132301 :=
  shadow 0x195c5b9bab893715576745132301 true false 0x177989671335452301 0x3a39 0xbcab9c8b7c6b4b352b0b true []
    h.p81 (by decide +kernel)

theorem end4896 (h : Pending) : Excludes 13 6 29 0xc5c5b9bab8915576745132301 :=
  shadow 0xc5c5b9bab8915576745132301 true false 0x9bab89576745132301 0x5b15 0 true [12]
    h.p109 (by decide +kernel)

theorem end4901 : Excludes 13 6 29 0x5a6aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x5a6aacbc9a3868785614132301 0x6aacbc9a3868785614132301 0 (0x5a,23,23,false,[]) (by decide +kernel)

theorem end4902 (h : Pending) : Excludes 13 6 29 0x27bc4a8a9a78144656340201 :=
  shadow 0x27bc4a8a9a78144656340201 true false 0x16376735452301 0xab89 0xbcac89675747231301 true []
    h.p49 (by decide +kernel)

theorem end4903 : Excludes 13 6 29 0x56bc684a288a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x56bc684a288a9a78144656340201 0xbc684a288a9a78144656340201 0 (0x56,18,18,false,[]) (by decide +kernel)

theorem end4905 (h : Pending) : Excludes 13 6 29 0x9cbc4a288a9a78144656340201 :=
  shadow 0x9cbc4a288a9a78144656340201 false false 0x201 0xab4928897814465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end4906 (h : Pending) : Excludes 13 6 29 0x29bc8a9a78144656340201 :=
  shadow 0x29bc8a9a78144656340201 true false 0x13340201 0x9a84782656 0xac9b6c463b12 true [6]
    h.p3 (by decide +kernel)

theorem end4907 (h : Pending) : Excludes 13 6 29 0x23bc8a9a78144656340201 :=
  shadow 0x23bc8a9a78144656340201 true false 0x13340201 0x9a68785624 0xac9b8c7b6c5b12 true [6]
    h.p3 (by decide +kernel)

theorem end4908 (h : Pending) : Excludes 13 6 29 0x6abc288a9a78144656340201 :=
  shadow 0x6abc288a9a78144656340201 false false 0x37576745132301 0xab9581 0xbcac9c89786c59483c29180c false [0]
    h.p53 (by decide +kernel)

theorem end4909 (h : Pending) : Excludes 13 6 29 0x4bab8925576745130201 :=
  shadow 0x4bab8925576745130201 true false 0x16376735452301 0x89 0xbc5746362301 true [11]
    h.p49 (by decide +kernel)

theorem end4910 : Excludes 13 6 29 0x349a7814465634120201 :=
  early ThreeLayers.validThirteen 0x349a7814465634120201 0x9a7814465634120201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end4911 (h : Pending) : Excludes 13 6 29 0x239a78144656340201 :=
  shadow 0x239a78144656340201 true false 0x13340201 0x785624 0xbcac8c796c5912 true [6]
    h.p3 (by decide +kernel)

theorem end4913 (h : Pending) : Excludes 13 6 29 0x24ab5989576745130201 :=
  shadow 0x24ab5989576745130201 true false 0x9a785624130201 0x68 0xbcac9c8c7c56 true [7]
    h.p51 (by decide +kernel)

theorem end4914 (h : Pending) : Excludes 13 6 29 0x1bab8925576745130201 :=
  shadow 0x1bab8925576745130201 true false 0x16376735452301 0x89 0xbc5746362301 true [11]
    h.p49 (by decide +kernel)

theorem end4915 (h : Pending) : Excludes 13 6 29 0x3a9a7814465634120201 :=
  shadow 0x3a9a7814465634120201 true false 0x14465634120201 0x78 0xbcac true [10]
    h.p40 (by decide +kernel)

theorem end4916 : Excludes 13 6 29 0x49bc4a288a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x49bc4a288a9a78144656340201 0xbc4a288a9a78144656340201 0 (0x49,16,16,false,[]) (by decide +kernel)

theorem end4917 : Excludes 13 6 29 0x59ab6968785614132301 :=
  early ThreeLayers.validThirteen 0x59ab6968785614132301 0xab6968785614132301 0 (0x59,23,23,true,[8]) (by decide +kernel)

theorem end4918 : Excludes 13 6 29 0x59ab693868785614132301 :=
  early ThreeLayers.validThirteen 0x59ab693868785614132301 0xab693868785614132301 0 (0x59,23,23,false,[]) (by decide +kernel)

theorem end4919 (h : Pending) : Excludes 13 6 29 0x23bc4a8a9a78144656340201 :=
  shadow 0x23bc4a8a9a78144656340201 true false 0x13340201 0x9a4868785624 0xac9b8c7b6c5b12 true [6]
    h.p3 (by decide +kernel)

theorem end4920 : Excludes 13 6 29 0x45566a8a9a78462445022301 :=
  shadow 0x45566a8a9a78462445022301 false false 0x54497989672445022301 0 0xbcac9c8c7c6c4c false [4]
    f113 (by decide +kernel)

theorem end4921 : Excludes 13 6 29 0x566b9bab8926466745022301 :=
  shadow 0x566b9bab8926466745022301 false false 0x54497989672445022301 0 0xbcac9a8c7a6c4c false [4]
    f113 (by decide +kernel)

theorem end4922 (h : Pending) : Excludes 13 6 29 0x3cbc288a9a78144656340201 :=
  shadow 0x3cbc288a9a78144656340201 true false 0x6989671335452301 0x7bab 0x9c8b6b5a4c362717 true [4]
    h.p64 (by decide +kernel)

theorem end4923 (h : Pending) : Excludes 13 6 29 0x3cbc4a288a9a78144656340201 :=
  shadow 0x3cbc4a288a9a78144656340201 true false 0x6989671335452301 0x7bab 0xac9a8b6b5a45362717 true []
    h.p64 (by decide +kernel)

theorem end4925 (h : Pending) : Excludes 13 6 29 0x3cbc684a288a9a78144656340201 :=
  shadow 0x3cbc684a288a9a78144656340201 true false 0x6989671335452301 0xb37bab 0xac9a8b6b5a45362717 true []
    h.p64 (by decide +kernel)

theorem end4926 (h : Pending) : Excludes 13 6 29 0x233a6aacbc9a68785614132301 :=
  shadow 0x233a6aacbc9a68785614132301 false true 0x32301 0x9599bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end4927 : Excludes 13 6 29 0x676b9bab8946672445022301 :=
  shadow 0x676b9bab8946672445022301 false false 0x54497989672445022301 0 0xbc9c8a7c6a5a4c3a2c1a0c false [0]
    f113 (by decide +kernel)

theorem end4928 (h : Pending) : Excludes 13 6 29 0x18bc9a78465634120201 :=
  shadow 0x18bc9a78465634120201 false true 0x32301 0xab89576745 0xbcac9c8c67564534130c false [0]
    h.p1 (by decide +kernel)

theorem end4929 (h : Pending) : Excludes 13 6 29 0x14bc8a9a78465634120201 :=
  shadow 0x14bc8a9a78465634120201 true false 0x14465634120201 0x9a78 0xac9b7b true [10]
    h.p40 (by decide +kernel)

theorem end4930 (h : Pending) : Excludes 13 6 29 0x28bc9a78144656340201 :=
  shadow 0x28bc9a78144656340201 false true 0x201 0xab8974465634 0xbcac9c8c170c false [0]
    h.p0 (by decide +kernel)

theorem end4931 (h : Pending) : Excludes 13 6 29 0x5cbc9a3868785614132301 :=
  shadow 0x5cbc9a3868785614132301 true false 0x3656341201 0x9a4878 0xbc8c6b584b382b0b true []
    h.p10 (by decide +kernel)

theorem end4932 (h : Pending) : Excludes 13 6 29 0x5cbc9a68785614132301 :=
  shadow 0x5cbc9a68785614132301 true false 0x3656341201 0x9a4878 0xbc6b5c4b3c2b0b true [3]
    h.p10 (by decide +kernel)

theorem end4933 (h : Pending) : Excludes 13 6 29 0x1c9a78465634120201 :=
  shadow 0x1c9a78465634120201 false false 0x201 0x9a78465634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end4934 : Excludes 13 6 29 0x4bc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4bc9a3868785614132301 0xbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end4935 : Excludes 13 6 29 0x4bc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4bc9a68785614132301 0xbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end4936 (h : Pending) : Excludes 13 6 29 0x149a785634120201 :=
  shadow 0x149a785634120201 false true 0x32301 0x896745 0xbcac9c8c7c6c5c4c130c false [0]
    h.p1 (by decide +kernel)

theorem end4937 (h : Pending) : Excludes 13 6 29 0x24ab89576745130201 :=
  shadow 0x24ab89576745130201 true false 0x9a785624130201 0 0xbcac9c8c7c56 true [7]
    h.p51 (by decide +kernel)

theorem end4938 (h : Pending) : Excludes 13 6 29 0x47bc9a3868785614132301 :=
  shadow 0x47bc9a3868785614132301 false true 0x201 0xab896047465634 0xbcac9c8c6c5c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end4939 (h : Pending) : Excludes 13 6 29 0x47bc9a68785614132301 :=
  shadow 0x47bc9a68785614132301 false true 0x201 0xab8947465634 0xbcac9c8c6c5c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end4940 (h : Pending) : Excludes 13 6 29 0x388947672445022301 :=
  shadow 0x388947672445022301 false true 0x32301 0x47671445 0xbcac9c8c28180c false [0]
    h.p1 (by decide +kernel)

theorem end4941 (h : Pending) : Excludes 13 6 29 0x588947672445022301 :=
  shadow 0x588947672445022301 false true 0x3376735452301 0 0xbcac9c8c7c675c34271205 false [5]
    h.p47 (by decide +kernel)

theorem end4942 (h : Pending) : Excludes 13 6 29 0xa6aacbc9a68785614132301 :=
  shadow 0xa6aacbc9a68785614132301 true false 0x36671335452301 0x7a7989 0xbcac9c8c79675b4a39281703 true [8]
    h.p43 (by decide +kernel)

theorem end4943 (h : Pending) : Excludes 13 6 29 0xa6aacbc9a3868785614132301 :=
  shadow 0xa6aacbc9a3868785614132301 true false 0x36671335452301 0x7a7989 0xbcac9c8c79675b4a39281703 true []
    h.p43 (by decide +kernel)

theorem end4944 (h : Pending) : Excludes 13 6 29 0x45bc4a288a9a78144656340201 :=
  shadow 0x45bc4a288a9a78144656340201 false false 0x201 0xab4927798967144534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end4945 : Excludes 13 6 29 0x2bab8967161545132301 :=
  early ThreeLayers.validThirteen 0x2bab8967161545132301 0xab8967161545132301 0 (0x2b,2,3,false,[1,2]) (by decide +kernel)

theorem end4946 (h : Pending) : Excludes 13 6 29 0x4bab8967161545132301 :=
  shadow 0x4bab8967161545132301 true false 0x17671335452301 0x89 0xbc352402 true [11]
    h.p41 (by decide +kernel)

theorem end4947 (h : Pending) : Excludes 13 6 29 0x3cbc9a48784656341201 :=
  shadow 0x3cbc9a48784656341201 true false 0x3656341201 0x9a4878 0x6c5b true [6]
    h.p10 (by decide +kernel)

theorem end4948 (h : Pending) : Excludes 13 6 29 0x7abc9a48784656341201 :=
  shadow 0x7abc9a48784656341201 true false 0x98784656341201 0xab 0xbcac8c79 true [8]
    h.p50 (by decide +kernel)

theorem end4949 (h : Pending) : Excludes 13 6 29 0x7ab89671545132301 :=
  shadow 0x7ab89671545132301 false true 0x201 0x9a78562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end4951 : Excludes 13 6 29 0x4c9a7814465634120201 :=
  shadow 0x4c9a7814465634120201 false false 0x360335452301 0x9a78 0x6c5c4c3c2c1c0c false [0]
    f20 (by decide +kernel)

theorem end4953 (h : Pending) : Excludes 13 6 29 0x129a78144656340201 :=
  shadow 0x129a78144656340201 false false 0x4541132301 0x8967 0xbcac9c8c7c6c3c25140c false [0]
    h.p11 (by decide +kernel)

theorem end4954 (h : Pending) : Excludes 13 6 29 0x46bc9a68785614132301 :=
  shadow 0x46bc9a68785614132301 true false 0x244656341201 0x9a78 0xbcab9c8b7c6b5c4b3c2b0b true [3]
    h.p35 (by decide +kernel)

theorem end4955 (h : Pending) : Excludes 13 6 29 0x7ab89474656341201 :=
  shadow 0x7ab89474656341201 true false 0x4504341201 0x8967 0xbcac9a8c7a6c5a3a true [6]
    h.p14 (by decide +kernel)

theorem end4956 : Excludes 13 6 29 0x49a785614132301 :=
  early ThreeLayers.validThirteen 0x49a785614132301 0x9a785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end4957 (h : Pending) : Excludes 13 6 29 0x1c785634120201 :=
  shadow 0x1c785634120201 false false 0x201 0x785634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end4958 : Excludes 13 6 29 0x45ab8915576745132301 :=
  early ThreeLayers.validThirteen 0x45ab8915576745132301 0xab8915576745132301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end4959 : Excludes 13 6 29 0x37ab89474656341201 :=
  early ThreeLayers.validThirteen 0x37ab89474656341201 0xab89474656341201 0 (0x37,21,21,true,[6]) (by decide +kernel)

theorem end4960 : Excludes 13 6 29 0x269a78161545132301 :=
  early ThreeLayers.validThirteen 0x269a78161545132301 0x9a78161545132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end4961 : Excludes 13 6 29 0x349a78044656341201 :=
  early ThreeLayers.validThirteen 0x349a78044656341201 0x9a78044656341201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end4962 : Excludes 13 6 29 0x49a78561514132301 :=
  early ThreeLayers.validThirteen 0x49a78561514132301 0x9a78561514132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end4963 (h : Pending) : Excludes 13 6 29 0x269a785624130201 :=
  shadow 0x269a785624130201 false false 0x201 0x89674513 0xbcac9c8c7c6c5c4c2c false [2]
    h.p0 (by decide +kernel)

theorem end4964 (h : Pending) : Excludes 13 6 29 0x149a78044656341201 :=
  shadow 0x149a78044656341201 true false 0x1404341201 0x7856 0xbcac8c796c5939 true [6]
    h.p13 (by decide +kernel)

theorem end4965 (h : Pending) : Excludes 13 6 29 0x459a78561514132301 :=
  shadow 0x459a78561514132301 false false 0x4541132301 0x8967 0xbcac9c8c7c6c5c4c14 false [4]
    h.p11 (by decide +kernel)

theorem end4966 : Excludes 13 6 29 0x45ab893715576745132301 :=
  early ThreeLayers.validThirteen 0x45ab893715576745132301 0xab893715576745132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end4967 (h : Pending) : Excludes 13 6 29 0x1c9a4878465634120201 :=
  shadow 0x1c9a4878465634120201 false false 0x201 0x9a4878465634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end4968 (h : Pending) : Excludes 13 6 29 0x6bab8967161545132301 :=
  shadow 0x6bab8967161545132301 true false 0x17671335452301 0x89 0xbc352402 true [11]
    h.p41 (by decide +kernel)

theorem end4969 (h : Pending) : Excludes 13 6 29 0xab9a7814465634120201 :=
  shadow 0xab9a7814465634120201 true false 0x14465634120201 0x78 0xbc true [11]
    h.p40 (by decide +kernel)

theorem end4971 (h : Pending) : Excludes 13 6 29 0xbab89474656341201 :=
  shadow 0xbab89474656341201 true false 0x3656341201 0x8947 0xbc6c5a3a271403 true [6]
    h.p10 (by decide +kernel)

theorem end4972 (h : Pending) : Excludes 13 6 29 0x29ab893715576745132301 :=
  shadow 0x29ab893715576745132301 true false 0x78671335452301 0x9a 0xbcac9c8c7c67473527 true []
    h.p46 (by decide +kernel)

theorem end4974 (h : Pending) : Excludes 13 6 29 0x3cab693868785614132301 :=
  shadow 0x3cab693868785614132301 true false 0x3645132301 0x9a1857 0xbcac9c8c6b5b4724150b true []
    h.p36 (by decide +kernel)

theorem end4977 (h : Pending) : Excludes 13 6 29 0x6c47672445022301 :=
  shadow 0x6c47672445022301 false false 0x201 0x51355634 0x6c56453423170c false [0]
    h.p0 (by decide +kernel)

theorem end4978 (h : Pending) : Excludes 13 6 29 0x3778462445022301 :=
  shadow 0x3778462445022301 true false 0x2445131201 0x67 0xbcac9c8c7c46361301 true [7]
    h.p16 (by decide +kernel)

theorem end4979 (h : Pending) : Excludes 13 6 29 0x5778462445022301 :=
  shadow 0x5778462445022301 false true 0x611545132301 0 0xbcac9c8c7c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end4980 (h : Pending) : Excludes 13 6 29 0x6778462445022301 :=
  shadow 0x6778462445022301 false true 0x465641132301 0 0xbcac9c8c5c473c23170c false [0]
    h.p25 (by decide +kernel)

theorem end4981 : Excludes 13 6 29 0x6746672445022301 :=
  shadow 0x6746672445022301 false true 0x141545132301 0 0xbcac9c8c7c6c5c453c23160c false [0]
    f29 (by decide +kernel)

theorem end4982 : Excludes 13 6 29 0x385cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x385cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x38,23,23,false,[]) (by decide +kernel)

theorem end4983 (h : Pending) : Excludes 13 6 29 0x12bc8a9a78144656340201 :=
  shadow 0x12bc8a9a78144656340201 false false 0x4541132301 0xab798967 0xbcac9c8c7c6c3c25140c false [0]
    h.p11 (by decide +kernel)

theorem end4984 (h : Pending) : Excludes 13 6 29 0x12bc4a8a9a78144656340201 :=
  shadow 0x12bc4a8a9a78144656340201 false false 0x4541132301 0xab19798967 0xbcac9c8c7c6c3c25140c false [0]
    h.p11 (by decide +kernel)

theorem end4985 (h : Pending) : Excludes 13 6 29 0x1bbc8a9a78465634120201 :=
  shadow 0x1bbc8a9a78465634120201 false false 0x201 0x8a9a7846563412 0xbc1c false [1]
    h.p0 (by decide +kernel)

theorem end4986 (h : Pending) : Excludes 13 6 29 0x1cbc288a9a78144656340201 :=
  shadow 0x1cbc288a9a78144656340201 false false 0x465641132301 0xb88a9a78 0x6c5b3c2b140c false [0]
    h.p25 (by decide +kernel)

theorem end4987 : Excludes 13 6 29 0x129bab8915576745022301 :=
  shadow 0x129bab8915576745022301 false false 0x141545132301 0x798967 0xbcac9a8c7a6c4c3a240c false [0]
    f29 (by decide +kernel)

theorem end4988 (h : Pending) : Excludes 13 6 29 0x19bc8a9a78465634120201 :=
  shadow 0x19bc8a9a78465634120201 false false 0x201 0xab897846563412 0xbcac9c1c false [1]
    h.p0 (by decide +kernel)

theorem end4989 (h : Pending) : Excludes 13 6 29 0x35ab7989672445022301 :=
  shadow 0x35ab7989672445022301 true false 0x13340201 0x9a687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end4990 (h : Pending) : Excludes 13 6 29 0x199a78465634120201 :=
  shadow 0x199a78465634120201 false false 0x201 0x7846563412 0xbcac9c1c false [1]
    h.p0 (by decide +kernel)

theorem end4992 (h : Pending) : Excludes 13 6 29 0x159a78465634120201 :=
  shadow 0x159a78465634120201 false false 0x201 0x8967453412 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end4993 (h : Pending) : Excludes 13 6 29 0x149a4878465634120201 :=
  shadow 0x149a4878465634120201 true false 0x14465634120201 0x78 0xbcac8c796c5939 true [6]
    h.p40 (by decide +kernel)

theorem end4994 : Excludes 13 6 29 0x1a9a7814465634120201 :=
  early ThreeLayers.validThirteen 0x1a9a7814465634120201 0x9a7814465634120201 0 (0x1a,0,1,false,[0,1]) (by decide +kernel)

theorem end4995 (h : Pending) : Excludes 13 6 29 0x159a4878465634120201 :=
  shadow 0x159a4878465634120201 false false 0x201 0x894767453412 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end4996 (h : Pending) : Excludes 13 6 29 0x179a4878465634120201 :=
  shadow 0x179a4878465634120201 true false 0x16376735452301 0x89 0xbcac9c8c7c6c5c4c3c2c true [2]
    h.p49 (by decide +kernel)

theorem end4997 (h : Pending) : Excludes 13 6 29 0x357a7989672445022301 :=
  shadow 0x357a7989672445022301 true false 0x13340201 0x69687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end4998 (h : Pending) : Excludes 13 6 29 0x357bab7989672445022301 :=
  shadow 0x357bab7989672445022301 true false 0x13340201 0x6a9a687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end4999 (h : Pending) : Excludes 13 6 29 0x2558576745022301 :=
  shadow 0x2558576745022301 false false 0x66335452301 0 0xbcac9c8c7c6c564c372c170c false [0]
    h.p24 (by decide +kernel)

theorem end5000 : Excludes 13 6 29 0x2578155614132301 :=
  early ThreeLayers.validThirteen 0x2578155614132301 0x78155614132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end5001 : Excludes 13 6 29 0x3a7a7989672445022301 :=
  shadow 0x3a7a7989672445022301 false false 0x5414132301 0x688967 0xbcac8c6c59483526170c false [0]
    f12 (by decide +kernel)

theorem end5002 : Excludes 13 6 29 0x5a7a7989672445022301 :=
  shadow 0x5a7a7989672445022301 false false 0x5414132301 0x688967 0xbcac8c48392c1706 false [2]
    f12 (by decide +kernel)

theorem end5003 (h : Pending) : Excludes 13 6 29 0x199a4878465634120201 :=
  shadow 0x199a4878465634120201 false false 0x201 0x487846563412 0xbcac9c1c false [1]
    h.p0 (by decide +kernel)

theorem end5004 : Excludes 13 6 29 0x268916671545132301 :=
  early ThreeLayers.validThirteen 0x268916671545132301 0x8916671545132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end5005 : Excludes 13 6 29 0x128915576745022301 :=
  shadow 0x128915576745022301 false false 0x141545132301 0x67 0xbcac9c8c786c4c38240c false [0]
    f29 (by decide +kernel)

theorem end5006 : Excludes 13 6 29 0x468916671545132301 :=
  shadow 0x468916671545132301 false false 0x141545132301 0x67 0xbcac9c8c786c4c1c false [1]
    f29 (by decide +kernel)

theorem end5007 (h : Pending) : Excludes 13 6 29 0x5778155614132301 :=
  shadow 0x5778155614132301 false false 0x66335452301 0 0xbcac9c8c674535241c02 false [1]
    h.p24 (by decide +kernel)

theorem end5008 (h : Pending) : Excludes 13 6 29 0x7c672445022301 :=
  shadow 0x7c672445022301 false true 0x201 0x355634 0x6756453423170c false [0]
    h.p0 (by decide +kernel)

theorem end5009 (h : Pending) : Excludes 13 6 29 0x3589672445022301 :=
  shadow 0x3589672445022301 true false 0x13340201 0x7856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5010 (h : Pending) : Excludes 13 6 29 0x359a78462445022301 :=
  shadow 0x359a78462445022301 true false 0x13340201 0x896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5011 (h : Pending) : Excludes 13 6 29 0x353a6aacbc9a68785614132301 :=
  shadow 0x353a6aacbc9a68785614132301 false true 0x201 0x69299bab8947465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end5012 : Excludes 13 6 29 0x16bc684a288a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x16bc684a288a9a78144656340201 0xbc684a288a9a78144656340201 0 (0x16,18,18,false,[]) (by decide +kernel)

theorem end5013 (h : Pending) : Excludes 13 6 29 0x1cbc684a288a9a78144656340201 :=
  shadow 0x1cbc684a288a9a78144656340201 false false 0x465641132301 0x381ab88a9a78 0x6c5b3c2b140c false [0]
    h.p25 (by decide +kernel)

theorem end5014 (h : Pending) : Excludes 13 6 29 0x1cbc4a288a9a78144656340201 :=
  shadow 0x1cbc4a288a9a78144656340201 false false 0x465641132301 0x1ab88a9a78 0x6c5b3c2b140c false [0]
    h.p25 (by decide +kernel)

theorem end5015 (h : Pending) : Excludes 13 6 29 0x35bc8a9a78462445022301 :=
  shadow 0x35bc8a9a78462445022301 true false 0x13340201 0xab79896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5016 (h : Pending) : Excludes 13 6 29 0x35bc6a8a9a78462445022301 :=
  shadow 0x35bc6a8a9a78462445022301 true false 0x13340201 0xab5979896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5017 (h : Pending) : Excludes 13 6 29 0x35ab477989672445022301 :=
  shadow 0x35ab477989672445022301 true false 0x13340201 0x9a36687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5018 (h : Pending) : Excludes 13 6 29 0x358b8a9a78462445022301 :=
  shadow 0x358b8a9a78462445022301 true false 0x13340201 0x7a79896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5019 (h : Pending) : Excludes 13 6 29 0x35ab8947672445022301 :=
  shadow 0x35ab8947672445022301 true false 0x13340201 0x9a783656 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5020 (h : Pending) : Excludes 13 6 29 0x366b9bab8946672445022301 :=
  shadow 0x366b9bab8946672445022301 true false 0x13340201 0x5a8a9a783556 0xbcac9c8c7c6c453512 true [6]
    h.p3 (by decide +kernel)

theorem end5021 (h : Pending) : Excludes 13 6 29 0x36bc6a8a9a78462445022301 :=
  shadow 0x36bc6a8a9a78462445022301 false false 0xab944868785624022301 0 0xbcac8c796c594c392c0c false [0]
    h.p116 (by decide +kernel)

theorem end5022 : Excludes 13 6 29 0x4b566a8a9a78462445022301 :=
  shadow 0x4b566a8a9a78462445022301 false false 0x54497989672445022301 0 0xbcac9c8c7c6c4c false [4]
    f113 (by decide +kernel)

theorem end5023 (h : Pending) : Excludes 13 6 29 0xbc566a8a9a78462445022301 :=
  shadow 0xbc566a8a9a78462445022301 false false 0xab944868785624022301 0 0xbcac8c796c594c2c false [2]
    h.p116 (by decide +kernel)

theorem end5024 (h : Pending) : Excludes 13 6 29 0x365b9bab8925576745022301 :=
  shadow 0x365b9bab8925576745022301 false true 0x32301 0x59798967155245 0xbcac9a8c7a6c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end5025 (h : Pending) : Excludes 13 6 29 0x4c5b7bab7989671545132301 :=
  shadow 0x4c5b7bab7989671545132301 false false 0x6a9a68785641132301 0x1a 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end5026 (h : Pending) : Excludes 13 6 29 0xac5b7bab397989671545132301 :=
  shadow 0xac5b7bab397989671545132301 false false 0x37576745132301 0x9a5a1989 0xbcac79685948 false [10]
    h.p53 (by decide +kernel)

theorem end5027 (h : Pending) : Excludes 13 6 29 0xacbc9a785624130201 :=
  shadow 0xacbc9a785624130201 true false 0x9a785624130201 0 0x9b true [12]
    h.p51 (by decide +kernel)

theorem end5030 (h : Pending) : Excludes 13 6 29 0x1cbc8a9a78144656340201 :=
  shadow 0x1cbc8a9a78144656340201 false false 0x465641132301 0x8a9a78 0x6c5b3c2b140c false [0]
    h.p25 (by decide +kernel)

theorem end5031 (h : Pending) : Excludes 13 6 29 0x14acbc9a48784656340201 :=
  shadow 0x14acbc9a48784656340201 true false 0x17671335452301 0x9a68 0x9b675747382806 true [12]
    h.p41 (by decide +kernel)

theorem end5032 (h : Pending) : Excludes 13 6 29 0x1cbc4a8a9a78144656340201 :=
  shadow 0x1cbc4a8a9a78144656340201 false false 0x465641132301 0x1a8a9a78 0x6c5b3c2b140c false [0]
    h.p25 (by decide +kernel)

theorem end5033 (h : Pending) : Excludes 13 6 29 0x6c3b9bab8915576745132301 :=
  shadow 0x6c3b9bab8915576745132301 false false 0x37576745132301 0x199a89 0xbcac7a6c5948 false [6]
    h.p53 (by decide +kernel)

theorem end5034 (h : Pending) : Excludes 13 6 29 0x6c9bab8915576745132301 :=
  shadow 0x6c9bab8915576745132301 false true 0x201 0x8a9a7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5035 (h : Pending) : Excludes 13 6 29 0xc3b9bab8915576745132301 :=
  shadow 0xc3b9bab8915576745132301 false true 0x201 0xa8a9a7824465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5036 (h : Pending) : Excludes 13 6 29 0x6c5b9bab8915576745132301 :=
  shadow 0x6c5b9bab8915576745132301 false true 0x201 0x2a8a9a7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5037 (h : Pending) : Excludes 13 6 29 0x6c5b9bab893715576745132301 :=
  shadow 0x6c5b9bab893715576745132301 false true 0x201 0x2a8a9a786042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5038 (h : Pending) : Excludes 13 6 29 0x6cbc9a78161545132301 :=
  shadow 0x6cbc9a78161545132301 true false 0x161335452301 0x9a78 0x352402 true [12]
    h.p19 (by decide +kernel)

theorem end5039 (h : Pending) : Excludes 13 6 29 0xac5b9bab893715576745132301 :=
  shadow 0xac5b9bab893715576745132301 false false 0x37576745132301 0x5a9a8915 0xbcac false [10]
    h.p53 (by decide +kernel)

theorem end5040 (h : Pending) : Excludes 13 6 29 0xac3b9bab893715576745132301 :=
  shadow 0xac3b9bab893715576745132301 false false 0x37576745132301 0x3a9a8915 0xbcac false [10]
    h.p53 (by decide +kernel)

theorem end5041 (h : Pending) : Excludes 13 6 29 0x356c6b9bab8946672445022301 :=
  shadow 0x356c6b9bab8946672445022301 true false 0x13340201 0x5b5a8a9a783556 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5042 (h : Pending) : Excludes 13 6 29 0x159bab89576745130201 :=
  shadow 0x159bab89576745130201 true false 0x144656341201 0x8907 0xbc8a6757473727 true [11]
    h.p22 (by decide +kernel)

theorem end5043 (h : Pending) : Excludes 13 6 29 0x149bab89474656340201 :=
  shadow 0x149bab89474656340201 true false 0x165614132301 0x8957 0xbc8a675746352705 true [11]
    h.p32 (by decide +kernel)

theorem end5044 (h : Pending) : Excludes 13 6 29 0x5c4a8a9a78144656340201 :=
  shadow 0x5c4a8a9a78144656340201 false false 0x201 0x49798967544134 0xac9c8c7c6c5c2a150c false [0]
    h.p0 (by decide +kernel)

theorem end5045 : Excludes 13 6 29 0x395cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x395cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x39,23,23,false,[]) (by decide +kernel)

theorem end5046 (h : Pending) : Excludes 13 6 29 0x796b9bab8926466745022301 :=
  shadow 0x796b9bab8926466745022301 false false 0x7a7989672445022301 0x49 0xbcac9a8c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end5047 : Excludes 13 6 29 0x47566a8a9a78462445022301 :=
  shadow 0x47566a8a9a78462445022301 false false 0x54497989672445022301 0 0xbcac9c8c7c6c4c false [4]
    f113 (by decide +kernel)

theorem end5048 (h : Pending) : Excludes 13 6 29 0x9b566a8a9a78462445022301 :=
  shadow 0x9b566a8a9a78462445022301 false true 0x611545132301 0x46698978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end5049 : Excludes 13 6 29 0x236aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x236aacbc9a3868785614132301 0x6aacbc9a3868785614132301 0 (0x23,21,21,false,[]) (by decide +kernel)

theorem end5050 (h : Pending) : Excludes 13 6 29 0x25ab896745130201 :=
  shadow 0x25ab896745130201 false true 0x201 0x9a785634 0xbcac9c8c7c6c5c34130c false [0]
    h.p0 (by decide +kernel)

theorem end5051 (h : Pending) : Excludes 13 6 29 0x5a9bab89576745130201 :=
  shadow 0x5a9bab89576745130201 false false 0x201 0x9a8957674513 0xbcac5c false [5]
    h.p0 (by decide +kernel)

theorem end5052 : Excludes 13 6 29 0x345cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x345cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x34,23,23,false,[]) (by decide +kernel)

theorem end5053 (h : Pending) : Excludes 13 6 29 0x359bab8946672445022301 :=
  shadow 0x359bab8946672445022301 true false 0x13340201 0x8a9a783556 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5054 (h : Pending) : Excludes 13 6 29 0x356b9bab8946672445022301 :=
  shadow 0x356b9bab8946672445022301 true false 0x13340201 0x5a8a9a783556 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5055 : Excludes 13 6 29 0x9a8c6aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9a8c6aacbc9a68785614132301 0x8c6aacbc9a68785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end5056 : Excludes 13 6 29 0x788c6aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x788c6aacbc9a68785614132301 0x8c6aacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end5057 : Excludes 13 6 29 0x9a6aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9a6aacbc9a68785614132301 0x6aacbc9a68785614132301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end5058 : Excludes 13 6 29 0x37bc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37bc9a3868785614132301 0xbc9a3868785614132301 0 (0x37,16,16,false,[]) (by decide +kernel)

theorem end5059 : Excludes 13 6 29 0x899bab89576745130201 :=
  early ThreeLayers.validThirteen 0x899bab89576745130201 0x9bab89576745130201 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end5060 : Excludes 13 6 29 0x9a6aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a6aacbc9a3868785614132301 0x6aacbc9a3868785614132301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end5061 : Excludes 13 6 29 0x365cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x365cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x36,23,23,false,[]) (by decide +kernel)

theorem end5063 (h : Pending) : Excludes 13 6 29 0x9ab6968785614132301 :=
  shadow 0x9ab6968785614132301 true false 0x16376735452301 0x89 0xbc9c8a7c6c5a463c2a01 true [3]
    h.p49 (by decide +kernel)

theorem end5064 (h : Pending) : Excludes 13 6 29 0x9ab693868785614132301 :=
  shadow 0x9ab693868785614132301 true false 0x16376735452301 0x89 0xbcac9a8c7a6a5a46352a01 true []
    h.p49 (by decide +kernel)

theorem end5065 (h : Pending) : Excludes 13 6 29 0x4cbc9a785614132301 :=
  shadow 0x4cbc9a785614132301 true false 0x24341201 0x9a7856 0xbc4b3c2b0b true [3]
    h.p8 (by decide +kernel)

theorem end5066 (h : Pending) : Excludes 13 6 29 0x3cbc9a784656341201 :=
  shadow 0x3cbc9a784656341201 true false 0x3656341201 0x9a78 0x6c5b true [6]
    h.p10 (by decide +kernel)

theorem end5067 (h : Pending) : Excludes 13 6 29 0x498a9a784656340201 :=
  shadow 0x498a9a784656340201 false false 0x201 0x8978465634 0xbcac9c4c false [4]
    h.p0 (by decide +kernel)

theorem end5069 (h : Pending) : Excludes 13 6 29 0x6c9bab893715576745132301 :=
  shadow 0x6c9bab893715576745132301 false true 0x201 0x8a9a786042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5070 (h : Pending) : Excludes 13 6 29 0x568a9a78462445022301 :=
  shadow 0x568a9a78462445022301 false true 0x4541132301 0x798967 0xbcac9c8c7c6c4c3c2c1303 false [2]
    h.p11 (by decide +kernel)

theorem end5071 : Excludes 13 6 29 0x788a9a784656340201 :=
  early ThreeLayers.validThirteen 0x788a9a784656340201 0x8a9a784656340201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end5072 (h : Pending) : Excludes 13 6 29 0x398926466745022301 :=
  shadow 0x398926466745022301 false true 0x6376735452301 0 0xbcac9c57453627180c false [0]
    h.p48 (by decide +kernel)

theorem end5073 (h : Pending) : Excludes 13 6 29 0xa8c6aacbc9a68785614132301 :=
  shadow 0xa8c6aacbc9a68785614132301 true false 0x36671335452301 0x7a7989 0xab9b8b79675b4a39281703 true []
    h.p43 (by decide +kernel)

theorem end5074 (h : Pending) : Excludes 13 6 29 0x238c3a6aacbc9a68785614132301 :=
  shadow 0x238c3a6aacbc9a68785614132301 false false 0x37576745132301 0xa5159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end5075 (h : Pending) : Excludes 13 6 29 0x358946672445022301 :=
  shadow 0x358946672445022301 true false 0x13340201 0x783556 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5076 (h : Pending) : Excludes 13 6 29 0x9aab8967161545132301 :=
  shadow 0x9aab8967161545132301 false false 0x17671545132301 0x89 0xbcac9c false [9]
    h.p52 (by decide +kernel)

theorem end5077 (h : Pending) : Excludes 13 6 29 0xcbc9a48784656341201 :=
  shadow 0xcbc9a48784656341201 true false 0x9a785624130201 0x68 0x6c463b23 true [6]
    h.p51 (by decide +kernel)

theorem end5078 : Excludes 13 6 29 0x479a7814465634120201 :=
  shadow 0x479a7814465634120201 false false 0x36670335452301 0x89 0xbcac9c8c7c6c5c4c3c2c1c0c false [0]
    f42 (by decide +kernel)

theorem end5079 (h : Pending) : Excludes 13 6 29 0x3c7814465634120201 :=
  shadow 0x3c7814465634120201 false false 0x201 0x7831165634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end5080 : Excludes 13 6 29 0x895c5b9bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x895c5b9bab8915576745132301 0x5c5b9bab8915576745132301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end5081 : Excludes 13 6 29 0x895c5b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x895c5b9bab893715576745132301 0x5c5b9bab893715576745132301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end5082 (h : Pending) : Excludes 13 6 29 0xbcab8967161545132301 :=
  shadow 0xbcab8967161545132301 true false 0x17671335452301 0x89 0x352402 true [12]
    h.p41 (by decide +kernel)

theorem end5083 : Excludes 13 6 29 0x1bab8967161545132301 :=
  early ThreeLayers.validThirteen 0x1bab8967161545132301 0xab8967161545132301 0 (0x1b,0,1,false,[0,1]) (by decide +kernel)

theorem end5084 (h : Pending) : Excludes 13 6 29 0x7cbc9a786745341201 :=
  shadow 0x7cbc9a786745341201 true false 0x786745341201 0x9a 0x8c6b true [8]
    h.p30 (by decide +kernel)

theorem end5085 (h : Pending) : Excludes 13 6 29 0x7a9a7814465634120201 :=
  shadow 0x7a9a7814465634120201 true false 0x14465634120201 0x78 0xbcac true [10]
    h.p40 (by decide +kernel)

theorem end5087 (h : Pending) : Excludes 13 6 29 0x46bc9a3868785614132301 :=
  shadow 0x46bc9a3868785614132301 true false 0x244656341201 0x9a78 0xac9b8c7b6b564b362b0b true []
    h.p35 (by decide +kernel)

theorem end5088 (h : Pending) : Excludes 13 6 29 0x5cab8915576745132301 :=
  shadow 0x5cab8915576745132301 true false 0x361335452301 0x9a78 0xbcac9c8c7c6b5c4b3c2b0b true [3]
    h.p21 (by decide +kernel)

theorem end5089 (h : Pending) : Excludes 13 6 29 0x5cab893715576745132301 :=
  shadow 0x5cab893715576745132301 true false 0x361335452301 0x9a78 0xbcac9c8c7c6b4b352b0b true []
    h.p21 (by decide +kernel)

theorem end5091 : Excludes 13 6 29 0x2c8967161545132301 :=
  early ThreeLayers.validThirteen 0x2c8967161545132301 0x8967161545132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end5092 (h : Pending) : Excludes 13 6 29 0x4c9a78044656341201 :=
  shadow 0x4c9a78044656341201 true false 0x4504341201 0x8967 0xac9c8c7c6c5a3a true [6]
    h.p14 (by decide +kernel)

theorem end5093 (h : Pending) : Excludes 13 6 29 0x4c9a78561514132301 :=
  shadow 0x4c9a78561514132301 true false 0x4504341201 0x8967 0xac9c8c7c6c5a3c231a0a true [3]
    h.p14 (by decide +kernel)

theorem end5094 (h : Pending) : Excludes 13 6 29 0x6c9a785624130201 :=
  shadow 0x6c9a785624130201 false true 0x201 0x9a785634 0x56463425130c false [0]
    h.p0 (by decide +kernel)

theorem end5097 (h : Pending) : Excludes 13 6 29 0x1a9a78144656340201 :=
  shadow 0x1a9a78144656340201 false false 0x465641132301 0x78 0xbcac6c593c29140c false [0]
    h.p25 (by decide +kernel)

theorem end5098 (h : Pending) : Excludes 13 6 29 0x499a78044656341201 :=
  shadow 0x499a78044656341201 false true 0x201 0x7814465634 0xbcac9c4c1201 false [4]
    h.p0 (by decide +kernel)

theorem end5099 (h : Pending) : Excludes 13 6 29 0x499a78561514132301 :=
  shadow 0x499a78561514132301 false false 0x465641132301 0x78 0xbcac9c4c14 false [4]
    h.p25 (by decide +kernel)

theorem end5100 (h : Pending) : Excludes 13 6 29 0x699a78161545132301 :=
  shadow 0x699a78161545132301 false false 0x611545132301 0x78 0xbcac9c6c16 false [6]
    h.p27 (by decide +kernel)

theorem end5101 (h : Pending) : Excludes 13 6 29 0x3cab893715576745132301 :=
  shadow 0x3cab893715576745132301 true false 0x3645132301 0x9a7851 0xbcac9c8c7c6b4b24150b true []
    h.p36 (by decide +kernel)

theorem end5103 : Excludes 13 6 29 0x23ab893715576745132301 :=
  early ThreeLayers.validThirteen 0x23ab893715576745132301 0xab893715576745132301 0 (0x23,20,20,false,[]) (by decide +kernel)

theorem end5106 (h : Pending) : Excludes 13 6 29 0x14488a9a784656340201 :=
  shadow 0x14488a9a784656340201 true false 0x17671335452301 0x68 0xbcac89786c5647392806 true [6]
    h.p41 (by decide +kernel)

theorem end5107 (h : Pending) : Excludes 13 6 29 0x7c78044656341201 :=
  shadow 0x7c78044656341201 false false 0x201 0x68785634 0x8c7c6857463524130c false [0]
    h.p0 (by decide +kernel)

theorem end5108 (h : Pending) : Excludes 13 6 29 0x7978561514132301 :=
  shadow 0x7978561514132301 false false 0x465641132301 0 0xbcac9c8c7c14 false [7]
    h.p25 (by decide +kernel)

theorem end5109 (h : Pending) : Excludes 13 6 29 0x7978161545132301 :=
  shadow 0x7978161545132301 false false 0x611545132301 0 0xbcac9c8c7c16 false [7]
    h.p27 (by decide +kernel)

theorem end5110 (h : Pending) : Excludes 13 6 29 0x47784656340201 :=
  shadow 0x47784656340201 false false 0x201 0x465634 0xbcac9c8c7c4c false [4]
    h.p0 (by decide +kernel)

theorem end5111 (h : Pending) : Excludes 13 6 29 0x599bab89576745130201 :=
  shadow 0x599bab89576745130201 true false 0x6989671335452301 0 0xbc8c7c584a39271806 true [7]
    h.p64 (by decide +kernel)

theorem end5112 : Excludes 13 6 29 0x893c3b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x893c3b9bab893715576745132301 0x3c3b9bab893715576745132301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end5113 (h : Pending) : Excludes 13 6 29 0x1cbc488a9a784656340201 :=
  shadow 0x1cbc488a9a784656340201 true false 0x488a9a784656340201 0 0 true [12]
    h.p84 (by decide +kernel)

theorem end5114 (h : Pending) : Excludes 13 6 29 0xac3b9bab8915576745132301 :=
  shadow 0xac3b9bab8915576745132301 true false 0x488a9a784656340201 0 0xbc9a8b7a69584736251403 true []
    h.p84 (by decide +kernel)

theorem end5115 (h : Pending) : Excludes 13 6 29 0x48bc8a9a784656341201 :=
  shadow 0x48bc8a9a784656341201 true false 0x78671335452301 0x9a 0xac9b8b786c56473b281706 true [6]
    h.p46 (by decide +kernel)

theorem end5116 : Excludes 13 6 29 0x893b9bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x893b9bab8915576745132301 0x3b9bab8915576745132301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end5117 : Excludes 13 6 29 0x899bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x899bab8915576745132301 0x9bab8915576745132301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end5118 : Excludes 13 6 29 0x899bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x899bab893715576745132301 0x9bab893715576745132301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end5119 (h : Pending) : Excludes 13 6 29 0x48bc6a8a9a784656341201 :=
  shadow 0x48bc6a8a9a784656341201 true false 0x78671335452301 0x9a 0xac9b8b7856473b281706 true []
    h.p46 (by decide +kernel)

theorem end5120 (h : Pending) : Excludes 13 6 29 0x6a8915576745132301 :=
  shadow 0x6a8915576745132301 false true 0x201 0x7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5121 (h : Pending) : Excludes 13 6 29 0x7a9a78044656341201 :=
  shadow 0x7a9a78044656341201 true false 0x144656341201 0x78 0xbcac01 true [10]
    h.p22 (by decide +kernel)

theorem end5122 : Excludes 13 6 29 0x893b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x893b9bab893715576745132301 0x3b9bab893715576745132301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end5123 (h : Pending) : Excludes 13 6 29 0x19488a9a784656340201 :=
  shadow 0x19488a9a784656340201 true false 0x13340201 0x68847856 0xbcac6c4639 true [6]
    h.p3 (by decide +kernel)

theorem end5124 (h : Pending) : Excludes 13 6 29 0x6a893715576745132301 :=
  shadow 0x6a893715576745132301 false true 0x201 0x786042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5125 (h : Pending) : Excludes 13 6 29 0x7c4a8a9a78144656340201 :=
  shadow 0x7c4a8a9a78144656340201 false false 0x201 0x49198974465634 0xac9c8c7c2a170c false [0]
    h.p0 (by decide +kernel)

theorem end5126 (h : Pending) : Excludes 13 6 29 0x6cbc9a68785614132301 :=
  shadow 0x6cbc9a68785614132301 true false 0x78671335452301 0x9a 0x786756483c26170b true [3]
    h.p46 (by decide +kernel)

theorem end5127 (h : Pending) : Excludes 13 6 29 0x4cab6968785614132301 :=
  shadow 0x4cab6968785614132301 true false 0x231201 0x9a58576745 0xab9b8b7b6b5b4b3c2b0b true [3]
    h.p2 (by decide +kernel)

theorem end5128 (h : Pending) : Excludes 13 6 29 0x588a9a78144656340201 :=
  shadow 0x588a9a78144656340201 false false 0x201 0x798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5129 (h : Pending) : Excludes 13 6 29 0x7a9a78561514132301 :=
  shadow 0x7a9a78561514132301 true false 0x165614132301 0x78 0xbcac true [10]
    h.p32 (by decide +kernel)

theorem end5130 (h : Pending) : Excludes 13 6 29 0x1c78044656341201 :=
  shadow 0x1c78044656341201 false false 0x201 0x78465634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end5131 (h : Pending) : Excludes 13 6 29 0x5889671514132301 :=
  shadow 0x5889671514132301 false false 0x4541132301 0x67 0xbcac9c8c5c14 false [5]
    h.p11 (by decide +kernel)

theorem end5132 (h : Pending) : Excludes 13 6 29 0x67989671445132301 :=
  shadow 0x67989671445132301 false true 0x201 0x6878562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5133 (h : Pending) : Excludes 13 6 29 0x8a8c6aacbc9a68785614132301 :=
  shadow 0x8a8c6aacbc9a68785614132301 true false 0x351545132301 0x7a798967 0xab89675b4a39281706 true []
    h.p62 (by decide +kernel)

theorem end5134 (h : Pending) : Excludes 13 6 29 0x7cab79896745341201 :=
  shadow 0x7cab79896745341201 true false 0x786745341201 0x9a 0xbcac9c8b6b true [9]
    h.p30 (by decide +kernel)

theorem end5135 (h : Pending) : Excludes 13 6 29 0x19699a68785614132301 :=
  shadow 0x19699a68785614132301 false false 0x4668785641132301 0 0xbcac9c6c14 false [6]
    h.p68 (by decide +kernel)

theorem end5136 : Excludes 13 6 29 0x677989671445132301 :=
  early ThreeLayers.validThirteen 0x677989671445132301 0x7989671445132301 0 (0x67,24,24,true,[9]) (by decide +kernel)

theorem end5137 : Excludes 13 6 29 0x788a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x788a9a78144656340201 0x8a9a78144656340201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end5138 : Excludes 13 6 29 0x784a8a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x784a8a9a78144656340201 0x4a8a9a78144656340201 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end5139 : Excludes 13 6 29 0x4589576745130201 :=
  early ThreeLayers.validThirteen 0x4589576745130201 0x89576745130201 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end5140 (h : Pending) : Excludes 13 6 29 0x388925576745022301 :=
  shadow 0x388925576745022301 false true 0x32301 0x15576745 0xbcac9c8c28180c false [0]
    h.p1 (by decide +kernel)

theorem end5141 : Excludes 13 6 29 0x588925576745022301 :=
  shadow 0x588925576745022301 false false 0x36670335452301 0 0xbcac9c8c786c584c382c180c false [0]
    f42 (by decide +kernel)

theorem end5142 : Excludes 13 6 29 0x285889576745022301 :=
  shadow 0x285889576745022301 false false 0x36670335452301 0 0xbcac9c8c7c675c473723180c false [0]
    f42 (by decide +kernel)

theorem end5143 (h : Pending) : Excludes 13 6 29 0x1c26466745022301 :=
  shadow 0x1c26466745022301 false true 0x201 0x15355634 0x67574737120c false [0]
    h.p0 (by decide +kernel)

theorem end5144 : Excludes 13 6 29 0x2526466745022301 :=
  early ThreeLayers.validThirteen 0x2526466745022301 0x26466745022301 0 (0x25,6,6,false,[4]) (by decide +kernel)

theorem end5145 (h : Pending) : Excludes 13 6 29 0x5678462445022301 :=
  shadow 0x5678462445022301 false true 0x4541132301 0x67 0xbcac9c8c7c6c4c3c2c1303 false [2]
    h.p11 (by decide +kernel)

theorem end5146 : Excludes 13 6 29 0x57477989672445022301 :=
  shadow 0x57477989672445022301 false true 0x8225576745022301 0 0xbcac9c8c786c5c45362c1407 false [2]
    f76 (by decide +kernel)

theorem end5147 : Excludes 13 6 29 0x5646672445022301 :=
  shadow 0x5646672445022301 false true 0x141545132301 0 0xbcac9c8c7c6c5c4c35251303 false [4]
    f29 (by decide +kernel)

theorem end5148 : Excludes 13 6 29 0x34784656340201 :=
  early ThreeLayers.validThirteen 0x34784656340201 0x784656340201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end5149 (h : Pending) : Excludes 13 6 29 0x584a8a9a78144656340201 :=
  shadow 0x584a8a9a78144656340201 false false 0x201 0x49798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5150 : Excludes 13 6 29 0x3b5cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x3b5cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x3b,23,23,false,[]) (by decide +kernel)

theorem end5151 (h : Pending) : Excludes 13 6 29 0x3b566a8a9a78462445022301 :=
  shadow 0x3b566a8a9a78462445022301 true false 0x2445131201 0x5449798967 0xbc9a8a7a6a4a3a1301 true [11]
    h.p16 (by decide +kernel)

theorem end5152 : Excludes 13 6 29 0x5b6b6a8a9a78462445022301 :=
  shadow 0x5b6b6a8a9a78462445022301 false false 0xa9494868785624022301 0 0xbcac9a8c7a6c5a4c2c false [2]
    f117 (by decide +kernel)

theorem end5153 (h : Pending) : Excludes 13 6 29 0x8c5c5b9bab8915576745132301 :=
  shadow 0x8c5c5b9bab8915576745132301 true false 0x9bab89576745132301 0x5b15 0 true [12]
    h.p109 (by decide +kernel)

theorem end5154 : Excludes 13 6 29 0x46aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x46aacbc9a68785614132301 0x6aacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end5155 (h : Pending) : Excludes 13 6 29 0x14bc8a9a784656341201 :=
  shadow 0x14bc8a9a784656341201 true false 0x144656341201 0x9a78 0xac9b7b true [10]
    h.p22 (by decide +kernel)

theorem end5156 (h : Pending) : Excludes 13 6 29 0x1cbc9a68785614132301 :=
  shadow 0x1cbc9a68785614132301 true false 0x165614132301 0x9a78 0x8c685b true [8]
    h.p32 (by decide +kernel)

theorem end5157 (h : Pending) : Excludes 13 6 29 0x14bc6a8a9a784656341201 :=
  shadow 0x14bc6a8a9a784656341201 true false 0x144656341201 0x9a78 0xac9b7b true []
    h.p22 (by decide +kernel)

theorem end5158 (h : Pending) : Excludes 13 6 29 0x1cbc9a3868785614132301 :=
  shadow 0x1cbc9a3868785614132301 true false 0x165614132301 0x9a78 0x8c685b true []
    h.p32 (by decide +kernel)

theorem end5159 : Excludes 13 6 29 0x23bc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23bc9a3868785614132301 0xbc9a3868785614132301 0 (0x23,21,21,false,[]) (by decide +kernel)

theorem end5161 (h : Pending) : Excludes 13 6 29 0x1bab8915576745132301 :=
  shadow 0x1bab8915576745132301 true false 0x17671335452301 0x89 0xbc7c6a5c4a3c2a0a true [3]
    h.p41 (by decide +kernel)

theorem end5162 (h : Pending) : Excludes 13 6 29 0x1bab893715576745132301 :=
  shadow 0x1bab893715576745132301 true false 0x17671335452301 0x89 0xbc7c6a4a352a0a true []
    h.p41 (by decide +kernel)

theorem end5163 (h : Pending) : Excludes 13 6 29 0x168cacbc9a68785614132301 :=
  shadow 0x168cacbc9a68785614132301 true false 0x165614132301 0x8a9a78 0x9b8a7b5b true []
    h.p32 (by decide +kernel)

theorem end5164 (h : Pending) : Excludes 13 6 29 0x16acbc9a68785614132301 :=
  shadow 0x16acbc9a68785614132301 true false 0x165614132301 0x8a9a78 0xac9b8c7b5b true [8]
    h.p32 (by decide +kernel)

theorem end5165 (h : Pending) : Excludes 13 6 29 0x1aacbc9a3868785614132301 :=
  shadow 0x1aacbc9a3868785614132301 true false 0x165614132301 0x3a8a9a78 0x9b8a796857 true [12]
    h.p32 (by decide +kernel)

theorem end5166 (h : Pending) : Excludes 13 6 29 0x16acbc9a3868785614132301 :=
  shadow 0x16acbc9a3868785614132301 true false 0x165614132301 0x8a9a78 0xac9b8c7b5b true []
    h.p32 (by decide +kernel)

theorem end5167 (h : Pending) : Excludes 13 6 29 0x163cacbc9a3868785614132301 :=
  shadow 0x163cacbc9a3868785614132301 true false 0x165614132301 0x3a8a9a78 0xac9b8c7b5b true []
    h.p32 (by decide +kernel)

theorem end5168 : Excludes 13 6 29 0x48c6aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x48c6aacbc9a68785614132301 0x8c6aacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end5169 (h : Pending) : Excludes 13 6 29 0xcbc9a3868785614132301 :=
  shadow 0xcbc9a3868785614132301 true false 0x9a785624130201 0x68 0x8c48382b true []
    h.p51 (by decide +kernel)

theorem end5170 (h : Pending) : Excludes 13 6 29 0xcbc9a68785614132301 :=
  shadow 0xcbc9a68785614132301 true false 0x9a785624130201 0x68 0x4c3c2b true [3]
    h.p51 (by decide +kernel)

theorem end5171 (h : Pending) : Excludes 13 6 29 0x6acbc9a68785614132301 :=
  shadow 0x6acbc9a68785614132301 true false 0x144656341201 0x8a9a78 0xbcab9c8b7c6b5c4b3c2b01 true [3]
    h.p22 (by decide +kernel)

theorem end5172 (h : Pending) : Excludes 13 6 29 0xaacbc9a3868785614132301 :=
  shadow 0xaacbc9a3868785614132301 true false 0x144656341201 0x8a9a78 0xab9a8c7968574b3a2b01 true []
    h.p22 (by decide +kernel)

theorem end5173 (h : Pending) : Excludes 13 6 29 0x268cacbc9a68785614132301 :=
  shadow 0x268cacbc9a68785614132301 false false 0x37576745132301 0x9b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end5174 (h : Pending) : Excludes 13 6 29 0x1cab597989671545132301 :=
  shadow 0x1cab597989671545132301 true false 0x161335452301 0x9a78 0xbcac9c786b352402 true []
    h.p19 (by decide +kernel)

theorem end5175 (h : Pending) : Excludes 13 6 29 0x45c5b9bab8915576745132301 :=
  shadow 0x45c5b9bab8915576745132301 false true 0x201 0x4b4a8a9a7824465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5176 (h : Pending) : Excludes 13 6 29 0x3cbc4a8a9a78144656340201 :=
  shadow 0x3cbc4a8a9a78144656340201 false true 0x32301 0x2a8a9a78622545 0x6b5b4b2b160c false [0]
    h.p1 (by decide +kernel)

theorem end5178 (h : Pending) : Excludes 13 6 29 0x3c9bab8925576745022301 :=
  shadow 0x3c9bab8925576745022301 false false 0xab89670335452301 0x79 0xbcac9a8c7a6c5a4c3a2c0c false [0]
    h.p65 (by decide +kernel)

theorem end5179 (h : Pending) : Excludes 13 6 29 0x365c5b9bab8925576745022301 :=
  shadow 0x365c5b9bab8925576745022301 false true 0x32301 0x5a59798967155245 0xac9b8c7b6c2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end5180 (h : Pending) : Excludes 13 6 29 0x355c5b9bab8925576745022301 :=
  shadow 0x355c5b9bab8925576745022301 false false 0xaab79896735452301 0x39a3 0x9b8a7b6a5b4a3c2a false [3]
    h.p78 (by decide +kernel)

theorem end5181 : Excludes 13 6 29 0x125c5b9bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x125c5b9bab8925576745022301 0x5c5b9bab8925576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end5182 (h : Pending) : Excludes 13 6 29 0x2bbc4a8a9a78144656340201 :=
  shadow 0x2bbc4a8a9a78144656340201 true false 0x13340201 0x6a8a9a782656 0x6c463b12 true [6]
    h.p3 (by decide +kernel)

theorem end5183 (h : Pending) : Excludes 13 6 29 0x3c5b9bab8925576745022301 :=
  shadow 0x3c5b9bab8925576745022301 false false 0xab89670335452301 0x3979 0xbcac9a8c7a6c5a4c3a2c0c false [0]
    h.p65 (by decide +kernel)

theorem end5185 (h : Pending) : Excludes 13 6 29 0x9c9bab89576745130201 :=
  shadow 0x9c9bab89576745130201 true false 0x98784656341201 0xa 0xbc8b7a6a5a4a3a2a true [11]
    h.p50 (by decide +kernel)

theorem end5186 (h : Pending) : Excludes 13 6 29 0xabbc9a3868785614132301 :=
  shadow 0xabbc9a3868785614132301 false false 0x37576745132301 0x9a18 0xbcac78685848 false [10]
    h.p53 (by decide +kernel)

theorem end5187 (h : Pending) : Excludes 13 6 29 0x1cab397989671545132301 :=
  shadow 0x1cab397989671545132301 true false 0x161335452301 0x9a78 0xbcac9c786b352402 true []
    h.p19 (by decide +kernel)

theorem end5188 (h : Pending) : Excludes 13 6 29 0xacbc9a78161545132301 :=
  shadow 0xacbc9a78161545132301 true false 0x161335452301 0x9a78 0x9b352402 true [12]
    h.p19 (by decide +kernel)

theorem end5189 (h : Pending) : Excludes 13 6 29 0x4bbc4a8a9a78144656340201 :=
  shadow 0x4bbc4a8a9a78144656340201 false false 0x201 0x4a8a9a7814465634 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end5190 (h : Pending) : Excludes 13 6 29 0x17ab7989671545132301 :=
  shadow 0x17ab7989671545132301 true false 0x17671335452301 0x89 0xbc9c8a6a352402 true [9]
    h.p41 (by decide +kernel)

theorem end5191 (h : Pending) : Excludes 13 6 29 0x17ab397989671545132301 :=
  shadow 0x17ab397989671545132301 true false 0x17671335452301 0x89 0xbc9c8a6a352402 true []
    h.p41 (by decide +kernel)

theorem end5192 (h : Pending) : Excludes 13 6 29 0x1c3b9bab8915576745132301 :=
  shadow 0x1c3b9bab8915576745132301 true false 0x161335452301 0x8a9a78 0xbc9a8a7a6b5a4b3a2b0b true []
    h.p19 (by decide +kernel)

theorem end5193 (h : Pending) : Excludes 13 6 29 0x1c9bab8915576745132301 :=
  shadow 0x1c9bab8915576745132301 true false 0x161335452301 0x8a9a78 0xbcac9c8c7c6b5c4b3c2b0b true [3]
    h.p19 (by decide +kernel)

theorem end5194 (h : Pending) : Excludes 13 6 29 0x1c9bab893715576745132301 :=
  shadow 0x1c9bab893715576745132301 true false 0x161335452301 0x8a9a78 0xbcac9c8c7c6b4b352b0b true []
    h.p19 (by decide +kernel)

theorem end5195 (h : Pending) : Excludes 13 6 29 0x4c5c5b9bab8925576745022301 :=
  shadow 0x4c5c5b9bab8925576745022301 true false 0x9bab89576745022301 0x5b25 0 true [12]
    h.p108 (by decide +kernel)

theorem end5198 (h : Pending) : Excludes 13 6 29 0x1c5b9bab8915576745132301 :=
  shadow 0x1c5b9bab8915576745132301 true false 0x161335452301 0x3a8a9a78 0xbcac9c8c7c6b5c4b3c2b0b true [3]
    h.p19 (by decide +kernel)

theorem end5199 (h : Pending) : Excludes 13 6 29 0x1c5b9bab893715576745132301 :=
  shadow 0x1c5b9bab893715576745132301 true false 0x161335452301 0x3a8a9a78 0xbcac9c8c7c6b4b352b0b true []
    h.p19 (by decide +kernel)

theorem end5200 (h : Pending) : Excludes 13 6 29 0x1c3b9bab893715576745132301 :=
  shadow 0x1c3b9bab893715576745132301 true false 0x161335452301 0x5a8a9a78 0xbcac9c8c7c6b4b352b0b true []
    h.p19 (by decide +kernel)

theorem end5201 (h : Pending) : Excludes 13 6 29 0x17ab597989671545132301 :=
  shadow 0x17ab597989671545132301 true false 0x17671335452301 0x89 0xbc9c8a6a352402 true []
    h.p41 (by decide +kernel)

theorem end5202 (h : Pending) : Excludes 13 6 29 0x47ab597989671545132301 :=
  shadow 0x47ab597989671545132301 true false 0x16376735452301 0x89 0xbc9c8a7a6a574535241302 true []
    h.p49 (by decide +kernel)

theorem end5203 (h : Pending) : Excludes 13 6 29 0x199bab8915576745132301 :=
  shadow 0x199bab8915576745132301 true false 0x177989671335452301 0 0xbc9c8a7c6a5c4a3c2a0a true [3]
    h.p81 (by decide +kernel)

theorem end5204 (h : Pending) : Excludes 13 6 29 0x193b9bab8915576745132301 :=
  shadow 0x193b9bab8915576745132301 true false 0x177989671335452301 0 0xbc8a796a594a392a0a true []
    h.p81 (by decide +kernel)

theorem end5205 (h : Pending) : Excludes 13 6 29 0x193b9bab893715576745132301 :=
  shadow 0x193b9bab893715576745132301 true false 0x177989671335452301 0x59 0xbc9c8a7c6a4a352a0a true []
    h.p81 (by decide +kernel)

theorem end5206 (h : Pending) : Excludes 13 6 29 0x8c5b9bab8925576745022301 :=
  shadow 0x8c5b9bab8925576745022301 false false 0x201 0x6a1a9a3668785634 0xab9b8c7867564534231b0c false [0]
    h.p0 (by decide +kernel)

theorem end5207 (h : Pending) : Excludes 13 6 29 0x7c6c6b9bab8946672445022301 :=
  shadow 0x7c6c6b9bab8946672445022301 true false 0x9bab8946672445022301 0x6b 0 true [12]
    h.p128 (by decide +kernel)

theorem end5208 (h : Pending) : Excludes 13 6 29 0x3a5c5b9bab8925576745022301 :=
  shadow 0x3a5c5b9bab8925576745022301 false true 0x32301 0x5a52928915576745 0xac2b1b0c false [0]
    h.p1 (by decide +kernel)

theorem end5209 (h : Pending) : Excludes 13 6 29 0x8c5c5b9bab8925576745022301 :=
  shadow 0x8c5c5b9bab8925576745022301 true false 0x9bab89576745022301 0x5b25 0 true [12]
    h.p108 (by decide +kernel)

theorem end5210 (h : Pending) : Excludes 13 6 29 0x4c5b9bab8925576745022301 :=
  shadow 0x4c5b9bab8925576745022301 false false 0x201 0x1a8a9a7831165634 0xab9b8b7b6b5b4c34231b0c false [0]
    h.p0 (by decide +kernel)

theorem end5211 (h : Pending) : Excludes 13 6 29 0x1c6c6b9bab8946672445022301 :=
  shadow 0x1c6c6b9bab8946672445022301 true false 0x9bab8946672445022301 0x6b 0 true [12]
    h.p128 (by decide +kernel)

theorem end5212 (h : Pending) : Excludes 13 6 29 0x1c6c6b9bab8926466745022301 :=
  shadow 0x1c6c6b9bab8926466745022301 true false 0x9bab89466745022301 0x6b26 0 true [12]
    h.p103 (by decide +kernel)

theorem end5213 (h : Pending) : Excludes 13 6 29 0x5c6c6b9bab8946672445022301 :=
  shadow 0x5c6c6b9bab8946672445022301 true false 0x9bab8946672445022301 0x6b 0 true [12]
    h.p128 (by decide +kernel)

theorem end5214 (h : Pending) : Excludes 13 6 29 0x358c6b6a8a9a78462445022301 :=
  shadow 0x358c6b6a8a9a78462445022301 true false 0x13340201 0x7b5a5979896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end5217 (h : Pending) : Excludes 13 6 29 0x358c3a6aacbc9a68785614132301 :=
  shadow 0x358c3a6aacbc9a68785614132301 false true 0x201 0xb69299bab8947465634 0xbcac9c8c56473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end5218 (h : Pending) : Excludes 13 6 29 0x9c5b9bab8925576745022301 :=
  shadow 0x9c5b9bab8925576745022301 false false 0x699a68785641132301 0x93 0xbcac8c786759453a261b0c false [0]
    h.p82 (by decide +kernel)

theorem end5219 : Excludes 13 6 29 0x38bc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x38bc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x38,23,23,true,[12]) (by decide +kernel)

theorem end5221 (h : Pending) : Excludes 13 6 29 0x253a6aacbc9a68785614132301 :=
  shadow 0x253a6aacbc9a68785614132301 false true 0x32301 0x9599bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5222 (h : Pending) : Excludes 13 6 29 0x9cbc8a9a78144656340201 :=
  shadow 0x9cbc8a9a78144656340201 false false 0x201 0xab897814465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end5223 (h : Pending) : Excludes 13 6 29 0x9cbc4a8a9a78144656340201 :=
  shadow 0x9cbc4a8a9a78144656340201 true false 0x6989671335452301 0xa 0xac9a8b7b6a5a4a3a2a true []
    h.p64 (by decide +kernel)

theorem end5224 (h : Pending) : Excludes 13 6 29 0x1bacbc9a48784656340201 :=
  shadow 0x1bacbc9a48784656340201 true false 0x13340201 0xa49a687856 0x6c463b true [6]
    h.p3 (by decide +kernel)

theorem end5225 (h : Pending) : Excludes 13 6 29 0xac5b9bab8915576745132301 :=
  shadow 0xac5b9bab8915576745132301 true false 0x488a9a784656340201 0 0xbc9a8b7a69584736251403 true []
    h.p84 (by decide +kernel)

theorem end5226 (h : Pending) : Excludes 13 6 29 0x466aacbc9a68785614132301 :=
  shadow 0x466aacbc9a68785614132301 true false 0x9bab89576745132301 0x59 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end5228 (h : Pending) : Excludes 13 6 29 0x466aacbc9a3868785614132301 :=
  shadow 0x466aacbc9a3868785614132301 true false 0x9bab89576745132301 0x5937 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end5229 (h : Pending) : Excludes 13 6 29 0x6acbc9a3868785614132301 :=
  shadow 0x6acbc9a3868785614132301 true false 0x144656341201 0x8a9a78 0xac9b8c7b6b564b362b01 true []
    h.p22 (by decide +kernel)

theorem end5230 (h : Pending) : Excludes 13 6 29 0x1bbc8a9a784656340201 :=
  shadow 0x1bbc8a9a784656340201 true false 0x13340201 0x8a9a7856 0x6c463b true [6]
    h.p3 (by decide +kernel)

theorem end5231 : Excludes 13 6 29 0x895b9bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x895b9bab8915576745132301 0x5b9bab8915576745132301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end5232 : Excludes 13 6 29 0x895b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x895b9bab893715576745132301 0x5b9bab893715576745132301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end5233 (h : Pending) : Excludes 13 6 29 0x2c9bab89576745022301 :=
  shadow 0x2c9bab89576745022301 false false 0x201 0x8a9a78465634 0xab9b8b7b6b5b4b3b2c1b0c false [0]
    h.p0 (by decide +kernel)

theorem end5234 (h : Pending) : Excludes 13 6 29 0xbbc8a9a784656341201 :=
  shadow 0xbbc8a9a784656341201 false true 0x201 0x8a9a78465634 0xbc2c120c false [0]
    h.p0 (by decide +kernel)

theorem end5235 (h : Pending) : Excludes 13 6 29 0xbbc6a8a9a784656341201 :=
  shadow 0xbbc6a8a9a784656341201 false true 0x201 0x6a8a9a78465634 0xbc2c120c false [0]
    h.p0 (by decide +kernel)

theorem end5237 (h : Pending) : Excludes 13 6 29 0xacab8937576745132301 :=
  shadow 0xacab8937576745132301 false false 0x37576745132301 0x89 0xbcac false [10]
    h.p53 (by decide +kernel)

theorem end5239 (h : Pending) : Excludes 13 6 29 0x1aab8937576745132301 :=
  shadow 0x1aab8937576745132301 false false 0x37576745132301 0x89 0xbcac1c false [1]
    h.p53 (by decide +kernel)

theorem end5240 (h : Pending) : Excludes 13 6 29 0x468c6aacbc9a68785614132301 :=
  shadow 0x468c6aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b59 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end5241 (h : Pending) : Excludes 13 6 29 0x3b6aacbc9a3868785614132301 :=
  shadow 0x3b6aacbc9a3868785614132301 false false 0x37576745132301 0x5aab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end5242 (h : Pending) : Excludes 13 6 29 0x496aacbc9a3868785614132301 :=
  shadow 0x496aacbc9a3868785614132301 true false 0x9bab89576745132301 0x5937 0xbcac9c78685848 true [9]
    h.p109 (by decide +kernel)

theorem end5243 (h : Pending) : Excludes 13 6 29 0x269bab8915576745022301 :=
  shadow 0x269bab8915576745022301 false true 0x201 0x8a9a7842355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5244 (h : Pending) : Excludes 13 6 29 0xbab7989671445132301 :=
  shadow 0xbab7989671445132301 false true 0x32301 0x7989672545 0xbcac5a35241c03 false [1]
    h.p1 (by decide +kernel)

theorem end5245 (h : Pending) : Excludes 13 6 29 0x376c6b9bab8946672445022301 :=
  shadow 0x376c6b9bab8946672445022301 true false 0x13340201 0x5b5a8a9a783556 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end5246 (h : Pending) : Excludes 13 6 29 0x356c6b9bab8926466745022301 :=
  shadow 0x356c6b9bab8926466745022301 false true 0x201 0x5b5a8a9a7835155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end5247 (h : Pending) : Excludes 13 6 29 0x576c6b9bab8946672445022301 :=
  shadow 0x576c6b9bab8946672445022301 false true 0x201 0x1b1a8a9a7851355634 0xbcac9c8c7c6c5c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5249 : Excludes 13 6 29 0x9a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a3cacbc9a3868785614132301 0x3cacbc9a3868785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end5250 (h : Pending) : Excludes 13 6 29 0x695c5b9bab893715576745132301 :=
  shadow 0x695c5b9bab893715576745132301 false true 0x201 0x2b2a8a9a786042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5251 (h : Pending) : Excludes 13 6 29 0x45bc4a8a9a78144656340201 :=
  shadow 0x45bc4a8a9a78144656340201 false false 0x201 0xab49798967144534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end5252 (h : Pending) : Excludes 13 6 29 0x3cbc8a9a78144656340201 :=
  shadow 0x3cbc8a9a78144656340201 false true 0x32301 0x8a9a78622545 0x6b5b4b2b160c false [0]
    h.p1 (by decide +kernel)

theorem end5253 (h : Pending) : Excludes 13 6 29 0x139bab89474656340201 :=
  shadow 0x139bab89474656340201 true false 0x13340201 0x79896745 0xbcac9a8c7a6c5a true [6]
    h.p3 (by decide +kernel)

theorem end5254 (h : Pending) : Excludes 13 6 29 0x2aab89576745130201 :=
  shadow 0x2aab89576745130201 false true 0x32301 0x89576745 0xbcac2c03 false [2]
    h.p1 (by decide +kernel)

theorem end5255 (h : Pending) : Excludes 13 6 29 0xcab397989671545132301 :=
  shadow 0xcab397989671545132301 false true 0x201 0x9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5256 (h : Pending) : Excludes 13 6 29 0xcab597989671545132301 :=
  shadow 0xcab597989671545132301 false true 0x201 0x9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5257 (h : Pending) : Excludes 13 6 29 0xcab7989671545132301 :=
  shadow 0xcab7989671545132301 false true 0x201 0x9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5258 (h : Pending) : Excludes 13 6 29 0x139bab8915576745022301 :=
  shadow 0x139bab8915576745022301 true false 0x17671335452301 0x8906 0xbc8a57463726 true [11]
    h.p41 (by decide +kernel)

theorem end5259 : Excludes 13 6 29 0x129bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x129bab8925576745022301 0x9bab8925576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end5260 : Excludes 13 6 29 0x125b9bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x125b9bab8925576745022301 0x5b9bab8925576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end5261 (h : Pending) : Excludes 13 6 29 0x698cacbc9a68785614132301 :=
  shadow 0x698cacbc9a68785614132301 false true 0x201 0xb09bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end5262 (h : Pending) : Excludes 13 6 29 0x93b9bab8915576745132301 :=
  shadow 0x93b9bab8915576745132301 false true 0x201 0xa8a9a7824465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5263 (h : Pending) : Excludes 13 6 29 0x63b9bab8915576745132301 :=
  shadow 0x63b9bab8915576745132301 false false 0x37576745132301 0x199a89 0xbcac7a6c59480c false [0]
    h.p53 (by decide +kernel)

theorem end5264 (h : Pending) : Excludes 13 6 29 0x49bab8915576745132301 :=
  shadow 0x49bab8915576745132301 false true 0x201 0x8a9a7824465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5265 : Excludes 13 6 29 0x9a8cacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9a8cacbc9a68785614132301 0x8cacbc9a68785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end5266 : Excludes 13 6 29 0x9aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x9aacbc9a68785614132301 0xacbc9a68785614132301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end5267 : Excludes 13 6 29 0x56acbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x56acbc9a3868785614132301 0xacbc9a3868785614132301 0 (0x56,23,23,false,[]) (by decide +kernel)

theorem end5268 : Excludes 13 6 29 0x9aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9aacbc9a3868785614132301 0xacbc9a3868785614132301 0 (0x9a,27,27,true,[12]) (by decide +kernel)

theorem end5269 (h : Pending) : Excludes 13 6 29 0x2b9a68785614132301 :=
  shadow 0x2b9a68785614132301 false true 0x32301 0x89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5270 (h : Pending) : Excludes 13 6 29 0x2b9a3868785614132301 :=
  shadow 0x2b9a3868785614132301 false true 0x32301 0x8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5271 (h : Pending) : Excludes 13 6 29 0x3b8a9a78462445022301 :=
  shadow 0x3b8a9a78462445022301 true false 0x2445131201 0x798967 0xbc9a8a7a6a4a3a1301 true [11]
    h.p16 (by decide +kernel)

theorem end5272 (h : Pending) : Excludes 13 6 29 0x9aab89576745130201 :=
  shadow 0x9aab89576745130201 false false 0x201 0x8957674513 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end5273 (h : Pending) : Excludes 13 6 29 0x3ab79896745341201 :=
  shadow 0x3ab79896745341201 false true 0x201 0x9a68785634 0xbcac9c8c7c6c5c24130c false [0]
    h.p0 (by decide +kernel)

theorem end5276 (h : Pending) : Excludes 13 6 29 0x4aab7989671445132301 :=
  shadow 0x4aab7989671445132301 true false 0x2445131201 0x798967 0xbc5c4a3c2a0a true [3]
    h.p16 (by decide +kernel)

theorem end5277 (h : Pending) : Excludes 13 6 29 0x1c8a9a78144656340201 :=
  shadow 0x1c8a9a78144656340201 true false 0x161335452301 0x8907 0xac897a6757473727 true [10]
    h.p19 (by decide +kernel)

theorem end5278 (h : Pending) : Excludes 13 6 29 0x3b6a8a9a78462445022301 :=
  shadow 0x3b6a8a9a78462445022301 true false 0x2445131201 0x49798967 0xbc9a8a7a6a4a3a1301 true [11]
    h.p16 (by decide +kernel)

theorem end5279 (h : Pending) : Excludes 13 6 29 0x3c6b6a8a9a78462445022301 :=
  shadow 0x3c6b6a8a9a78462445022301 false false 0xab944868785624022301 0 0xbc9a897a695a4c3a2c0c false [0]
    h.p116 (by decide +kernel)

theorem end5280 : Excludes 13 6 29 0x146b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x146b6a8a9a78462445022301 0x6b6a8a9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end5283 (h : Pending) : Excludes 13 6 29 0x188a9a78144656340201 :=
  shadow 0x188a9a78144656340201 true false 0x17671335452301 8 0xbcac89796858483828 true [10]
    h.p41 (by decide +kernel)

theorem end5284 (h : Pending) : Excludes 13 6 29 0x7ab397989671545132301 :=
  shadow 0x7ab397989671545132301 false true 0x201 0x9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5285 (h : Pending) : Excludes 13 6 29 0x7ab597989671545132301 :=
  shadow 0x7ab597989671545132301 false true 0x201 0x9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5286 (h : Pending) : Excludes 13 6 29 0x9bab89671514132301 :=
  shadow 0x9bab89671514132301 true false 0x5114132301 0x8967 0xbc8a15 true [11]
    h.p15 (by decide +kernel)

theorem end5287 (h : Pending) : Excludes 13 6 29 0x1c9a3868785614132301 :=
  shadow 0x1c9a3868785614132301 true false 0x5114132301 0x8967 0xac9c8c675a15 true []
    h.p15 (by decide +kernel)

theorem end5288 (h : Pending) : Excludes 13 6 29 0x4aab597989671545132301 :=
  shadow 0x4aab597989671545132301 false false 0x597989671545132301 0 0xbcac4c false [4]
    h.p85 (by decide +kernel)

theorem end5289 (h : Pending) : Excludes 13 6 29 0x5c8a9a78462445022301 :=
  shadow 0x5c8a9a78462445022301 false true 0x201 0x798967153134 0x9a8a7a6a5a4a34231a0c false [0]
    h.p0 (by decide +kernel)

theorem end5291 (h : Pending) : Excludes 13 6 29 0x7b9bab8925576745022301 :=
  shadow 0x7b9bab8925576745022301 false false 0x37576745132301 0x8189 0xbcac9a8c79685a4c39281a0c false [0]
    h.p53 (by decide +kernel)

theorem end5292 (h : Pending) : Excludes 13 6 29 0x5c6a8a9a78462445022301 :=
  shadow 0x5c6a8a9a78462445022301 false true 0x201 0x59798967153134 0x9a8a7a6a5a4a34231a0c false [0]
    h.p0 (by decide +kernel)

theorem end5293 (h : Pending) : Excludes 13 6 29 0x6cbc6a8a9a78462445022301 :=
  shadow 0x6cbc6a8a9a78462445022301 false false 0x4a9a4868785624022301 0 0xac9b8c7b6c5b4c3b2c1b0c false [0]
    h.p120 (by decide +kernel)

theorem end5294 (h : Pending) : Excludes 13 6 29 0x5c6b6a8a9a78462445022301 :=
  shadow 0x5c6b6a8a9a78462445022301 false false 0xab944868785624022301 0 0xbc9a897a695a4c2c false [2]
    h.p116 (by decide +kernel)

theorem end5298 (h : Pending) : Excludes 13 6 29 0x9b9a68785624130201 :=
  shadow 0x9b9a68785624130201 false true 0x32301 0x68785624 0xbcac9c03 false [9]
    h.p1 (by decide +kernel)

theorem end5300 (h : Pending) : Excludes 13 6 29 0x9b9a3868785614132301 :=
  shadow 0x9b9a3868785614132301 false false 0x37576745132301 0x18 0xbcac9c78685848 false [9]
    h.p53 (by decide +kernel)

theorem end5301 (h : Pending) : Excludes 13 6 29 0xacab597989671545132301 :=
  shadow 0xacab597989671545132301 false false 0x597989671545132301 0 0xbcac false [10]
    h.p85 (by decide +kernel)

theorem end5302 (h : Pending) : Excludes 13 6 29 0x184a8a9a78144656340201 :=
  shadow 0x184a8a9a78144656340201 true false 0x17671335452301 8 0xbcac89796858483828 true []
    h.p41 (by decide +kernel)

theorem end5303 (h : Pending) : Excludes 13 6 29 0x169a68785614132301 :=
  shadow 0x169a68785614132301 true false 0x165614132301 0x78 0xbcac8c7959 true [8]
    h.p32 (by decide +kernel)

theorem end5304 (h : Pending) : Excludes 13 6 29 0x169a3868785614132301 :=
  shadow 0x169a3868785614132301 true false 0x165614132301 0x78 0xbcac8c7959 true []
    h.p32 (by decide +kernel)

theorem end5305 (h : Pending) : Excludes 13 6 29 0x4ab597989671545132301 :=
  shadow 0x4ab597989671545132301 false true 0x201 0x9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5306 (h : Pending) : Excludes 13 6 29 0x1c4a8a9a78144656340201 :=
  shadow 0x1c4a8a9a78144656340201 true false 0x161335452301 0x8907 0xac897a6757473727 true []
    h.p19 (by decide +kernel)

theorem end5307 (h : Pending) : Excludes 13 6 29 0x1c5c5b9bab8925576745022301 :=
  shadow 0x1c5c5b9bab8925576745022301 true false 0x9bab89576745022301 0x5b25 0 true [12]
    h.p108 (by decide +kernel)

theorem end5308 : Excludes 13 6 29 0x39bc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x39bc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x39,23,23,true,[12]) (by decide +kernel)

theorem end5309 : Excludes 13 6 29 0x191cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x191cbc8c6b6a8a9a78462445022301 0x1cbc8c6b6a8a9a78462445022301 0 (0x19,23,23,false,[]) (by decide +kernel)

theorem end5310 : Excludes 13 6 29 0x59bc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x59bc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x59,23,23,true,[12]) (by decide +kernel)

theorem end5311 : Excludes 13 6 29 0x595cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x595cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x59,23,23,false,[]) (by decide +kernel)

theorem end5312 : Excludes 13 6 29 0x391cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x391cbc8c6b6a8a9a78462445022301 0x1cbc8c6b6a8a9a78462445022301 0 (0x39,23,23,false,[]) (by decide +kernel)

theorem end5313 : Excludes 13 6 29 0x591cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x591cbc8c6b6a8a9a78462445022301 0x1cbc8c6b6a8a9a78462445022301 0 (0x59,23,23,false,[]) (by decide +kernel)

theorem end5314 (h : Pending) : Excludes 13 6 29 0x396b9bab8946672445022301 :=
  shadow 0x396b9bab8946672445022301 false false 0x7a7989672445022301 0x49 0xbcac9a8c6c574c372c0c false [0]
    h.p88 (by decide +kernel)

theorem end5315 (h : Pending) : Excludes 13 6 29 0x596b9bab8946672445022301 :=
  shadow 0x596b9bab8946672445022301 false false 0x7a7989672445022301 0x49 0xbcac9a8c6c574c2c false [2]
    h.p88 (by decide +kernel)

theorem end5316 (h : Pending) : Excludes 13 6 29 0x796b9bab8946672445022301 :=
  shadow 0x796b9bab8946672445022301 false false 0x7a7989672445022301 0x49 0xbcac9a8c6c4c false [4]
    h.p88 (by decide +kernel)

theorem end5317 (h : Pending) : Excludes 13 6 29 0x6cbc8a9a78462445022301 :=
  shadow 0x6cbc8a9a78462445022301 false true 0x66335452301 0x8a9a78 0x4535251b0c false [0]
    h.p24 (by decide +kernel)

theorem end5318 : Excludes 13 6 29 0x376aacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x376aacbc9a3868785614132301 0x6aacbc9a3868785614132301 0 (0x37,16,16,false,[]) (by decide +kernel)

theorem end5319 (h : Pending) : Excludes 13 6 29 0x695b9bab8925576745022301 :=
  shadow 0x695b9bab8925576745022301 false true 0x201 0x2a8a9a7852355634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5320 (h : Pending) : Excludes 13 6 29 0x3a9bab8925576745022301 :=
  shadow 0x3a9bab8925576745022301 false true 0x32301 0x928915576745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end5321 (h : Pending) : Excludes 13 6 29 0x585b9bab8925576745022301 :=
  shadow 0x585b9bab8925576745022301 false true 0x201 0x80588a9a78355634 0xbc9c7a695c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end5322 (h : Pending) : Excludes 13 6 29 0x456aacbc9a68785614132301 :=
  shadow 0x456aacbc9a68785614132301 true false 0x9bab89576745132301 0x59 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end5323 (h : Pending) : Excludes 13 6 29 0x456aacbc9a3868785614132301 :=
  shadow 0x456aacbc9a3868785614132301 true false 0x9bab89576745132301 0x5937 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end5324 (h : Pending) : Excludes 13 6 29 0x19bc8a9a784656340201 :=
  shadow 0x19bc8a9a784656340201 true false 0x13340201 0x9a847856 0xac9b6c463b true [6]
    h.p3 (by decide +kernel)

theorem end5325 (h : Pending) : Excludes 13 6 29 0x56ab7989671445132301 :=
  shadow 0x56ab7989671445132301 true false 0x144656341201 0x9a78 0xbcac9c7856362503 true [9]
    h.p22 (by decide +kernel)

theorem end5326 (h : Pending) : Excludes 13 6 29 0x25ab7989671445132301 :=
  shadow 0x25ab7989671445132301 true false 0x9a785624130201 0x68 0xbcac9c8c7c6c5c4c3c01 true [3]
    h.p51 (by decide +kernel)

theorem end5327 (h : Pending) : Excludes 13 6 29 0x2bab8915576745132301 :=
  shadow 0x2bab8915576745132301 true false 0x16376735452301 0x89 0xbc6c574c3c23130a true [3]
    h.p49 (by decide +kernel)

theorem end5328 (h : Pending) : Excludes 13 6 29 0x3cbc8a9a78462445022301 :=
  shadow 0x3cbc8a9a78462445022301 true false 0x2445131201 0xab798967 0xab9b8b7b6b4b3b1301 true [12]
    h.p16 (by decide +kernel)

theorem end5329 (h : Pending) : Excludes 13 6 29 0x3cbc6a8a9a78462445022301 :=
  shadow 0x3cbc6a8a9a78462445022301 true false 0x2445131201 0xab49798967 0xab9b8b7b6b4b3b1301 true [12]
    h.p16 (by decide +kernel)

theorem end5330 : Excludes 13 6 29 0x149bab8947672445022301 :=
  early ThreeLayers.validThirteen 0x149bab8947672445022301 0x9bab8947672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end5331 (h : Pending) : Excludes 13 6 29 0x1c9bab8947672445022301 :=
  shadow 0x1c9bab8947672445022301 false true 0xab89670335452301 0x68 0xbcab9b8c7c6b4535251b0c false [0]
    h.p65 (by decide +kernel)

theorem end5332 (h : Pending) : Excludes 13 6 29 0x458c6aacbc9a68785614132301 :=
  shadow 0x458c6aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b59 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end5333 (h : Pending) : Excludes 13 6 29 0x5cbc8a9a78462445022301 :=
  shadow 0x5cbc8a9a78462445022301 false true 0x201 0x9bab8957355634 0xbcab9a8978675c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5334 (h : Pending) : Excludes 13 6 29 0x5cbc6a8a9a78462445022301 :=
  shadow 0x5cbc6a8a9a78462445022301 false true 0x201 0x7b9bab8957355634 0xbcab9a8978675c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5336 (h : Pending) : Excludes 13 6 29 0x5c9bab8947672445022301 :=
  shadow 0x5c9bab8947672445022301 false true 0xab89670335452301 0x68 0xac9c8b7b6c5b342c1205 false [2]
    h.p65 (by decide +kernel)

theorem end5337 (h : Pending) : Excludes 13 6 29 0x9cbc8a9a784656340201 :=
  shadow 0x9cbc8a9a784656340201 false false 0x201 0xab8978465634 0xbcac9c false [9]
    h.p0 (by decide +kernel)

theorem end5338 (h : Pending) : Excludes 13 6 29 0x6bab7989671445132301 :=
  shadow 0x6bab7989671445132301 false true 0x32301 0x2989576745 0xbcac675a4537261c04 false [1]
    h.p1 (by decide +kernel)

theorem end5339 : Excludes 13 6 29 0x3b8c6b6a8a9a78462445022301 :=
  shadow 0x3b8c6b6a8a9a78462445022301 false false 0xa9494868785624022301 0x6b 0xbcac9a8c7a6c5a4c3a2c0c false [0]
    f117 (by decide +kernel)

theorem end5340 : Excludes 13 6 29 0x5b8c6b6a8a9a78462445022301 :=
  shadow 0x5b8c6b6a8a9a78462445022301 false false 0xa9494868785624022301 0x6b 0xbcac9a8c7a6c5a4c2c false [2]
    f117 (by decide +kernel)

theorem end5341 (h : Pending) : Excludes 13 6 29 0x1a9bab89474656340201 :=
  shadow 0x1a9bab89474656340201 true false 0x13340201 0x94896756 0xbc6c463a true [6]
    h.p3 (by decide +kernel)

theorem end5342 (h : Pending) : Excludes 13 6 29 0x6bab89576745130201 :=
  shadow 0x6bab89576745130201 true false 0x3656341201 0x8907 0xbc7c675a4a3727 true [7]
    h.p10 (by decide +kernel)

theorem end5343 (h : Pending) : Excludes 13 6 29 0x48ab7989671445132301 :=
  shadow 0x48ab7989671445132301 true false 0x2445131201 0x897567 0xbc9c8a5c4a3c2a0a true [3]
    h.p16 (by decide +kernel)

theorem end5344 (h : Pending) : Excludes 13 6 29 0x39ab8925576745022301 :=
  shadow 0x39ab8925576745022301 false true 0x201 0x9a3668785634 0xbcac9c7867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end5345 (h : Pending) : Excludes 13 6 29 0x269a785614132301 :=
  shadow 0x269a785614132301 false true 0x32301 0x896745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5346 (h : Pending) : Excludes 13 6 29 0x389bab8915576745022301 :=
  shadow 0x389bab8915576745022301 true false 0x78671335452301 0x9a06 0xbc9a57463726 true [11]
    h.p46 (by decide +kernel)

theorem end5347 (h : Pending) : Excludes 13 6 29 0x2a9bab8915576745022301 :=
  shadow 0x2a9bab8915576745022301 false false 0x6376735452301 0x9189 0xbcac6c574c3a2c130c false [0]
    h.p48 (by decide +kernel)

theorem end5348 (h : Pending) : Excludes 13 6 29 0x399bab8947672445022301 :=
  shadow 0x399bab8947672445022301 false false 0xa77989672545022301 0 0xbcac9a8c7a6c5a4c3a2c0c false [0]
    h.p93 (by decide +kernel)

theorem end5349 (h : Pending) : Excludes 13 6 29 0x7c8a9a78144656340201 :=
  shadow 0x7c8a9a78144656340201 false false 0x201 0x198974465634 0xac9c8c7c2a170c false [0]
    h.p0 (by decide +kernel)

theorem end5350 (h : Pending) : Excludes 13 6 29 0x599bab8947672445022301 :=
  shadow 0x599bab8947672445022301 false false 0xa77989672545022301 0 0xbcac9a8c7a6c5a4c2c false [2]
    h.p93 (by decide +kernel)

theorem end5351 : Excludes 13 6 29 0x36bc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x36bc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x36,23,23,true,[12]) (by decide +kernel)

theorem end5352 : Excludes 13 6 29 0x34bc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x34bc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x34,23,23,true,[12]) (by decide +kernel)

theorem end5361 (h : Pending) : Excludes 13 6 29 0x6a9a78462445022301 :=
  shadow 0x6a9a78462445022301 false true 0x66335452301 0x78 0xbcac453525190c false [0]
    h.p24 (by decide +kernel)

theorem end5362 (h : Pending) : Excludes 13 6 29 0x379bab8946672445022301 :=
  shadow 0x379bab8946672445022301 true false 0x13340201 0x8a9a783556 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end5363 (h : Pending) : Excludes 13 6 29 0x359bab8926466745022301 :=
  shadow 0x359bab8926466745022301 false true 0x201 0x8a9a7835155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end5364 (h : Pending) : Excludes 13 6 29 0x376b9bab8946672445022301 :=
  shadow 0x376b9bab8946672445022301 true false 0x13340201 0x5a8a9a783556 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end5365 (h : Pending) : Excludes 13 6 29 0x356b9bab8926466745022301 :=
  shadow 0x356b9bab8926466745022301 false true 0x201 0x5a8a9a7835155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end5366 (h : Pending) : Excludes 13 6 29 0x369bab8947672445022301 :=
  shadow 0x369bab8947672445022301 true false 0x13340201 0x8a9a783656 0xbcac9c8c7c6c453512 true [6]
    h.p3 (by decide +kernel)

theorem end5367 (h : Pending) : Excludes 13 6 29 0x579bab8946672445022301 :=
  shadow 0x579bab8946672445022301 false true 0x201 0x8a9a7851355634 0xbcac9c8c7c6c5c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5368 (h : Pending) : Excludes 13 6 29 0x576b9bab8946672445022301 :=
  shadow 0x576b9bab8946672445022301 false true 0x201 0x1a8a9a7851355634 0xbcac9c8c7c6c5c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5369 (h : Pending) : Excludes 13 6 29 0x569bab8947672445022301 :=
  shadow 0x569bab8947672445022301 false true 0x611545132301 0x8a9a78 0xbcac9c8c7c6c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end5370 (h : Pending) : Excludes 13 6 29 0xa7989671445132301 :=
  shadow 0xa7989671445132301 false true 0x201 0x6878562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5371 (h : Pending) : Excludes 13 6 29 0x4bbc8a9a784656341201 :=
  shadow 0x4bbc8a9a784656341201 true false 0x3656341201 0x8a9a78 0xbc6c4b3b true [6]
    h.p10 (by decide +kernel)

theorem end5372 (h : Pending) : Excludes 13 6 29 0x4bbc6a8a9a784656341201 :=
  shadow 0x4bbc6a8a9a784656341201 true false 0x3656341201 0x8a9a78 0xbcac6a4b3b true []
    h.p10 (by decide +kernel)

theorem end5373 (h : Pending) : Excludes 13 6 29 0x565c5b9bab8915576745132301 :=
  shadow 0x565c5b9bab8915576745132301 false false 0x37ab79896735452301 0x7b1b 0x9c79685c4635241302 false [5]
    h.p80 (by decide +kernel)

theorem end5374 (h : Pending) : Excludes 13 6 29 0x565c5b9bab893715576745132301 :=
  shadow 0x565c5b9bab893715576745132301 false false 0x37576745132301 0x5b9bab8915 0x5c false [5]
    h.p53 (by decide +kernel)

theorem end5375 (h : Pending) : Excludes 13 6 29 0x45c5b9bab893715576745132301 :=
  shadow 0x45c5b9bab893715576745132301 false true 0x201 0x4b4a8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5376 (h : Pending) : Excludes 13 6 29 0x3c9bab8915576745022301 :=
  shadow 0x3c9bab8915576745022301 true false 0x78671335452301 0x9a06 0xbc9a8b57463726 true [11]
    h.p46 (by decide +kernel)

theorem end5377 (h : Pending) : Excludes 13 6 29 0xa699a68785614132301 :=
  shadow 0xa699a68785614132301 true false 0x144656341201 0x8978 0xbcac7c685c493c2718 true [3]
    h.p22 (by decide +kernel)

theorem end5378 (h : Pending) : Excludes 13 6 29 0x129a68785624130201 :=
  shadow 0x129a68785624130201 false false 0x201 0x8957674523 0xbcac9c8c7c6c5c4c3c1c false [1]
    h.p0 (by decide +kernel)

theorem end5379 : Excludes 13 6 29 0x4ab7989671445132301 :=
  early ThreeLayers.validThirteen 0x4ab7989671445132301 0xab7989671445132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end5381 (h : Pending) : Excludes 13 6 29 0x4bbc9a68785614132301 :=
  shadow 0x4bbc9a68785614132301 true false 0x231201 0x9a68785614 0xbc4b3c2b120b true [3]
    h.p2 (by decide +kernel)

theorem end5382 (h : Pending) : Excludes 13 6 29 0x4cab397989671545132301 :=
  shadow 0x4cab397989671545132301 false false 0x37576745132301 0x9a18 0xbcac9c8c786c584c false [4]
    h.p53 (by decide +kernel)

theorem end5383 (h : Pending) : Excludes 13 6 29 0x4bbc9a3868785614132301 :=
  shadow 0x4bbc9a3868785614132301 false false 0x37576745132301 0x9a18 0xbc8c7c6c5c4c false [4]
    h.p53 (by decide +kernel)

theorem end5384 (h : Pending) : Excludes 13 6 29 0x3bbc9a3868785614132301 :=
  shadow 0x3bbc9a3868785614132301 false false 0x37576745132301 0x9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end5385 (h : Pending) : Excludes 13 6 29 0x7ab7989671545132301 :=
  shadow 0x7ab7989671545132301 false true 0x201 0x9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5386 (h : Pending) : Excludes 13 6 29 0x57ab7989671445132301 :=
  shadow 0x57ab7989671445132301 true false 0x16376735452301 0x89 0xbc9c8a6a5c463c2a0a true [3]
    h.p49 (by decide +kernel)

theorem end5387 (h : Pending) : Excludes 13 6 29 0x19ab6968785614132301 :=
  shadow 0x19ab6968785614132301 true false 0x16376735452301 0x89 0xbc9c8a7c6c5a463c2a0a true [3]
    h.p49 (by decide +kernel)

theorem end5388 (h : Pending) : Excludes 13 6 29 0x1a9a78044656341201 :=
  shadow 0x1a9a78044656341201 true false 0x144656341201 0x78 0xbcac01 true [10]
    h.p22 (by decide +kernel)

theorem end5389 (h : Pending) : Excludes 13 6 29 0x5a9a78561514132301 :=
  shadow 0x5a9a78561514132301 true false 0x165614132301 0x78 0xbcac true [10]
    h.p32 (by decide +kernel)

theorem end5390 : Excludes 13 6 29 0x13ab693868785614132301 :=
  early ThreeLayers.validThirteen 0x13ab693868785614132301 0xab693868785614132301 0 (0x13,21,21,false,[]) (by decide +kernel)

theorem end5391 (h : Pending) : Excludes 13 6 29 0x47ab397989671545132301 :=
  shadow 0x47ab397989671545132301 false false 0x37576745132301 0x9a18 0xbcac9c8c786c584c false [4]
    h.p53 (by decide +kernel)

theorem end5392 (h : Pending) : Excludes 13 6 29 0x46ab693868785614132301 :=
  shadow 0x46ab693868785614132301 false false 0x37576745132301 0x9a18 0xbcac9c78685c4c false [4]
    h.p53 (by decide +kernel)

theorem end5393 (h : Pending) : Excludes 13 6 29 0x23c3b9bab893715576745132301 :=
  shadow 0x23c3b9bab893715576745132301 false true 0x201 0xb0a8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5394 (h : Pending) : Excludes 13 6 29 0x693c3b9bab893715576745132301 :=
  shadow 0x693c3b9bab893715576745132301 false true 0x201 0x6b6a8a9a786042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5395 (h : Pending) : Excludes 13 6 29 0x369bab8925576745022301 :=
  shadow 0x369bab8925576745022301 false true 0x32301 0x798967155245 0xbcac9a8c7a6c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end5396 (h : Pending) : Excludes 13 6 29 0x369bab8915576745022301 :=
  shadow 0x369bab8915576745022301 false true 0x32301 0x8a9a78655245 0xbcac9c8c7c6c26160c false [0]
    h.p1 (by decide +kernel)

theorem end5397 (h : Pending) : Excludes 13 6 29 0x13acbc9a48784656340201 :=
  shadow 0x13acbc9a48784656340201 true false 0x13340201 0x8a9a784656 0xac9b8c7b6c5b true [6]
    h.p3 (by decide +kernel)

theorem end5398 (h : Pending) : Excludes 13 6 29 0x2bbc8a9a78144656340201 :=
  shadow 0x2bbc8a9a78144656340201 true false 0x13340201 0x8a9a782656 0x6c463b12 true [6]
    h.p3 (by decide +kernel)

theorem end5399 (h : Pending) : Excludes 13 6 29 0x2c9bab8915576745022301 :=
  shadow 0x2c9bab8915576745022301 false false 0x201 0x9bab8974465634 0x675747372c170c false [0]
    h.p0 (by decide +kernel)

theorem end5400 (h : Pending) : Excludes 13 6 29 0x43c3b9bab893715576745132301 :=
  shadow 0x43c3b9bab893715576745132301 false true 0x201 0xb0a8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5401 (h : Pending) : Excludes 13 6 29 0x693b9bab8915576745132301 :=
  shadow 0x693b9bab8915576745132301 false false 0x37576745132301 0x199a89 0xbcac7a6c5948 false [6]
    h.p53 (by decide +kernel)

theorem end5402 (h : Pending) : Excludes 13 6 29 0xac699a68785614132301 :=
  shadow 0xac699a68785614132301 true false 0x144656341201 0x8978 0x7c685c493c27180a true [3]
    h.p22 (by decide +kernel)

theorem end5403 (h : Pending) : Excludes 13 6 29 0x1bab6968785614132301 :=
  shadow 0x1bab6968785614132301 true false 0x165614132301 0x8978 0xbc8c685a true [8]
    h.p32 (by decide +kernel)

theorem end5404 (h : Pending) : Excludes 13 6 29 0x1bab693868785614132301 :=
  shadow 0x1bab693868785614132301 true false 0x165614132301 0x8978 0xbc8c685a true []
    h.p32 (by decide +kernel)

theorem end5405 (h : Pending) : Excludes 13 6 29 0x258cacbc9a68785614132301 :=
  shadow 0x258cacbc9a68785614132301 false false 0x37576745132301 0x9b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end5406 (h : Pending) : Excludes 13 6 29 0x25acbc9a68785614132301 :=
  shadow 0x25acbc9a68785614132301 false true 0x32301 0x9bab89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5407 (h : Pending) : Excludes 13 6 29 0xbacbc9a3868785614132301 :=
  shadow 0xbacbc9a3868785614132301 false false 0x37576745132301 0xab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end5408 (h : Pending) : Excludes 13 6 29 0x9bc8a9a784656341201 :=
  shadow 0x9bc8a9a784656341201 false true 0x201 0xab8978465634 0xbcac9c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end5409 (h : Pending) : Excludes 13 6 29 0x9bc6a8a9a784656341201 :=
  shadow 0x9bc6a8a9a784656341201 false true 0x201 0xab698978465634 0xbcac9c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end5410 (h : Pending) : Excludes 13 6 29 0xac9bab89576745130201 :=
  shadow 0xac9bab89576745130201 false true 0x32301 0x9a89576745 0xbcac03 false [10]
    h.p1 (by decide +kernel)

theorem end5411 (h : Pending) : Excludes 13 6 29 0x2cbc9a784656340201 :=
  shadow 0x2cbc9a784656340201 false true 0x201 0x9a78465634 0x1b0c false [0]
    h.p0 (by decide +kernel)

theorem end5412 (h : Pending) : Excludes 13 6 29 0x6cab8937576745132301 :=
  shadow 0x6cab8937576745132301 false true 0x201 0x9a7860465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5413 (h : Pending) : Excludes 13 6 29 0x57ab89671445132301 :=
  shadow 0x57ab89671445132301 false true 0x201 0x9a78465634 0xbcac9c8c7c6c36251c03 false [1]
    h.p0 (by decide +kernel)

theorem end5414 (h : Pending) : Excludes 13 6 29 0x14ab8937576745132301 :=
  shadow 0x14ab8937576745132301 false true 0x201 0x9a7860465634 0xbcac9c8c7c6c36251c03 false [1]
    h.p0 (by decide +kernel)

theorem end5415 (h : Pending) : Excludes 13 6 29 0x5bab89671514132301 :=
  shadow 0x5bab89671514132301 true false 0x5114132301 0x8967 0xbc15 true [11]
    h.p15 (by decide +kernel)

theorem end5416 (h : Pending) : Excludes 13 6 29 0x69a68785614132301 :=
  shadow 0x69a68785614132301 true false 0x144656341201 0x78 0xbcac9c897c695c493c2901 true [3]
    h.p22 (by decide +kernel)

theorem end5417 (h : Pending) : Excludes 13 6 29 0x69a3868785614132301 :=
  shadow 0x69a3868785614132301 true false 0x144656341201 0x78 0xbcac8c79695649362901 true []
    h.p22 (by decide +kernel)

theorem end5418 : Excludes 13 6 29 0x148a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x148a9a78462445022301 0x8a9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end5419 (h : Pending) : Excludes 13 6 29 0x1c89576745130201 :=
  shadow 0x1c89576745130201 true false 0x13340201 0x7856 0x9c8c7c5649 true [7]
    h.p3 (by decide +kernel)

theorem end5420 (h : Pending) : Excludes 13 6 29 0x3a7989672445022301 :=
  shadow 0x3a7989672445022301 true false 0x13340201 0x687856 0xbcac89796959493912 true [10]
    h.p3 (by decide +kernel)

theorem end5421 : Excludes 13 6 29 0x146a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x146a8a9a78462445022301 0x6a8a9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end5422 (h : Pending) : Excludes 13 6 29 0x5c8a9a78144656340201 :=
  shadow 0x5c8a9a78144656340201 false false 0x201 0x798967544134 0xac9c8c7c6c5c2a150c false [0]
    h.p0 (by decide +kernel)

theorem end5423 : Excludes 13 6 29 0x45ab89576745132301 :=
  early ThreeLayers.validThirteen 0x45ab89576745132301 0xab89576745132301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end5424 : Excludes 13 6 29 0x45ab8937576745132301 :=
  early ThreeLayers.validThirteen 0x45ab8937576745132301 0xab8937576745132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end5425 (h : Pending) : Excludes 13 6 29 0x4cab7989671445132301 :=
  shadow 0x4cab7989671445132301 true false 0x231201 0x9a68785614 0xab9b8b7b6b5b4b3c2b0b true [3]
    h.p2 (by decide +kernel)

theorem end5426 (h : Pending) : Excludes 13 6 29 0x166b6a8a9a78462445022301 :=
  shadow 0x166b6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc6c5c4c35251c03 false [1]
    h.p27 (by decide +kernel)

theorem end5427 (h : Pending) : Excludes 13 6 29 0x7cbc9a784656341201 :=
  shadow 0x7cbc9a784656341201 true false 0x3656341201 0x9a78 0x7b6c57483b true [6]
    h.p10 (by decide +kernel)

theorem end5429 : Excludes 13 6 29 0x4abc699a68785614132301 :=
  shadow 0x4abc699a68785614132301 false false 0x5414132301 0xab798967 0xbcac89786c5645 false [6]
    f12 (by decide +kernel)

theorem end5430 (h : Pending) : Excludes 13 6 29 0x7cab397989671545132301 :=
  shadow 0x7cab397989671545132301 true false 0x78671335452301 0x9a 0xbcac9c8b6b352402 true []
    h.p46 (by decide +kernel)

theorem end5431 (h : Pending) : Excludes 13 6 29 0x7cab597989671545132301 :=
  shadow 0x7cab597989671545132301 true false 0x78671335452301 0x9a 0xbcac9c8b6b352402 true []
    h.p46 (by decide +kernel)

theorem end5432 (h : Pending) : Excludes 13 6 29 0x4cab693868785614132301 :=
  shadow 0x4cab693868785614132301 true false 0x231201 0x9a58576745 0xbcac9c8c7b6b5b4b372b0b true []
    h.p2 (by decide +kernel)

theorem end5433 (h : Pending) : Excludes 13 6 29 0xab9a78044656341201 :=
  shadow 0xab9a78044656341201 true false 0x144656341201 0x78 0xbc01 true [11]
    h.p22 (by decide +kernel)

theorem end5434 (h : Pending) : Excludes 13 6 29 0xab9a78561514132301 :=
  shadow 0xab9a78561514132301 true false 0x165614132301 0x78 0xbc true [11]
    h.p32 (by decide +kernel)

theorem end5435 (h : Pending) : Excludes 13 6 29 0xaab397989671545132301 :=
  shadow 0xaab397989671545132301 false false 0x37576745132301 0x1989 0xbcac796859480c false [0]
    h.p53 (by decide +kernel)

theorem end5436 (h : Pending) : Excludes 13 6 29 0xaab597989671545132301 :=
  shadow 0xaab597989671545132301 false false 0x597989671545132301 0 0xbcac0c false [0]
    h.p85 (by decide +kernel)

theorem end5437 (h : Pending) : Excludes 13 6 29 0x2bab89576745022301 :=
  shadow 0x2bab89576745022301 false true 0x32301 0x89576745 0xbc231a0c false [0]
    h.p1 (by decide +kernel)

theorem end5439 (h : Pending) : Excludes 13 6 29 0x2c89576745022301 :=
  shadow 0x2c89576745022301 false false 0x201 0x78465634 0x8979695949392c190c false [0]
    h.p0 (by decide +kernel)

theorem end5440 (h : Pending) : Excludes 13 6 29 0x5c7989672445022301 :=
  shadow 0x5c7989672445022301 false true 0x201 0x6878563134 0x89796959493423190c false [0]
    h.p0 (by decide +kernel)

theorem end5444 : Excludes 13 6 29 0x459bab8925576745022301 :=
  early ThreeLayers.validThirteen 0x459bab8925576745022301 0x9bab8925576745022301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end5445 (h : Pending) : Excludes 13 6 29 0x5c566a8a9a78462445022301 :=
  shadow 0x5c566a8a9a78462445022301 false false 0x93344868785624022301 0 0xac8c796c594c3a2c1a0c false [0]
    h.p114 (by decide +kernel)

theorem end5446 : Excludes 13 6 29 0x28acbc9a58576745022301 :=
  shadow 0x28acbc9a58576745022301 false false 0x455614132301 0x8a9a78 0xbcab9c8b7c6c5b4c36241b0c false [0]
    f26 (by decide +kernel)

theorem end5447 (h : Pending) : Excludes 13 6 29 0x455b9bab8925576745022301 :=
  shadow 0x455b9bab8925576745022301 false true 0x201 0x2a8a9a7852355634 0xbcac9c8c7c6c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end5448 (h : Pending) : Excludes 13 6 29 0x566b6a8a9a78462445022301 :=
  shadow 0x566b6a8a9a78462445022301 false true 0x611545132301 0x6a8a9a78 0xbc6c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end5451 (h : Pending) : Excludes 13 6 29 0x899a784656340201 :=
  shadow 0x899a784656340201 false false 0x201 0x78465634 0xbcac9c8c false [8]
    h.p0 (by decide +kernel)

theorem end5452 (h : Pending) : Excludes 13 6 29 0x99a784656341201 :=
  shadow 0x99a784656341201 false true 0x201 0x78465634 0xbcac9c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end5454 : Excludes 13 6 29 0x379bab89474656340201 :=
  early ThreeLayers.validThirteen 0x379bab89474656340201 0x9bab89474656340201 0 (0x37,21,21,true,[6]) (by decide +kernel)

theorem end5455 (h : Pending) : Excludes 13 6 29 0xacab397989671545132301 :=
  shadow 0xacab397989671545132301 false false 0x37576745132301 0x1989 0xbcac79685948 false [10]
    h.p53 (by decide +kernel)

theorem end5456 : Excludes 13 6 29 0x4699a68785614132301 :=
  early ThreeLayers.validThirteen 0x4699a68785614132301 0x699a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end5460 : Excludes 13 6 29 0x48566a8a9a78462445022301 :=
  shadow 0x48566a8a9a78462445022301 false false 0x54497989672445022301 0 0xbcac9c8c7c6c4c false [4]
    f113 (by decide +kernel)

theorem end5463 : Excludes 13 6 29 0x23ab693868785614132301 :=
  early ThreeLayers.validThirteen 0x23ab693868785614132301 0xab693868785614132301 0 (0x23,21,21,false,[]) (by decide +kernel)

theorem end5464 (h : Pending) : Excludes 13 6 29 0x398a9a78462445022301 :=
  shadow 0x398a9a78462445022301 false true 0x32301 0x8278461445 0xbcac9c29190c false [0]
    h.p1 (by decide +kernel)

theorem end5465 (h : Pending) : Excludes 13 6 29 0x396a8a9a78462445022301 :=
  shadow 0x396a8a9a78462445022301 false true 0x32301 0x628278461445 0xbcac9c29190c false [0]
    h.p1 (by decide +kernel)

theorem end5466 (h : Pending) : Excludes 13 6 29 0x396b6a8a9a78462445022301 :=
  shadow 0x396b6a8a9a78462445022301 false true 0x32301 0x69628278461445 0xbc9c2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end5467 (h : Pending) : Excludes 13 6 29 0x598a9a78462445022301 :=
  shadow 0x598a9a78462445022301 false true 0x611545132301 0x8978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end5468 (h : Pending) : Excludes 13 6 29 0x596a8a9a78462445022301 :=
  shadow 0x596a8a9a78462445022301 false true 0x611545132301 0x698978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end5469 (h : Pending) : Excludes 13 6 29 0x596b6a8a9a78462445022301 :=
  shadow 0x596b6a8a9a78462445022301 false true 0x611545132301 0x6a698978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end5471 (h : Pending) : Excludes 13 6 29 0x3bab7989672445022301 :=
  shadow 0x3bab7989672445022301 true false 0x13340201 0x9a687856 0xbc9a8a7a6a5a4a3a12 true [11]
    h.p3 (by decide +kernel)

theorem end5472 (h : Pending) : Excludes 13 6 29 0x3a9bab8947672445022301 :=
  shadow 0x3a9bab8947672445022301 false true 0x32301 0x928947671445 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end5473 (h : Pending) : Excludes 13 6 29 0x289bab89576745022301 :=
  shadow 0x289bab89576745022301 false true 0x201 0x8a9a78355634 0xbc9c7a695847362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5474 (h : Pending) : Excludes 13 6 29 0x5a9bab8947672445022301 :=
  shadow 0x5a9bab8947672445022301 false true 0x3376735452301 0x9a89 0xbcac7c675c34271205 false [5]
    h.p47 (by decide +kernel)

theorem end5476 (h : Pending) : Excludes 13 6 29 0x7b9bab8947672445022301 :=
  shadow 0x7b9bab8947672445022301 false false 0x597989672545022301 0 0xbcac9a8c7a6c5a4c3a2c1a0c false [0]
    h.p95 (by decide +kernel)

theorem end5477 (h : Pending) : Excludes 13 6 29 0x9c8a9a784656340201 :=
  shadow 0x9c8a9a784656340201 false false 0x201 0x8178465634 0xac9c2a190c false [0]
    h.p0 (by decide +kernel)

theorem end5478 (h : Pending) : Excludes 13 6 29 0x6c7989671445132301 :=
  shadow 0x6c7989671445132301 false false 0x201 0x1878465634 0x9c8c7c5936251c03 false [1]
    h.p0 (by decide +kernel)

theorem end5479 (h : Pending) : Excludes 13 6 29 0x4cbc699a68785614132301 :=
  shadow 0x4cbc699a68785614132301 true false 0x24341201 0x699a687856 0xbc4b3c2b0b true [3]
    h.p8 (by decide +kernel)

theorem end5480 (h : Pending) : Excludes 13 6 29 0x368b6a8a9a78462445022301 :=
  shadow 0x368b6a8a9a78462445022301 true false 0x2445131201 0x7a49798967 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end5482 (h : Pending) : Excludes 13 6 29 0x8c566a8a9a78462445022301 :=
  shadow 0x8c566a8a9a78462445022301 true false 0x568978462445022301 0 0xac9a7a true []
    h.p90 (by decide +kernel)

theorem end5483 (h : Pending) : Excludes 13 6 29 0x39ab8947672445022301 :=
  shadow 0x39ab8947672445022301 true false 0x13340201 0x9a783656 0xbcac9c786858483812 true [9]
    h.p3 (by decide +kernel)

theorem end5484 (h : Pending) : Excludes 13 6 29 0x59ab8947672445022301 :=
  shadow 0x59ab8947672445022301 false true 0x201 0x9a5878355634 0xbcac9c8c78675c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5485 (h : Pending) : Excludes 13 6 29 0x258c3a6aacbc9a68785614132301 :=
  shadow 0x258c3a6aacbc9a68785614132301 false false 0x37576745132301 0xa5159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end5486 : Excludes 13 6 29 0x345bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x345bbc8c6b6a8a9a78462445022301 0x5bbc8c6b6a8a9a78462445022301 0 (0x34,23,23,true,[12]) (by decide +kernel)

theorem end5487 : Excludes 13 6 29 0x34bc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x34bc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x34,23,23,false,[]) (by decide +kernel)

theorem end5489 (h : Pending) : Excludes 13 6 29 0x5bab6968785614132301 :=
  shadow 0x5bab6968785614132301 true false 0x3656341201 0x494878 0xbcac6a5c4a3c2a0a true [3]
    h.p10 (by decide +kernel)

theorem end5490 (h : Pending) : Excludes 13 6 29 0x2bab693868785614132301 :=
  shadow 0x2bab693868785614132301 true false 0x98784656341201 0x4a 0xbc9a8c796956493629 true []
    h.p50 (by decide +kernel)

theorem end5491 (h : Pending) : Excludes 13 6 29 0x139a784656340201 :=
  shadow 0x139a784656340201 true false 0x13340201 0x7856 0xbcac8c796c59 true [6]
    h.p3 (by decide +kernel)

theorem end5492 : Excludes 13 6 29 0x49bc4a8a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x49bc4a8a9a78144656340201 0xbc4a8a9a78144656340201 0 (0x49,16,16,false,[]) (by decide +kernel)

theorem end5493 (h : Pending) : Excludes 13 6 29 0x3bab89474656341201 :=
  shadow 0x3bab89474656341201 true false 0x3656341201 0x8947 0xbc6c5a true [6]
    h.p10 (by decide +kernel)

theorem end5494 (h : Pending) : Excludes 13 6 29 0x3a9a78044656341201 :=
  shadow 0x3a9a78044656341201 true false 0x144656341201 0x78 0xbcac01 true [10]
    h.p22 (by decide +kernel)

theorem end5495 : Excludes 13 6 29 0x2a9a78561514132301 :=
  early ThreeLayers.validThirteen 0x2a9a78561514132301 0x9a78561514132301 0 (0x2a,2,3,false,[1,2]) (by decide +kernel)

theorem end5496 (h : Pending) : Excludes 13 6 29 0x589671445132301 :=
  shadow 0x589671445132301 false true 0x201 0x78562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5497 (h : Pending) : Excludes 13 6 29 0x268915576745022301 :=
  shadow 0x268915576745022301 false true 0x201 0x7842355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5498 : Excludes 13 6 29 0x2589671514132301 :=
  early ThreeLayers.validThirteen 0x2589671514132301 0x89671514132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end5499 (h : Pending) : Excludes 13 6 29 0x389a78462445022301 :=
  shadow 0x389a78462445022301 true false 0x2445131201 0x8967 0xbcac9c8c6747371301 true [8]
    h.p16 (by decide +kernel)

theorem end5500 : Excludes 13 6 29 0x148947672445022301 :=
  early ThreeLayers.validThirteen 0x148947672445022301 0x8947672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end5501 (h : Pending) : Excludes 13 6 29 0x3a8947672445022301 :=
  shadow 0x3a8947672445022301 true false 0x13340201 0x783656 0xbcac89796959493912 true [10]
    h.p3 (by decide +kernel)

theorem end5502 (h : Pending) : Excludes 13 6 29 0x3c78044656341201 :=
  shadow 0x3c78044656341201 false false 0x201 0x78165634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end5503 : Excludes 13 6 29 0x2c78561514132301 :=
  early ThreeLayers.validThirteen 0x2c78561514132301 0x78561514132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end5504 (h : Pending) : Excludes 13 6 29 0x589a78462445022301 :=
  shadow 0x589a78462445022301 false true 0x201 0x8957355634 0xbcac9c8c7c675c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5506 (h : Pending) : Excludes 13 6 29 0x5c8947672445022301 :=
  shadow 0x5c8947672445022301 false true 0x201 0x7816563134 0x89796959493423190c false [0]
    h.p0 (by decide +kernel)

theorem end5507 (h : Pending) : Excludes 13 6 29 0x9c8947672445022301 :=
  shadow 0x9c8947672445022301 false true 0x201 0x5878355634 0x89786756453423190c false [0]
    h.p0 (by decide +kernel)

theorem end5508 (h : Pending) : Excludes 13 6 29 0x589a784656340201 :=
  shadow 0x589a784656340201 false false 0x201 0x89674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5509 (h : Pending) : Excludes 13 6 29 0x989671445132301 :=
  shadow 0x989671445132301 false true 0x32301 0x672545 0xbcac9c8c5835241c03 false [1]
    h.p1 (by decide +kernel)

theorem end5510 (h : Pending) : Excludes 13 6 29 0x77989671445132301 :=
  shadow 0x77989671445132301 false true 0x201 0x6878562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5513 (h : Pending) : Excludes 13 6 29 0x698926466745022301 :=
  shadow 0x698926466745022301 false true 0x3376735452301 0 0xbcac9c57453627180c false [0]
    h.p47 (by decide +kernel)

theorem end5514 : Excludes 13 6 29 0x7bab477989672445022301 :=
  shadow 0x7bab477989672445022301 false true 0x288925576745022301 0 0xbcac9c8a786a564534271a0c false [0]
    f97 (by decide +kernel)

theorem end5515 (h : Pending) : Excludes 13 6 29 0x698946672445022301 :=
  shadow 0x698946672445022301 false true 0x3376735452301 0 0xbcac9c6757473525180c false [0]
    h.p47 (by decide +kernel)

theorem end5516 (h : Pending) : Excludes 13 6 29 0x6b8b6a8a9a78462445022301 :=
  shadow 0x6b8b6a8a9a78462445022301 true false 0x698978462445022301 0 0xbcac9a7a true []
    h.p91 (by decide +kernel)

theorem end5517 (h : Pending) : Excludes 13 6 29 0x6b8b8a9a78462445022301 :=
  shadow 0x6b8b8a9a78462445022301 true false 0x698978462445022301 0 0xbcac9a7a true [10]
    h.p91 (by decide +kernel)

theorem end5518 (h : Pending) : Excludes 13 6 29 0x1a6aacbc9a68785614132301 :=
  shadow 0x1a6aacbc9a68785614132301 false false 0x37ab79896735452301 0x1b 0xbcac9b8a7c6b5a4c3b2a1c false [1]
    h.p80 (by decide +kernel)

theorem end5519 (h : Pending) : Excludes 13 6 29 0x595c5b9bab893715576745132301 :=
  shadow 0x595c5b9bab893715576745132301 false false 0x37576745132301 0x5b9bab8915 0x5c false [5]
    h.p53 (by decide +kernel)

theorem end5520 (h : Pending) : Excludes 13 6 29 0x393c3b9bab893715576745132301 :=
  shadow 0x393c3b9bab893715576745132301 false false 0x37576745132301 0x3b9bab8915 0x3c false [3]
    h.p53 (by decide +kernel)

theorem end5521 (h : Pending) : Excludes 13 6 29 0x188c6aacbc9a68785614132301 :=
  shadow 0x188c6aacbc9a68785614132301 false false 0x37ab79896735452301 0x591b 0xbcac9b8a7c6b5a4c3b2a1c false [1]
    h.p80 (by decide +kernel)

theorem end5522 (h : Pending) : Excludes 13 6 29 0x193c3b9bab893715576745132301 :=
  shadow 0x193c3b9bab893715576745132301 true false 0x177989671335452301 0x5a59 0xbcab9c8b7c6b4b352b0b true []
    h.p81 (by decide +kernel)

theorem end5523 (h : Pending) : Excludes 13 6 29 0x1a8c6aacbc9a68785614132301 :=
  shadow 0x1a8c6aacbc9a68785614132301 false false 0x37ab79896735452301 0x591b 0xbcac9b8a7c6b5a4c3b2a1c false [1]
    h.p80 (by decide +kernel)

theorem end5524 (h : Pending) : Excludes 13 6 29 0xb3cacbc9a3868785614132301 :=
  shadow 0xb3cacbc9a3868785614132301 false false 0x37576745132301 0x3bab9a18 0xbc786858480c false [0]
    h.p53 (by decide +kernel)

theorem end5525 (h : Pending) : Excludes 13 6 29 0x1a6aacbc9a3868785614132301 :=
  shadow 0x1a6aacbc9a3868785614132301 false false 0x37576745132301 0x599bab89 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end5526 : Excludes 13 6 29 0x35bc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x35bc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x35,23,23,false,[]) (by decide +kernel)

theorem end5527 : Excludes 13 6 29 0x355bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x355bbc8c6b6a8a9a78462445022301 0x5bbc8c6b6a8a9a78462445022301 0 (0x35,23,23,true,[12]) (by decide +kernel)

theorem end5529 : Excludes 13 6 29 0x18acbc9a58576745022301 :=
  shadow 0x18acbc9a58576745022301 false false 0x5414132301 0x9bab8967 0xbcac9c8c4c3726150c false [0]
    f12 (by decide +kernel)

theorem end5530 (h : Pending) : Excludes 13 6 29 0x699bab8915576745132301 :=
  shadow 0x699bab8915576745132301 false true 0x201 0x8a9a7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5531 (h : Pending) : Excludes 13 6 29 0x343c3b9bab893715576745132301 :=
  shadow 0x343c3b9bab893715576745132301 false false 0x37576745132301 0x3b9bab8915 0x3c false [3]
    h.p53 (by decide +kernel)

theorem end5532 (h : Pending) : Excludes 13 6 29 0xacbc699a68785614132301 :=
  shadow 0xacbc699a68785614132301 false true 0x201 0x9bab8947465634 0xab8b7a6c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end5533 (h : Pending) : Excludes 13 6 29 0x5aacbc9a3868785614132301 :=
  shadow 0x5aacbc9a3868785614132301 false true 0x201 0x9bab896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end5534 (h : Pending) : Excludes 13 6 29 0x699bab893715576745132301 :=
  shadow 0x699bab893715576745132301 false true 0x201 0x8a9a786042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5535 (h : Pending) : Excludes 13 6 29 0x6bacbc9a3868785614132301 :=
  shadow 0x6bacbc9a3868785614132301 false false 0x37576745132301 0xab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end5536 (h : Pending) : Excludes 13 6 29 0x38bc6a8a9a784656341201 :=
  shadow 0x38bc6a8a9a784656341201 true false 0x3656341201 0x9a4878 0xac9b7b6857 true []
    h.p10 (by decide +kernel)

theorem end5537 (h : Pending) : Excludes 13 6 29 0x49bab893715576745132301 :=
  shadow 0x49bab893715576745132301 false true 0x201 0x8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5538 (h : Pending) : Excludes 13 6 29 0x25acbc9a3868785614132301 :=
  shadow 0x25acbc9a3868785614132301 false true 0x32301 0x9bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5539 (h : Pending) : Excludes 13 6 29 0xbcab6968785614132301 :=
  shadow 0xbcab6968785614132301 true false 0x98784656341201 0x4a 0xbcac9a8b7c6b5c4b3c2b0b true [3]
    h.p50 (by decide +kernel)

theorem end5540 (h : Pending) : Excludes 13 6 29 0x5b7aab7989671445132301 :=
  shadow 0x5b7aab7989671445132301 false true 0x201 0x818a9a78465634 0xbcac9a89786736251c03 false [1]
    h.p0 (by decide +kernel)

theorem end5541 (h : Pending) : Excludes 13 6 29 0x1a699a68785614132301 :=
  shadow 0x1a699a68785614132301 true false 0x165614132301 0x8578 0xbcac8c6859 true [8]
    h.p32 (by decide +kernel)

theorem end5542 (h : Pending) : Excludes 13 6 29 0xbcab693868785614132301 :=
  shadow 0xbcab693868785614132301 true false 0x98784656341201 0x4a 0xab9a8c7b6b564b362b0b true []
    h.p50 (by decide +kernel)

theorem end5543 (h : Pending) : Excludes 13 6 29 0x1a9bab89576745130201 :=
  shadow 0x1a9bab89576745130201 false true 0x32301 0x9a89576745 0xbcac1c03 false [1]
    h.p1 (by decide +kernel)

theorem end5544 (h : Pending) : Excludes 13 6 29 0x38bc8a9a784656341201 :=
  shadow 0x38bc8a9a784656341201 true false 0x3656341201 0x9a4878 0xac9b7b6857 true [10]
    h.p10 (by decide +kernel)

theorem end5545 (h : Pending) : Excludes 13 6 29 0x387989672445022301 :=
  shadow 0x387989672445022301 false true 0x32301 0x72671445 0xbcac9c8c28180c false [0]
    h.p1 (by decide +kernel)

theorem end5546 : Excludes 13 6 29 0x78bc6a8a9a784656341201 :=
  early ThreeLayers.validThirteen 0x78bc6a8a9a784656341201 0xbc6a8a9a784656341201 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end5547 : Excludes 13 6 29 0x78bc8a9a784656341201 :=
  early ThreeLayers.validThirteen 0x78bc8a9a784656341201 0xbc8a9a784656341201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end5548 : Excludes 13 6 29 0x5a7aab7989671445132301 :=
  shadow 0x5a7aab7989671445132301 false false 0x360335452301 0x8a9a78 0xbc9a695a483a291c07 false [1]
    f20 (by decide +kernel)

theorem end5549 (h : Pending) : Excludes 13 6 29 0x45b9bab893715576745132301 :=
  shadow 0x45b9bab893715576745132301 false true 0x201 0x4a8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5550 (h : Pending) : Excludes 13 6 29 0xaab7989671545132301 :=
  shadow 0xaab7989671545132301 false true 0x201 0x9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5552 (h : Pending) : Excludes 13 6 29 0x4aab397989671545132301 :=
  shadow 0x4aab397989671545132301 false false 0x37576745132301 0x9a18 0xbcac9c8c786c584c false [4]
    h.p53 (by decide +kernel)

theorem end5553 (h : Pending) : Excludes 13 6 29 0x598946672445022301 :=
  shadow 0x598946672445022301 false true 0x6376735452301 0 0xbcac9c786c564c34271205 false [4]
    h.p48 (by decide +kernel)

theorem end5554 (h : Pending) : Excludes 13 6 29 0x587989672445022301 :=
  shadow 0x587989672445022301 false true 0x32301 0x72674145 0xbcac9c8c483524180c false [0]
    h.p1 (by decide +kernel)

theorem end5555 (h : Pending) : Excludes 13 6 29 0x798946672445022301 :=
  shadow 0x798946672445022301 false true 0x6376735452301 0 0xbcac9c6757473525180c false [0]
    h.p48 (by decide +kernel)

theorem end5556 (h : Pending) : Excludes 13 6 29 0x368a9a78462445022301 :=
  shadow 0x368a9a78462445022301 true false 0x2445131201 0x798967 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end5557 (h : Pending) : Excludes 13 6 29 0x698a9a78462445022301 :=
  shadow 0x698a9a78462445022301 false true 0x465641132301 0x8578 0xbcac5c493c23190c false [0]
    h.p25 (by decide +kernel)

theorem end5558 (h : Pending) : Excludes 13 6 29 0x696a8a9a78462445022301 :=
  shadow 0x696a8a9a78462445022301 false true 0x611545132301 0x698978 0xbcac9c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end5559 : Excludes 13 6 29 0x5a9bab8925576745022301 :=
  shadow 0x5a9bab8925576745022301 false false 0x36670335452301 0x9789 0xbcac7a6c5a4c3a2c1a0c false [0]
    f42 (by decide +kernel)

theorem end5560 (h : Pending) : Excludes 13 6 29 0x9b6b6a8a9a78462445022301 :=
  shadow 0x9b6b6a8a9a78462445022301 false true 0x611545132301 0x6a698978 0xbcac9c4535251303 false [9]
    h.p27 (by decide +kernel)

theorem end5561 (h : Pending) : Excludes 13 6 29 0x6c8a9a78462445022301 :=
  shadow 0x6c8a9a78462445022301 false true 0x4541132301 0x798967 0xac9c8c7c6c5c4a3c231a0c false [0]
    h.p11 (by decide +kernel)

theorem end5562 : Excludes 13 6 29 0x5c9bab8925576745022301 :=
  shadow 0x5c9bab8925576745022301 false false 0x360335452301 0x8a9a78 0xab9b8b7b6c5b4c3b2c1b0c false [0]
    f20 (by decide +kernel)

theorem end5563 : Excludes 13 6 29 0xbc6b6a8a9a78462445022301 :=
  shadow 0xbc6b6a8a9a78462445022301 false false 0xa9494868785624022301 0 0xbcac9b8c7b6c5b4c3b2c1b0c false [0]
    f117 (by decide +kernel)

theorem end5564 (h : Pending) : Excludes 13 6 29 0x7c784656340201 :=
  shadow 0x7c784656340201 false false 0x201 0x465634 0x8c7c28170c false [0]
    h.p0 (by decide +kernel)

theorem end5565 (h : Pending) : Excludes 13 6 29 0x7bab89474656340201 :=
  shadow 0x7bab89474656340201 true false 0x24341201 0x895756 0xbc6c463a271605 true [6]
    h.p8 (by decide +kernel)

theorem end5566 (h : Pending) : Excludes 13 6 29 0xac9a784656340201 :=
  shadow 0xac9a784656340201 false true 0x201 0x78465634 0x2a190c false [0]
    h.p0 (by decide +kernel)

theorem end5568 : Excludes 13 6 29 0x7c9bab89474656340201 :=
  shadow 0x7c9bab89474656340201 false false 0x5414132301 0x798967 0xac9b8c7b6c5b4a3c2b1a0c false [0]
    f12 (by decide +kernel)

theorem end5569 (h : Pending) : Excludes 13 6 29 0x133a6aacbc9a68785614132301 :=
  shadow 0x133a6aacbc9a68785614132301 false false 0x37ab79896735452301 0xb71b 0xbcac9b8a7c6b5a4c3b2a1c false [1]
    h.p80 (by decide +kernel)

theorem end5570 (h : Pending) : Excludes 13 6 29 0x138c3a6aacbc9a68785614132301 :=
  shadow 0x138c3a6aacbc9a68785614132301 false false 0x37ab79896735452301 0x59b71b 0xbcac9b8a7c6b5a4c3b2a1c false [1]
    h.p80 (by decide +kernel)

theorem end5571 (h : Pending) : Excludes 13 6 29 0x136a3cacbc9a3868785614132301 :=
  shadow 0x136a3cacbc9a3868785614132301 false false 0x37576745132301 0x593b9bab89 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end5572 (h : Pending) : Excludes 13 6 29 0x7aab7989671545132301 :=
  shadow 0x7aab7989671545132301 true false 0x6989671335452301 0 0xbcac9c7a6a352402 true [9]
    h.p64 (by decide +kernel)

theorem end5573 (h : Pending) : Excludes 13 6 29 0x7aab397989671545132301 :=
  shadow 0x7aab397989671545132301 true false 0x6989671335452301 0 0xbcac9c7a6a352402 true []
    h.p64 (by decide +kernel)

theorem end5574 (h : Pending) : Excludes 13 6 29 0x7aab597989671545132301 :=
  shadow 0x7aab597989671545132301 false false 0x597989671545132301 0 0xbcac7c false [7]
    h.p85 (by decide +kernel)

theorem end5575 : Excludes 13 6 29 0x4c699a68785614132301 :=
  shadow 0x4c699a68785614132301 false false 0x5414132301 0x798967 0x89786c5645 false [6]
    f12 (by decide +kernel)

theorem end5576 (h : Pending) : Excludes 13 6 29 0x699a68785624130201 :=
  shadow 0x699a68785624130201 false false 0x201 0x6878562413 0xbcac9c6c false [6]
    h.p0 (by decide +kernel)

theorem end5578 (h : Pending) : Excludes 13 6 29 0x699a3868785614132301 :=
  shadow 0x699a3868785614132301 false false 0x37576745132301 0x18 0xbcac9c8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end5579 (h : Pending) : Excludes 13 6 29 0x499a784656341201 :=
  shadow 0x499a784656341201 true false 0x3656341201 0x78 0xbcac9c6c4939 true [6]
    h.p10 (by decide +kernel)

theorem end5580 (h : Pending) : Excludes 13 6 29 0x43b9bab893715576745132301 :=
  shadow 0x43b9bab893715576745132301 false true 0x201 0xa8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5581 (h : Pending) : Excludes 13 6 29 0x288c6aacbc9a68785614132301 :=
  shadow 0x288c6aacbc9a68785614132301 false false 0x37576745132301 0x159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end5582 : Excludes 13 6 29 0x365bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x365bbc8c6b6a8a9a78462445022301 0x5bbc8c6b6a8a9a78462445022301 0 (0x36,23,23,true,[12]) (by decide +kernel)

theorem end5583 : Excludes 13 6 29 0x36bc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x36bc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x36,23,23,false,[]) (by decide +kernel)

theorem end5584 : Excludes 13 6 29 0x395bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x395bbc8c6b6a8a9a78462445022301 0x5bbc8c6b6a8a9a78462445022301 0 (0x39,23,23,true,[12]) (by decide +kernel)

theorem end5585 : Excludes 13 6 29 0x39bc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x39bc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x39,23,23,false,[]) (by decide +kernel)

theorem end5587 : Excludes 13 6 29 0x195b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x195b1cbc8c6b6a8a9a78462445022301 0x5b1cbc8c6b6a8a9a78462445022301 0 (0x19,23,23,false,[]) (by decide +kernel)

theorem end5588 (h : Pending) : Excludes 13 6 29 0x5a699a68785614132301 :=
  shadow 0x5a699a68785614132301 true false 0x3656341201 0x454878 0xbcac9c695c493c2909 true [3]
    h.p10 (by decide +kernel)

theorem end5589 (h : Pending) : Excludes 13 6 29 0x236a3cacbc9a3868785614132301 :=
  shadow 0x236a3cacbc9a3868785614132301 false true 0x32301 0x590b9bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5590 (h : Pending) : Excludes 13 6 29 0x3789672445022301 :=
  shadow 0x3789672445022301 true false 0x13340201 0x7856 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end5591 (h : Pending) : Excludes 13 6 29 0x398946672445022301 :=
  shadow 0x398946672445022301 true false 0x13340201 0x783556 0xbcac9c786858483812 true [9]
    h.p3 (by decide +kernel)

theorem end5592 : Excludes 13 6 29 0x3b8b8a9a78462445022301 :=
  shadow 0x3b8b8a9a78462445022301 false false 0x5414132301 0x8a688967 0xbc9a8c7c6a59483526170c false [0]
    f12 (by decide +kernel)

theorem end5593 : Excludes 13 6 29 0x3b8b6a8a9a78462445022301 :=
  shadow 0x3b8b6a8a9a78462445022301 false false 0x5414132301 0xa38a688967 0xbc9a8c7c6a59483526170c false [0]
    f12 (by decide +kernel)

theorem end5594 (h : Pending) : Excludes 13 6 29 0x1bab477989672445022301 :=
  shadow 0x1bab477989672445022301 true false 0x477989672445022301 0 0xbc true [11]
    h.p94 (by decide +kernel)

theorem end5595 (h : Pending) : Excludes 13 6 29 0x2689576745022301 :=
  shadow 0x2689576745022301 false true 0x201 0x78355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5597 (h : Pending) : Excludes 13 6 29 0x59566a8a9a78462445022301 :=
  shadow 0x59566a8a9a78462445022301 false true 0x611545132301 0x46698978 0xbcac9c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end5598 : Excludes 13 6 29 0x5b8b8a9a78462445022301 :=
  shadow 0x5b8b8a9a78462445022301 false false 0x5414132301 0x8a688967 0xbcac9c8a7a6a48392c1706 false [2]
    f12 (by decide +kernel)

theorem end5599 : Excludes 13 6 29 0x5b8b6a8a9a78462445022301 :=
  shadow 0x5b8b6a8a9a78462445022301 false false 0x5414132301 0xa38a688967 0xbcac9c8a7a6a48392c1706 false [2]
    f12 (by decide +kernel)

theorem end5600 (h : Pending) : Excludes 13 6 29 0x5bab477989672445022301 :=
  shadow 0x5bab477989672445022301 true false 0x477989672445022301 0 0xbc true [11]
    h.p94 (by decide +kernel)

theorem end5601 : Excludes 13 6 29 0x5bab8925576745022301 :=
  shadow 0x5bab8925576745022301 false false 0x37670335452301 0x89 0xbcac7a6c5a4c3a2c1a0c false [0]
    f44 (by decide +kernel)

theorem end5603 (h : Pending) : Excludes 13 6 29 0x5c784656340201 :=
  shadow 0x5c784656340201 false false 0x201 0x564134 0x8c7c675c28170c false [0]
    h.p0 (by decide +kernel)

theorem end5604 : Excludes 13 6 29 0x7a9bab89474656340201 :=
  shadow 0x7a9bab89474656340201 false false 0x455614132301 0x8678 0xbc89796c5a493c2a190c false [0]
    f26 (by decide +kernel)

theorem end5605 : Excludes 13 6 29 0x45699a68785614132301 :=
  shadow 0x45699a68785614132301 false false 0x455614132301 0x6878 0xbcac9c6c false [6]
    f26 (by decide +kernel)

theorem end5606 (h : Pending) : Excludes 13 6 29 0x8671445132301 :=
  shadow 0x8671445132301 false true 0x201 0x562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5609 (h : Pending) : Excludes 13 6 29 0x9bbc6a8a9a784656341201 :=
  shadow 0x9bbc6a8a9a784656341201 false true 0x201 0xab698978465634 0xbcac9c1201 false [9]
    h.p0 (by decide +kernel)

theorem end5610 (h : Pending) : Excludes 13 6 29 0x9bbc8a9a784656341201 :=
  shadow 0x9bbc8a9a784656341201 false true 0x201 0xab8978465634 0xbcac9c1201 false [9]
    h.p0 (by decide +kernel)

theorem end5611 : Excludes 13 6 29 0x385bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x385bbc8c6b6a8a9a78462445022301 0x5bbc8c6b6a8a9a78462445022301 0 (0x38,23,23,true,[12]) (by decide +kernel)

theorem end5612 : Excludes 13 6 29 0x38bc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x38bc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x38,23,23,false,[]) (by decide +kernel)

theorem end5614 (h : Pending) : Excludes 13 6 29 0x378946672445022301 :=
  shadow 0x378946672445022301 true false 0x13340201 0x783556 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end5615 (h : Pending) : Excludes 13 6 29 0x358926466745022301 :=
  shadow 0x358926466745022301 false true 0x201 0x7835155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end5616 : Excludes 13 6 29 0x3bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x3bbc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x3b,23,23,true,[12]) (by decide +kernel)

theorem end5618 : Excludes 13 6 29 0x3c8c6b6a8a9a78462445022301 :=
  shadow 0x3c8c6b6a8a9a78462445022301 false false 0x5414132301 0xaba38a688967 0x9a8c7c6a59483526170c false [0]
    f12 (by decide +kernel)

theorem end5619 (h : Pending) : Excludes 13 6 29 0x368947672445022301 :=
  shadow 0x368947672445022301 true false 0x13340201 0x783656 0xbcac9c8c7c6c453512 true [6]
    h.p3 (by decide +kernel)

theorem end5620 (h : Pending) : Excludes 13 6 29 0x199bab893715576745132301 :=
  shadow 0x199bab893715576745132301 true false 0x177989671335452301 0 0xbc9c8a7c6a4a352a0a true []
    h.p81 (by decide +kernel)

theorem end5622 (h : Pending) : Excludes 13 6 29 0x578946672445022301 :=
  shadow 0x578946672445022301 false true 0x201 0x7851355634 0xbcac9c8c7c6c5c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5624 : Excludes 13 6 29 0x9bbc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x9bbc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x9b,20,20,false,[]) (by decide +kernel)

theorem end5627 : Excludes 13 6 29 0x5c8c6b6a8a9a78462445022301 :=
  shadow 0x5c8c6b6a8a9a78462445022301 false false 0x5414132301 0xaba38a688967 0xac9c8a7a6a48392c1706 false [2]
    f12 (by decide +kernel)

theorem end5628 (h : Pending) : Excludes 13 6 29 0x568947672445022301 :=
  shadow 0x568947672445022301 false true 0x611545132301 0x78 0xbcac9c8c7c6c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end5629 : Excludes 13 6 29 0x4a7a7989672445022301 :=
  shadow 0x4a7a7989672445022301 false false 0x2858576745022301 0 0xbcac8c796c594c392c190c false [0]
    f77 (by decide +kernel)

theorem end5630 (h : Pending) : Excludes 13 6 29 0x698947672445022301 :=
  shadow 0x698947672445022301 false true 0x611545132301 0x78 0xbcac9c8c7c6c4535251303 false [6]
    h.p27 (by decide +kernel)

theorem end5631 (h : Pending) : Excludes 13 6 29 0x8cbc488a9a784656340201 :=
  shadow 0x8cbc488a9a784656340201 true false 0x488a9a784656340201 0 0 true [12]
    h.p84 (by decide +kernel)

theorem end5632 (h : Pending) : Excludes 13 6 29 0x7c9c9bab89474656340201 :=
  shadow 0x7c9c9bab89474656340201 true false 0x27474656341201 0x8a89 0xbcab8b7a6c58493b2a1908 true [6]
    h.p61 (by decide +kernel)

theorem end5633 (h : Pending) : Excludes 13 6 29 0xacab79896745341201 :=
  shadow 0xacab79896745341201 false true 0x201 0x7989674534 0xbcac1201 false [10]
    h.p0 (by decide +kernel)

theorem end5634 (h : Pending) : Excludes 13 6 29 0x7aab79896745341201 :=
  shadow 0x7aab79896745341201 true false 0x3656341201 0x8978 0xbc9c896a594837 true [9]
    h.p10 (by decide +kernel)

theorem end5635 (h : Pending) : Excludes 13 6 29 0xac7bab597989671545132301 :=
  shadow 0xac7bab597989671545132301 false false 0x597989671545132301 0x7a 0xbcac false [10]
    h.p85 (by decide +kernel)

theorem end5636 (h : Pending) : Excludes 13 6 29 0xc5b7bab397989671545132301 :=
  shadow 0xc5b7bab397989671545132301 false true 0x201 0x4a6a9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5637 (h : Pending) : Excludes 13 6 29 0x6c7bab597989671545132301 :=
  shadow 0x6c7bab597989671545132301 false true 0x201 0x2a9a804878465634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end5638 (h : Pending) : Excludes 13 6 29 0xc5b7bab7989671545132301 :=
  shadow 0xc5b7bab7989671545132301 false true 0x201 0x4a6a9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5641 (h : Pending) : Excludes 13 6 29 0xc7bab397989671545132301 :=
  shadow 0xc7bab397989671545132301 false true 0x201 0x6a9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5642 (h : Pending) : Excludes 13 6 29 0xc7bab597989671545132301 :=
  shadow 0xc7bab597989671545132301 false true 0x201 0x6a9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5643 (h : Pending) : Excludes 13 6 29 0x1c7bab397989671545132301 :=
  shadow 0x1c7bab397989671545132301 true false 0x161335452301 0x8a9a78 0xbcac9c786b352402 true []
    h.p19 (by decide +kernel)

theorem end5644 (h : Pending) : Excludes 13 6 29 0x7c7bab597989671545132301 :=
  shadow 0x7c7bab597989671545132301 true false 0x161335452301 0xa58a9a78 0xbcab9a8978675a493c27180b true [3]
    h.p19 (by decide +kernel)

theorem end5645 (h : Pending) : Excludes 13 6 29 0x4bbc4a288a9a78144656340201 :=
  shadow 0x4bbc4a288a9a78144656340201 false false 0x201 0x4a288a9a7814465634 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end5646 (h : Pending) : Excludes 13 6 29 0xc7bab7989671545132301 :=
  shadow 0xc7bab7989671545132301 false true 0x201 0x6a9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5647 (h : Pending) : Excludes 13 6 29 0x67bab7989671545132301 :=
  shadow 0x67bab7989671545132301 false true 0x201 0x6a9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5648 (h : Pending) : Excludes 13 6 29 0x4bab5989576745130201 :=
  shadow 0x4bab5989576745130201 true false 0x6989671335452301 0 0xbc7867584739271806 true [11]
    h.p64 (by decide +kernel)

theorem end5649 (h : Pending) : Excludes 13 6 29 0x8bab8925576745130201 :=
  shadow 0x8bab8925576745130201 true false 0x16376735452301 0x89 0xbc5746362301 true [11]
    h.p49 (by decide +kernel)

theorem end5650 (h : Pending) : Excludes 13 6 29 0x6889576745130201 :=
  shadow 0x6889576745130201 false false 0x201 0x78564513 0xbcac9c8c7c6c false [6]
    h.p0 (by decide +kernel)

theorem end5651 (h : Pending) : Excludes 13 6 29 0x1c7bab597989671545132301 :=
  shadow 0x1c7bab597989671545132301 true false 0x161335452301 0x8a9a78 0xbcac9c786b352402 true []
    h.p19 (by decide +kernel)

theorem end5652 (h : Pending) : Excludes 13 6 29 0x1c5b7bab7989671545132301 :=
  shadow 0x1c5b7bab7989671545132301 true false 0x161335452301 0x3a8a9a78 0xbcac9c786b352402 true [9]
    h.p19 (by decide +kernel)

theorem end5653 (h : Pending) : Excludes 13 6 29 0x1c5b7bab397989671545132301 :=
  shadow 0x1c5b7bab397989671545132301 true false 0x161335452301 0x3a8a9a78 0xbcac9c786b352402 true []
    h.p19 (by decide +kernel)

theorem end5654 (h : Pending) : Excludes 13 6 29 0x139a48784656340201 :=
  shadow 0x139a48784656340201 true false 0x13340201 0x784656 0xbcac8c796c59 true [6]
    h.p3 (by decide +kernel)

theorem end5655 (h : Pending) : Excludes 13 6 29 0x1c8925576745130201 :=
  shadow 0x1c8925576745130201 true false 0x13340201 0x782656 0x9c8c7c5649 true [7]
    h.p3 (by decide +kernel)

theorem end5656 (h : Pending) : Excludes 13 6 29 0x2c8915576745022301 :=
  shadow 0x2c8915576745022301 false false 0x201 0x8974465634 0x675747372c170c false [0]
    h.p0 (by decide +kernel)

theorem end5657 (h : Pending) : Excludes 13 6 29 0x6a8925576745130201 :=
  shadow 0x6a8925576745130201 false true 0x32301 0x78255645 0xbcac9c8c7c6c03 false [6]
    h.p1 (by decide +kernel)

theorem end5658 (h : Pending) : Excludes 13 6 29 0x589a78144656340201 :=
  shadow 0x589a78144656340201 false false 0x201 0x8967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5659 (h : Pending) : Excludes 13 6 29 0x368925576745022301 :=
  shadow 0x368925576745022301 false true 0x32301 0x67155245 0xbcac9c8c786c28180c false [0]
    h.p1 (by decide +kernel)

theorem end5660 (h : Pending) : Excludes 13 6 29 0x148925576745130201 :=
  shadow 0x148925576745130201 true false 0x13340201 0x782656 0xbcac9c8c7c56 true [7]
    h.p3 (by decide +kernel)

theorem end5661 (h : Pending) : Excludes 13 6 29 0x368915576745022301 :=
  shadow 0x368915576745022301 false true 0x32301 0x78655245 0xbcac9c8c7c6c26160c false [0]
    h.p1 (by decide +kernel)

theorem end5662 (h : Pending) : Excludes 13 6 29 0x195c5b9bab8925576745022301 :=
  shadow 0x195c5b9bab8925576745022301 false false 0x699a68785641132301 0x9b93 0xbcac8c786759453a26140c false [0]
    h.p82 (by decide +kernel)

theorem end5663 (h : Pending) : Excludes 13 6 29 0x685c5b9bab8915576745132301 :=
  shadow 0x685c5b9bab8915576745132301 false true 0x201 0x2b2a8a9a7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5664 (h : Pending) : Excludes 13 6 29 0x7c288a9a78144656340201 :=
  shadow 0x7c288a9a78144656340201 false false 0x201 0xa1198974465634 0xac9c8c7c2a170c false [0]
    h.p0 (by decide +kernel)

theorem end5665 (h : Pending) : Excludes 13 6 29 0x57288a9a78144656340201 :=
  shadow 0x57288a9a78144656340201 false false 0x201 0x27798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5666 (h : Pending) : Excludes 13 6 29 0x167bab7989671545132301 :=
  shadow 0x167bab7989671545132301 true false 0x16671335452301 0x7989 0xbc9c8a352402 true [9]
    h.p38 (by decide +kernel)

theorem end5667 (h : Pending) : Excludes 13 6 29 0x1a7bab7989671545132301 :=
  shadow 0x1a7bab7989671545132301 true false 0x16671335452301 0x9789 0xbc9c796a352402 true [9]
    h.p38 (by decide +kernel)

theorem end5668 (h : Pending) : Excludes 13 6 29 0x9cbc9a48784656341201 :=
  shadow 0x9cbc9a48784656341201 true false 0x78671335452301 0x9a 0x67574738281706 true [12]
    h.p46 (by decide +kernel)

theorem end5669 : Excludes 13 6 29 0x59699a68785614132301 :=
  early ThreeLayers.validThirteen 0x59699a68785614132301 0x699a68785614132301 0 (0x59,23,23,true,[8]) (by decide +kernel)

theorem end5670 (h : Pending) : Excludes 13 6 29 0x29ab8915576745022301 :=
  shadow 0x29ab8915576745022301 false true 0x32301 0x9a85576745 0xbcac9c23180c false [0]
    h.p1 (by decide +kernel)

theorem end5671 (h : Pending) : Excludes 13 6 29 0x39ab8915576745022301 :=
  shadow 0x39ab8915576745022301 false true 0x201 0x9a4668785634 0xbcac9c7867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end5672 (h : Pending) : Excludes 13 6 29 0x6ab7989671545132301 :=
  shadow 0x6ab7989671545132301 false true 0x201 0x9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5673 (h : Pending) : Excludes 13 6 29 0x7c9a68785624130201 :=
  shadow 0x7c9a68785624130201 true false 0x9a785624130201 0 0xac8c79 true [8]
    h.p51 (by decide +kernel)

theorem end5674 (h : Pending) : Excludes 13 6 29 0x2bab89474656340201 :=
  shadow 0x2bab89474656340201 false true 0x201 0x8947465634 0xbc1a0c false [0]
    h.p0 (by decide +kernel)

theorem end5675 (h : Pending) : Excludes 13 6 29 0x5b9a3868785614132301 :=
  shadow 0x5b9a3868785614132301 false true 0x201 0x896047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end5676 (h : Pending) : Excludes 13 6 29 0x46ab397989671545132301 :=
  shadow 0x46ab397989671545132301 false false 0x37576745132301 0x9a18 0xbcac9c8c786c584c false [4]
    h.p53 (by decide +kernel)

theorem end5677 (h : Pending) : Excludes 13 6 29 0x1389474656340201 :=
  shadow 0x1389474656340201 true false 0x13340201 0x6745 0xbcac9c8c786c58 true [6]
    h.p3 (by decide +kernel)

theorem end5678 (h : Pending) : Excludes 13 6 29 0x159a68785624130201 :=
  shadow 0x159a68785624130201 true false 0x13340201 0x896725 0xbcac9c8c6745 true [8]
    h.p3 (by decide +kernel)

theorem end5679 (h : Pending) : Excludes 13 6 29 0x9699a68785614132301 :=
  shadow 0x9699a68785614132301 true false 0x2445131201 0x383767 0xbcac9c8c594837261301 true [8]
    h.p16 (by decide +kernel)

theorem end5680 : Excludes 13 6 29 0x28bc488a9a784656340201 :=
  shadow 0x28bc488a9a784656340201 false false 0x8515576745132301 0x9a 0xbcab9c7b6c584b3c281b0c false [0]
    f73 (by decide +kernel)

theorem end5681 : Excludes 13 6 29 0x2a9a78161545132301 :=
  early ThreeLayers.validThirteen 0x2a9a78161545132301 0x9a78161545132301 0 (0x2a,2,3,false,[1,2]) (by decide +kernel)

theorem end5682 (h : Pending) : Excludes 13 6 29 0x4a9a78161545132301 :=
  shadow 0x4a9a78161545132301 true false 0x161335452301 0x78 0xbcac352402 true [10]
    h.p19 (by decide +kernel)

theorem end5683 (h : Pending) : Excludes 13 6 29 0x5b9a48784656341201 :=
  shadow 0x5b9a48784656341201 false true 0x201 0x8947674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end5684 : Excludes 13 6 29 0x569a68785624130201 :=
  early ThreeLayers.validThirteen 0x569a68785624130201 0x9a68785624130201 0 (0x56,23,23,true,[8]) (by decide +kernel)

theorem end5685 (h : Pending) : Excludes 13 6 29 0x59a48784656341201 :=
  shadow 0x59a48784656341201 false true 0x201 0x8947674534 0xbcac9c8c7c6c5c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end5686 (h : Pending) : Excludes 13 6 29 0x3c8915576745022301 :=
  shadow 0x3c8915576745022301 false true 0x201 0x8974465634 0x6757473727170c false [0]
    h.p0 (by decide +kernel)

theorem end5687 (h : Pending) : Excludes 13 6 29 0x699a785624130201 :=
  shadow 0x699a785624130201 false false 0x201 0x78562413 0xbcac9c6c false [6]
    h.p0 (by decide +kernel)

theorem end5688 (h : Pending) : Excludes 13 6 29 0xa89671545132301 :=
  shadow 0xa89671545132301 false true 0x201 0x78562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5690 (h : Pending) : Excludes 13 6 29 0x499a785614132301 :=
  shadow 0x499a785614132301 true false 0x231201 0x785614 0xbcac9c493c291209 true [3]
    h.p2 (by decide +kernel)

theorem end5691 : Excludes 13 6 29 0x489671445132301 :=
  early ThreeLayers.validThirteen 0x489671445132301 0x89671445132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end5692 : Excludes 13 6 29 0x489671514132301 :=
  early ThreeLayers.validThirteen 0x489671514132301 0x89671514132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end5693 (h : Pending) : Excludes 13 6 29 0x1c785624130201 :=
  shadow 0x1c785624130201 false false 0x201 0x785634 0x3c231c0c false [0]
    h.p0 (by decide +kernel)

theorem end5694 (h : Pending) : Excludes 13 6 29 0x12785624130201 :=
  shadow 0x12785624130201 false false 0x201 0x674523 0xbcac9c8c7c6c5c4c3c1c false [1]
    h.p0 (by decide +kernel)

theorem end5695 (h : Pending) : Excludes 13 6 29 0x5aab8915576745132301 :=
  shadow 0x5aab8915576745132301 true false 0x36671335452301 0x89 0xbc7c6a5c4a3c2a0a true [3]
    h.p43 (by decide +kernel)

theorem end5696 (h : Pending) : Excludes 13 6 29 0x47ab7989671445132301 :=
  shadow 0x47ab7989671445132301 true false 0x36671335452301 0x89 0xbcac9a8c7a6a574c3c2a130a true [3]
    h.p43 (by decide +kernel)

theorem end5697 (h : Pending) : Excludes 13 6 29 0x1c8925576745022301 :=
  shadow 0x1c8925576745022301 false true 0x201 0x7814465634 0x897969594939120c false [0]
    h.p0 (by decide +kernel)

theorem end5698 (h : Pending) : Excludes 13 6 29 0x8c9a78144656340201 :=
  shadow 0x8c9a78144656340201 false true 0x201 0x8974465634 0x9a8a2a170c false [0]
    h.p0 (by decide +kernel)

theorem end5699 (h : Pending) : Excludes 13 6 29 0x7aab89474656341201 :=
  shadow 0x7aab89474656341201 false true 0x201 0x8947465634 0xbcac7c1201 false [7]
    h.p0 (by decide +kernel)

theorem end5700 : Excludes 13 6 29 0x268967161545132301 :=
  early ThreeLayers.validThirteen 0x268967161545132301 0x8967161545132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end5701 (h : Pending) : Excludes 13 6 29 0x468967161545132301 :=
  shadow 0x468967161545132301 false false 0x611545132301 0x78 0xbcac9c8c7c6c4c16 false [4]
    h.p27 (by decide +kernel)

theorem end5702 (h : Pending) : Excludes 13 6 29 0x6c8916671545132301 :=
  shadow 0x6c8916671545132301 false false 0x611545132301 0x78 0x89791c false [1]
    h.p27 (by decide +kernel)

theorem end5703 (h : Pending) : Excludes 13 6 29 0x3aab893715576745132301 :=
  shadow 0x3aab893715576745132301 false false 0x37576745132301 0x8915 0xbcac3c false [3]
    h.p53 (by decide +kernel)

theorem end5704 (h : Pending) : Excludes 13 6 29 0x5aab893715576745132301 :=
  shadow 0x5aab893715576745132301 false false 0x37576745132301 0x8915 0xbcac5c false [5]
    h.p53 (by decide +kernel)

theorem end5705 (h : Pending) : Excludes 13 6 29 0x5c89576745130201 :=
  shadow 0x5c89576745130201 true false 0x3656341201 0x78 0x9c8c7c4936241503 true [7]
    h.p10 (by decide +kernel)

theorem end5706 : Excludes 13 6 29 0x569a68785614132301 :=
  early ThreeLayers.validThirteen 0x569a68785614132301 0x9a68785614132301 0 (0x56,23,23,true,[8]) (by decide +kernel)

theorem end5707 : Excludes 13 6 29 0x569a3868785614132301 :=
  early ThreeLayers.validThirteen 0x569a3868785614132301 0x9a3868785614132301 0 (0x56,23,23,false,[]) (by decide +kernel)

theorem end5708 (h : Pending) : Excludes 13 6 29 0x585c5b9bab8915576745132301 :=
  shadow 0x585c5b9bab8915576745132301 false false 0x37ab79896735452301 0x7b1b 0x9c79685c4635241302 false [5]
    h.p80 (by decide +kernel)

theorem end5709 (h : Pending) : Excludes 13 6 29 0x5a5c5b9bab893715576745132301 :=
  shadow 0x5a5c5b9bab893715576745132301 false false 0x37576745132301 0x5b5a9a8915 0xbcac5c false [5]
    h.p53 (by decide +kernel)

theorem end5710 (h : Pending) : Excludes 13 6 29 0x467bab7989671545132301 :=
  shadow 0x467bab7989671545132301 false false 0x6a9a68785641132301 0 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end5711 (h : Pending) : Excludes 13 6 29 0x4a7bab7989671545132301 :=
  shadow 0x4a7bab7989671545132301 false false 0x6a9a68785641132301 0 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end5712 (h : Pending) : Excludes 13 6 29 0x4c7bab7989671545132301 :=
  shadow 0x4c7bab7989671545132301 false false 0x6a9a68785641132301 0 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end5713 (h : Pending) : Excludes 13 6 29 0xac7bab397989671545132301 :=
  shadow 0xac7bab397989671545132301 false false 0x37576745132301 0x5a1989 0xbcac79685948 false [10]
    h.p53 (by decide +kernel)

theorem end5714 (h : Pending) : Excludes 13 6 29 0x177bab7989671545132301 :=
  shadow 0x177bab7989671545132301 true false 0x177989671335452301 0 0xbc59483c260a true [3]
    h.p81 (by decide +kernel)

theorem end5715 (h : Pending) : Excludes 13 6 29 0x1c288a9a78144656340201 :=
  shadow 0x1c288a9a78144656340201 true false 0x161335452301 0x8a9a78 0x8c6858483828 true [8]
    h.p19 (by decide +kernel)

theorem end5716 (h : Pending) : Excludes 13 6 29 0x19288a9a78144656340201 :=
  shadow 0x19288a9a78144656340201 false false 0x201 0x28897814465634 0xbcac9c1c false [1]
    h.p0 (by decide +kernel)

theorem end5717 (h : Pending) : Excludes 13 6 29 0x299bab8915576745022301 :=
  shadow 0x299bab8915576745022301 false false 0x699a68785641132301 0 0xbc8c7a5c4c3a26140c false [0]
    h.p82 (by decide +kernel)

theorem end5718 (h : Pending) : Excludes 13 6 29 0x1c7bab7989671545132301 :=
  shadow 0x1c7bab7989671545132301 true false 0x161335452301 0x8a9a78 0xbcac9c786b352402 true [9]
    h.p19 (by decide +kernel)

theorem end5719 (h : Pending) : Excludes 13 6 29 0x2aab5989576745130201 :=
  shadow 0x2aab5989576745130201 false true 0x32301 0x5989576745 0xbcac2c03 false [2]
    h.p1 (by decide +kernel)

theorem end5720 (h : Pending) : Excludes 13 6 29 0x9cbc9a786745341201 :=
  shadow 0x9cbc9a786745341201 true false 0x786745341201 0x9a 0 true [12]
    h.p30 (by decide +kernel)

theorem end5721 (h : Pending) : Excludes 13 6 29 0x17785634120201 :=
  shadow 0x17785634120201 false false 0x201 0x563412 0xbcac9c8c7c1c false [1]
    h.p0 (by decide +kernel)

theorem end5722 : Excludes 13 6 29 0x1c7814465634120201 :=
  early ThreeLayers.validThirteen 0x1c7814465634120201 0x7814465634120201 0 (0x1c,0,1,false,[0,1]) (by decide +kernel)

theorem end5723 : Excludes 13 6 29 0x128925576745022301 :=
  early ThreeLayers.validThirteen 0x128925576745022301 0x8925576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end5724 (h : Pending) : Excludes 13 6 29 0x27466745022301 :=
  shadow 0x27466745022301 false true 0x32301 0x4145 0xbcac9c8c7c23160c false [0]
    h.p1 (by decide +kernel)

theorem end5725 : Excludes 13 6 29 0x385889576745022301 :=
  shadow 0x385889576745022301 false false 0x37670335452301 0 0xbcac9c8c7c5c4626180c false [0]
    f44 (by decide +kernel)

theorem end5726 (h : Pending) : Excludes 13 6 29 0x395889576745022301 :=
  shadow 0x395889576745022301 false true 0x201 0x6168785634 0xbcac9c7867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end5727 (h : Pending) : Excludes 13 6 29 0x1c3b7bab597989671545132301 :=
  shadow 0x1c3b7bab597989671545132301 true false 0x161335452301 0x5a8a9a78 0xbcac9c786b352402 true []
    h.p19 (by decide +kernel)

theorem end5728 (h : Pending) : Excludes 13 6 29 0x4c7bab597989671545132301 :=
  shadow 0x4c7bab597989671545132301 false false 0x6a9a68785641132301 0x18 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end5729 : Excludes 13 6 29 0x39599bab89576745022301 :=
  shadow 0x39599bab89576745022301 false false 0x8515576745132301 0x9a 0xbc9a8c78695a4c38291a0c false [0]
    f73 (by decide +kernel)

theorem end5730 (h : Pending) : Excludes 13 6 29 0xa5c5b9bab893715576745132301 :=
  shadow 0xa5c5b9bab893715576745132301 false false 0x37576745132301 0x5b5a9a8915 0xbcac0c false [0]
    h.p53 (by decide +kernel)

theorem end5731 (h : Pending) : Excludes 13 6 29 0xa3c3b9bab893715576745132301 :=
  shadow 0xa3c3b9bab893715576745132301 false false 0x37576745132301 0x3b3a9a8915 0xbcac0c false [0]
    h.p53 (by decide +kernel)

theorem end5732 (h : Pending) : Excludes 13 6 29 0x9aab893715576745132301 :=
  shadow 0x9aab893715576745132301 false false 0x37576745132301 0x8915 0xbcac9c false [9]
    h.p53 (by decide +kernel)

theorem end5733 (h : Pending) : Excludes 13 6 29 0x3a3c3b9bab893715576745132301 :=
  shadow 0x3a3c3b9bab893715576745132301 false false 0x37576745132301 0x3b3a9a8915 0xbcac3c false [3]
    h.p53 (by decide +kernel)

theorem end5734 (h : Pending) : Excludes 13 6 29 0xac9bab893715576745132301 :=
  shadow 0xac9bab893715576745132301 false false 0x37576745132301 0x9a8915 0xbcac false [10]
    h.p53 (by decide +kernel)

theorem end5735 (h : Pending) : Excludes 13 6 29 0x6cab397989671545132301 :=
  shadow 0x6cab397989671545132301 false true 0x201 0x9a604878465634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end5736 (h : Pending) : Excludes 13 6 29 0x6cab597989671545132301 :=
  shadow 0x6cab597989671545132301 false true 0x201 0x9a804878465634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end5737 (h : Pending) : Excludes 13 6 29 0x2cbc9a48784656340201 :=
  shadow 0x2cbc9a48784656340201 false true 0x201 0x9a4878465634 0x1b0c false [0]
    h.p0 (by decide +kernel)

theorem end5738 (h : Pending) : Excludes 13 6 29 0x6bab8916671545132301 :=
  shadow 0x6bab8916671545132301 true false 0x16671335452301 0x89 0xbc352402 true [11]
    h.p38 (by decide +kernel)

theorem end5739 (h : Pending) : Excludes 13 6 29 0x59acbc9a68785614132301 :=
  shadow 0x59acbc9a68785614132301 false true 0x201 0x9bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end5740 (h : Pending) : Excludes 13 6 29 0x598cacbc9a68785614132301 :=
  shadow 0x598cacbc9a68785614132301 false true 0x201 0xb9bab8947465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end5741 (h : Pending) : Excludes 13 6 29 0x83b9bab8915576745132301 :=
  shadow 0x83b9bab8915576745132301 false true 0x201 0xa8a9a7824465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5742 (h : Pending) : Excludes 13 6 29 0x5bacbc9a3868785614132301 :=
  shadow 0x5bacbc9a3868785614132301 false false 0x37576745132301 0xab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end5743 (h : Pending) : Excludes 13 6 29 0x57bc6a8a9a784656341201 :=
  shadow 0x57bc6a8a9a784656341201 false true 0x201 0xab597989674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end5744 (h : Pending) : Excludes 13 6 29 0x689bab8915576745132301 :=
  shadow 0x689bab8915576745132301 false true 0x201 0x8a9a7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5745 (h : Pending) : Excludes 13 6 29 0xa9bab893715576745132301 :=
  shadow 0xa9bab893715576745132301 false false 0x37576745132301 0x9a8915 0xbcac0c false [0]
    h.p53 (by decide +kernel)

theorem end5746 (h : Pending) : Excludes 13 6 29 0x683b9bab8915576745132301 :=
  shadow 0x683b9bab8915576745132301 false false 0x37576745132301 0x199a89 0xbcac7a6c5948 false [6]
    h.p53 (by decide +kernel)

theorem end5747 (h : Pending) : Excludes 13 6 29 0x4bab89671445132301 :=
  shadow 0x4bab89671445132301 true false 0x24341201 0x896715 0xbcac4a3c2a0a true [3]
    h.p8 (by decide +kernel)

theorem end5748 (h : Pending) : Excludes 13 6 29 0x4bab89671514132301 :=
  shadow 0x4bab89671514132301 true false 0x5114132301 0x8967 0xbc15 true [11]
    h.p15 (by decide +kernel)

theorem end5749 (h : Pending) : Excludes 13 6 29 0x7bab8916671545132301 :=
  shadow 0x7bab8916671545132301 true false 0x16671335452301 0x89 0xbc352402 true [11]
    h.p38 (by decide +kernel)

theorem end5750 (h : Pending) : Excludes 13 6 29 0x16ab397989671545132301 :=
  shadow 0x16ab397989671545132301 true false 0x16671335452301 0x89 0xbc9c8a352402 true []
    h.p38 (by decide +kernel)

theorem end5751 (h : Pending) : Excludes 13 6 29 0x16ab597989671545132301 :=
  shadow 0x16ab597989671545132301 true false 0x16671335452301 0x89 0xbc9c8a352402 true []
    h.p38 (by decide +kernel)

theorem end5752 (h : Pending) : Excludes 13 6 29 0x6ab397989671545132301 :=
  shadow 0x6ab397989671545132301 false true 0x201 0x9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5753 (h : Pending) : Excludes 13 6 29 0x48ab597989671545132301 :=
  shadow 0x48ab597989671545132301 false true 0x201 0x9a804878465634 0xbcac9c786c584c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end5754 (h : Pending) : Excludes 13 6 29 0x6ab597989671545132301 :=
  shadow 0x6ab597989671545132301 false true 0x201 0x9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5755 (h : Pending) : Excludes 13 6 29 0x689bab89576745130201 :=
  shadow 0x689bab89576745130201 false false 0x201 0x8a9a78564513 0xbcac9c8c7c6c false [6]
    h.p0 (by decide +kernel)

theorem end5756 (h : Pending) : Excludes 13 6 29 0x4ab89576745132301 :=
  shadow 0x4ab89576745132301 false true 0x201 0x9a78465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5757 (h : Pending) : Excludes 13 6 29 0x4ab8937576745132301 :=
  shadow 0x4ab8937576745132301 false true 0x201 0x9a7806465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5758 (h : Pending) : Excludes 13 6 29 0x259a68785614132301 :=
  shadow 0x259a68785614132301 false true 0x32301 0x89576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5759 (h : Pending) : Excludes 13 6 29 0x259a3868785614132301 :=
  shadow 0x259a3868785614132301 false true 0x32301 0x8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5760 (h : Pending) : Excludes 13 6 29 0x48915576745132301 :=
  shadow 0x48915576745132301 false true 0x201 0x7824465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5761 (h : Pending) : Excludes 13 6 29 0x4893715576745132301 :=
  shadow 0x4893715576745132301 false true 0x201 0x780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5762 : Excludes 13 6 29 0x279c9bab89474656340201 :=
  shadow 0x279c9bab89474656340201 false false 0x5414132301 0x7a798967 0xac9b8c7b6c4b3c251b0c false [0]
    f12 (by decide +kernel)

theorem end5763 (h : Pending) : Excludes 13 6 29 0x8c8a9a78144656340201 :=
  shadow 0x8c8a9a78144656340201 true false 0x78671335452301 9 0xac8a7a6959493929 true [10]
    h.p46 (by decide +kernel)

theorem end5764 (h : Pending) : Excludes 13 6 29 0x4aab6968785614132301 :=
  shadow 0x4aab6968785614132301 true false 0x78671335452301 9 0xbc9c8c675a352402 true [8]
    h.p46 (by decide +kernel)

theorem end5765 (h : Pending) : Excludes 13 6 29 0x9c699a68785614132301 :=
  shadow 0x9c699a68785614132301 true false 0x231201 0x6968785614 0x9a8c7a5a4938271605 true [8]
    h.p2 (by decide +kernel)

theorem end5766 (h : Pending) : Excludes 13 6 29 0x9aab89474656341201 :=
  shadow 0x9aab89474656341201 false true 0x201 0x8947465634 0xbcac9c1201 false [9]
    h.p0 (by decide +kernel)

theorem end5767 (h : Pending) : Excludes 13 6 29 0x3aab693868785614132301 :=
  shadow 0x3aab693868785614132301 false false 0x37576745132301 0x5918 0xbcac786858483c false [3]
    h.p53 (by decide +kernel)

theorem end5768 (h : Pending) : Excludes 13 6 29 0x4aab693868785614132301 :=
  shadow 0x4aab693868785614132301 false false 0x37576745132301 0x5918 0xbcac8c7c6c5c4c false [4]
    h.p53 (by decide +kernel)

theorem end5769 (h : Pending) : Excludes 13 6 29 0x9cbc699a68785614132301 :=
  shadow 0x9cbc699a68785614132301 false false 0x6a9a68785641132301 0 0xbcab9c6c14 false [6]
    h.p83 (by decide +kernel)

theorem end5770 (h : Pending) : Excludes 13 6 29 0x578a9a78144656340201 :=
  shadow 0x578a9a78144656340201 false false 0x201 0x798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5771 (h : Pending) : Excludes 13 6 29 0x59a784656341201 :=
  shadow 0x59a784656341201 false true 0x201 0x89674534 0xbcac9c8c7c6c5c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end5772 (h : Pending) : Excludes 13 6 29 0x6a89576745130201 :=
  shadow 0x6a89576745130201 false true 0x32301 0x785645 0xbcac9c8c7c6c03 false [6]
    h.p1 (by decide +kernel)

theorem end5773 (h : Pending) : Excludes 13 6 29 0x2a9a7856340201 :=
  shadow 0x2a9a7856340201 false true 0x201 0x785634 0xbcac190c false [0]
    h.p0 (by decide +kernel)

theorem end5774 (h : Pending) : Excludes 13 6 29 0x589474656341201 :=
  shadow 0x589474656341201 true false 0x3656341201 0x78 0xbcac9c8c7c6c45261503 true [6]
    h.p10 (by decide +kernel)

theorem end5775 (h : Pending) : Excludes 13 6 29 0x29785614132301 :=
  shadow 0x29785614132301 false true 0x32301 0x6745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5776 (h : Pending) : Excludes 13 6 29 0x574a8a9a78144656340201 :=
  shadow 0x574a8a9a78144656340201 false false 0x201 0x49798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5777 (h : Pending) : Excludes 13 6 29 0x57bc8a9a784656341201 :=
  shadow 0x57bc8a9a784656341201 false true 0x201 0xab7989674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end5778 (h : Pending) : Excludes 13 6 29 0x578a9a784656340201 :=
  shadow 0x578a9a784656340201 false false 0x201 0x7989674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5779 (h : Pending) : Excludes 13 6 29 0x685989576745130201 :=
  shadow 0x685989576745130201 false false 0x201 0x5878564513 0xbcac9c8c7c6c false [6]
    h.p0 (by decide +kernel)

theorem end5780 (h : Pending) : Excludes 13 6 29 0x36ab79896745341201 :=
  shadow 0x36ab79896745341201 true false 0x3656341201 0x9a78 0xbcac9c785645 true [9]
    h.p10 (by decide +kernel)

theorem end5781 (h : Pending) : Excludes 13 6 29 0x7a6968785614132301 :=
  shadow 0x7a6968785614132301 false true 0x32301 0x58576745 0xbcac9c7c674837261504 false [7]
    h.p1 (by decide +kernel)

theorem end5782 (h : Pending) : Excludes 13 6 29 0x7a693868785614132301 :=
  shadow 0x7a693868785614132301 false true 0x32301 0x7058576745 0xbcac9c7c674837261504 false [7]
    h.p1 (by decide +kernel)

theorem end5783 (h : Pending) : Excludes 13 6 29 0x256968785614132301 :=
  shadow 0x256968785614132301 false true 0x32301 0x58576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5784 (h : Pending) : Excludes 13 6 29 0x25693868785614132301 :=
  shadow 0x25693868785614132301 false true 0x32301 0x5807576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5785 (h : Pending) : Excludes 13 6 29 0x1489576745130201 :=
  shadow 0x1489576745130201 true false 0x13340201 0x7856 0xbcac9c8c7c56 true [7]
    h.p3 (by decide +kernel)

theorem end5786 : Excludes 13 6 29 0x27ab89474656340201 :=
  shadow 0x27ab89474656340201 false false 0x5414132301 0x8967 0xbcac9a8c7a6c4a3c251a0c false [0]
    f12 (by decide +kernel)

theorem end5787 (h : Pending) : Excludes 13 6 29 0x5b9a784656341201 :=
  shadow 0x5b9a784656341201 false true 0x201 0x89674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end5788 (h : Pending) : Excludes 13 6 29 0x3c89474656341201 :=
  shadow 0x3c89474656341201 true false 0x3656341201 0x78 0x9c8c7c6c5945 true [6]
    h.p10 (by decide +kernel)

theorem end5789 (h : Pending) : Excludes 13 6 29 0x1578044656341201 :=
  shadow 0x1578044656341201 false true 0x201 0x67144534 0xbcac9c8c7c6c5c2c1c01 false [1]
    h.p0 (by decide +kernel)

theorem end5790 : Excludes 13 6 29 0x2578561514132301 :=
  early ThreeLayers.validThirteen 0x2578561514132301 0x78561514132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end5791 (h : Pending) : Excludes 13 6 29 0x5748784656340201 :=
  shadow 0x5748784656340201 false false 0x201 0x47674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5792 (h : Pending) : Excludes 13 6 29 0x5778044656341201 :=
  shadow 0x5778044656341201 false true 0x201 0x67144534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end5793 : Excludes 13 6 29 0x2778561514132301 :=
  early ThreeLayers.validThirteen 0x2778561514132301 0x78561514132301 0 (0x27,2,3,false,[1,2]) (by decide +kernel)

theorem end5794 : Excludes 13 6 29 0x49bc699a68785614132301 :=
  shadow 0x49bc699a68785614132301 false false 0x4668785614132301 0x9a 0xbcab9c6c false [6]
    f71 (by decide +kernel)

theorem end5795 (h : Pending) : Excludes 13 6 29 0x8cab79896745341201 :=
  shadow 0x8cab79896745341201 false true 0x201 0x9a78674534 0xbcac9c8c1201 false [8]
    h.p0 (by decide +kernel)

theorem end5796 (h : Pending) : Excludes 13 6 29 0x57784656340201 :=
  shadow 0x57784656340201 false false 0x201 0x674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5797 (h : Pending) : Excludes 13 6 29 0x6671445132301 :=
  shadow 0x6671445132301 false true 0x201 0x562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5798 (h : Pending) : Excludes 13 6 29 0x377989672445022301 :=
  shadow 0x377989672445022301 false false 0x6376735452301 0 0xbcac9c8c6c58462c180c false [0]
    h.p48 (by decide +kernel)

theorem end5799 (h : Pending) : Excludes 13 6 29 0x35ab893715576745132301 :=
  shadow 0x35ab893715576745132301 true false 0x351545132301 0x8967 0xbc9c8a7c6a4a2a0a true []
    h.p62 (by decide +kernel)

theorem end5801 (h : Pending) : Excludes 13 6 29 0x386b6a8a9a78462445022301 :=
  shadow 0x386b6a8a9a78462445022301 false false 0x6376735452301 0x898568 0xbc9c8c7c685a462c1a0c false [0]
    h.p48 (by decide +kernel)

theorem end5804 : Excludes 13 6 29 0x67ab397989671545132301 :=
  early ThreeLayers.validThirteen 0x67ab397989671545132301 0xab397989671545132301 0 (0x67,24,24,false,[]) (by decide +kernel)

theorem end5805 : Excludes 13 6 29 0x67ab597989671545132301 :=
  early ThreeLayers.validThirteen 0x67ab597989671545132301 0xab597989671545132301 0 (0x67,24,24,false,[]) (by decide +kernel)

theorem end5806 : Excludes 13 6 29 0x67ab7989671545132301 :=
  early ThreeLayers.validThirteen 0x67ab7989671545132301 0xab7989671545132301 0 (0x67,24,24,true,[9]) (by decide +kernel)

theorem end5807 (h : Pending) : Excludes 13 6 29 0x388a9a78462445022301 :=
  shadow 0x388a9a78462445022301 true false 0x2445131201 0x798967 0xbcac9c8c6747371301 true [8]
    h.p16 (by decide +kernel)

theorem end5808 : Excludes 13 6 29 0x1a9a78161545132301 :=
  early ThreeLayers.validThirteen 0x1a9a78161545132301 0x9a78161545132301 0 (0x1a,0,1,false,[0,1]) (by decide +kernel)

theorem end5810 (h : Pending) : Excludes 13 6 29 0x1c5989576745130201 :=
  shadow 0x1c5989576745130201 true false 0x13340201 0x687856 0x9c8c7c5649 true [7]
    h.p3 (by decide +kernel)

theorem end5811 (h : Pending) : Excludes 13 6 29 0x386a8a9a78462445022301 :=
  shadow 0x386a8a9a78462445022301 true false 0x2445131201 0x49798967 0xbcac9c8c6747371301 true [8]
    h.p16 (by decide +kernel)

theorem end5813 (h : Pending) : Excludes 13 6 29 0x7a9a78161545132301 :=
  shadow 0x7a9a78161545132301 true false 0x161335452301 0x78 0xbcac352402 true [10]
    h.p19 (by decide +kernel)

theorem end5814 (h : Pending) : Excludes 13 6 29 0x7a8916671545132301 :=
  shadow 0x7a8916671545132301 true false 0x161335452301 0x78 0xbcac8979352402 true [10]
    h.p19 (by decide +kernel)

theorem end5815 (h : Pending) : Excludes 13 6 29 0xab9a78161545132301 :=
  shadow 0xab9a78161545132301 true false 0x161335452301 0x78 0xbc352402 true [11]
    h.p19 (by decide +kernel)

theorem end5816 (h : Pending) : Excludes 13 6 29 0x788916671545132301 :=
  shadow 0x788916671545132301 true false 0x161335452301 0x78 0xbcac9c8c352402 true [8]
    h.p19 (by decide +kernel)

theorem end5817 : Excludes 13 6 29 0x4a7aab7989671445132301 :=
  shadow 0x4a7aab7989671445132301 false false 0x377989670335452301 0 0xbc9a8978685a4939281c06 false [1]
    f106 (by decide +kernel)

theorem end5818 (h : Pending) : Excludes 13 6 29 0x7cab89474656341201 :=
  shadow 0x7cab89474656341201 true false 0x231201 0x9a785645 0xbcac9c8c7c6c453b261504 true [6]
    h.p2 (by decide +kernel)

theorem end5819 : Excludes 13 6 29 0x67ab79896745341201 :=
  early ThreeLayers.validThirteen 0x67ab79896745341201 0xab79896745341201 0 (0x67,24,24,true,[9]) (by decide +kernel)

theorem end5821 (h : Pending) : Excludes 13 6 29 0x6a5989576745130201 :=
  shadow 0x6a5989576745130201 false true 0x32301 0x58785645 0xbcac9c8c7c6c03 false [6]
    h.p1 (by decide +kernel)

theorem end5822 (h : Pending) : Excludes 13 6 29 0x899a78144656340201 :=
  shadow 0x899a78144656340201 false false 0x201 0x7814465634 0xbcac9c8c false [8]
    h.p0 (by decide +kernel)

theorem end5823 (h : Pending) : Excludes 13 6 29 0x3a477989672445022301 :=
  shadow 0x3a477989672445022301 true false 0x13340201 0x36687856 0xbcac89796959493912 true [10]
    h.p3 (by decide +kernel)

theorem end5824 (h : Pending) : Excludes 13 6 29 0x5c78144656340201 :=
  shadow 0x5c78144656340201 false false 0x201 0x67544134 0x8c7c6c5c28150c false [0]
    h.p0 (by decide +kernel)

theorem end5825 : Excludes 13 6 29 0x1478462445022301 :=
  early ThreeLayers.validThirteen 0x1478462445022301 0x78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end5826 (h : Pending) : Excludes 13 6 29 0x38477989672445022301 :=
  shadow 0x38477989672445022301 false true 0x32301 0x4772671445 0xbcac9c8c28180c false [0]
    h.p1 (by decide +kernel)

theorem end5827 : Excludes 13 6 29 0x14477989672445022301 :=
  early ThreeLayers.validThirteen 0x14477989672445022301 0x477989672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end5828 : Excludes 13 6 29 0x1c8967161545132301 :=
  early ThreeLayers.validThirteen 0x1c8967161545132301 0x8967161545132301 0 (0x1c,0,1,false,[0,1]) (by decide +kernel)

theorem end5829 (h : Pending) : Excludes 13 6 29 0x7aab896745341201 :=
  shadow 0x7aab896745341201 false true 0x201 0x89674534 0xbcac7c1201 false [7]
    h.p0 (by decide +kernel)

theorem end5830 (h : Pending) : Excludes 13 6 29 0x379a786745341201 :=
  shadow 0x379a786745341201 true false 0x3656341201 0x78 0xbcac8c796c5c49 true [5]
    h.p10 (by decide +kernel)

theorem end5831 : Excludes 13 6 29 0x2c78161545132301 :=
  early ThreeLayers.validThirteen 0x2c78161545132301 0x78161545132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end5832 (h : Pending) : Excludes 13 6 29 0x1c78144656340201 :=
  shadow 0x1c78144656340201 false false 0x4541132301 0x67 0x8c7c6c583c28140c false [0]
    h.p11 (by decide +kernel)

theorem end5833 (h : Pending) : Excludes 13 6 29 0x4c9a785614132301 :=
  shadow 0x4c9a785614132301 true false 0x231201 0x896745 0x9a8a7a6a5a4a3c2a0a true [3]
    h.p2 (by decide +kernel)

theorem end5834 : Excludes 13 6 29 0x349a784656341201 :=
  early ThreeLayers.validThirteen 0x349a784656341201 0x9a784656341201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end5836 (h : Pending) : Excludes 13 6 29 0x4c89671445132301 :=
  shadow 0x4c89671445132301 true false 0x231201 0x785614 0x89796959493c2909 true [3]
    h.p2 (by decide +kernel)

theorem end5837 (h : Pending) : Excludes 13 6 29 0x4c89671514132301 :=
  shadow 0x4c89671514132301 true false 0x231201 0x785614 0x89796959493c2909 true [3]
    h.p2 (by decide +kernel)

theorem end5838 (h : Pending) : Excludes 13 6 29 0x3978462445022301 :=
  shadow 0x3978462445022301 true false 0x2445131201 0x67 0xbcac9c786848381301 true [9]
    h.p16 (by decide +kernel)

theorem end5839 (h : Pending) : Excludes 13 6 29 0x499a7856341201 :=
  shadow 0x499a7856341201 false true 0x201 0x785634 0xbcac9c4c1201 false [4]
    h.p0 (by decide +kernel)

theorem end5840 (h : Pending) : Excludes 13 6 29 0x58896745130201 :=
  shadow 0x58896745130201 false false 0x201 0x674513 0xbcac9c8c5c false [5]
    h.p0 (by decide +kernel)

theorem end5841 (h : Pending) : Excludes 13 6 29 0x3896745341201 :=
  shadow 0x3896745341201 false true 0x201 0x785634 0xbcac9c8c7c6c5c24130c false [0]
    h.p0 (by decide +kernel)

theorem end5842 : Excludes 13 6 29 0x1896745132301 :=
  early ThreeLayers.validThirteen 0x1896745132301 0x896745132301 0 (1,18,18,true,[3]) (by decide +kernel)

theorem end5846 (h : Pending) : Excludes 13 6 29 0x277856340201 :=
  shadow 0x277856340201 false false 0x201 0x5634 0xbcac9c8c2c170c false [0]
    h.p0 (by decide +kernel)

theorem end5847 (h : Pending) : Excludes 13 6 29 0x1c46672445022301 :=
  shadow 0x1c46672445022301 false true 0x201 0x35561334 0x67574737120c false [0]
    h.p0 (by decide +kernel)

theorem end5848 (h : Pending) : Excludes 13 6 29 0x4889671445132301 :=
  shadow 0x4889671445132301 true false 0x2445131201 0x67 0xbcac9c5c483c2808 true [3]
    h.p16 (by decide +kernel)

theorem end5849 (h : Pending) : Excludes 13 6 29 0x4889671514132301 :=
  shadow 0x4889671514132301 false false 0x4541132301 0x67 0xbcac9c8c4c14 false [4]
    h.p11 (by decide +kernel)

theorem end5850 (h : Pending) : Excludes 13 6 29 0x36672445022301 :=
  shadow 0x36672445022301 true false 0x13340201 0x56 0xbcac9c8c7c6c453512 true [6]
    h.p3 (by decide +kernel)

theorem end5851 (h : Pending) : Excludes 13 6 29 0x145989576745130201 :=
  shadow 0x145989576745130201 true false 0x13340201 0x687856 0xbcac9c8c7c56 true [7]
    h.p3 (by decide +kernel)

theorem end5852 (h : Pending) : Excludes 13 6 29 0x388915576745022301 :=
  shadow 0x388915576745022301 false false 0x6376735452301 0 0xbcac9c8c57463c2613 false [3]
    h.p48 (by decide +kernel)

theorem end5853 (h : Pending) : Excludes 13 6 29 0x688916671545132301 :=
  shadow 0x688916671545132301 false false 0x3376735452301 0 0xbcac9c78574635241c02 false [1]
    h.p47 (by decide +kernel)

theorem end5854 (h : Pending) : Excludes 13 6 29 0x1889474656340201 :=
  shadow 0x1889474656340201 true false 0x13340201 0x6756 0xbcac9c6c4638 true [6]
    h.p3 (by decide +kernel)

theorem end5855 (h : Pending) : Excludes 13 6 29 0x1c672445022301 :=
  shadow 0x1c672445022301 false true 0x201 0x561334 0x67574737120c false [0]
    h.p0 (by decide +kernel)

theorem end5856 (h : Pending) : Excludes 13 6 29 0x35466745022301 :=
  shadow 0x35466745022301 false true 0x201 0x155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end5857 : Excludes 13 6 29 0x26671514132301 :=
  early ThreeLayers.validThirteen 0x26671514132301 0x671514132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end5858 : Excludes 13 6 29 0x5626466745022301 :=
  shadow 0x5626466745022301 false true 0x141545132301 0 0xbcac9c8c7c6c5c4c35251303 false [4]
    f29 (by decide +kernel)

theorem end5859 : Excludes 13 6 29 0x2c25576745022301 :=
  early ThreeLayers.validThirteen 0x2c25576745022301 0x25576745022301 0 (0x2c,0,2,false,[0,2]) (by decide +kernel)

theorem end5860 (h : Pending) : Excludes 13 6 29 0x4c474656340201 :=
  shadow 0x4c474656340201 false false 0x4541132301 0 0x7c6c573c27160c false [0]
    h.p11 (by decide +kernel)

theorem end5861 : Excludes 13 6 29 0x2778161545132301 :=
  early ThreeLayers.validThirteen 0x2778161545132301 0x78161545132301 0 (0x27,2,3,false,[1,2]) (by decide +kernel)

theorem end5862 (h : Pending) : Excludes 13 6 29 0x167bab397989671545132301 :=
  shadow 0x167bab397989671545132301 true false 0x16671335452301 0x7989 0xbc9c8a352402 true []
    h.p38 (by decide +kernel)

theorem end5863 (h : Pending) : Excludes 13 6 29 0x67bab397989671545132301 :=
  shadow 0x67bab397989671545132301 false true 0x201 0x6a9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5864 (h : Pending) : Excludes 13 6 29 0x167bab597989671545132301 :=
  shadow 0x167bab597989671545132301 true false 0x16671335452301 0x7989 0xbc9c8a352402 true []
    h.p38 (by decide +kernel)

theorem end5865 (h : Pending) : Excludes 13 6 29 0x163b7bab597989671545132301 :=
  shadow 0x163b7bab597989671545132301 true false 0x16671335452301 0x597989 0xbc9c8a352402 true []
    h.p38 (by decide +kernel)

theorem end5866 (h : Pending) : Excludes 13 6 29 0x4a5b7bab7989671545132301 :=
  shadow 0x4a5b7bab7989671545132301 false false 0x6a9a68785641132301 0x1a 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end5867 (h : Pending) : Excludes 13 6 29 0x4a5b7bab397989671545132301 :=
  shadow 0x4a5b7bab397989671545132301 false false 0x6a9a68785641132301 0x1a38 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end5868 (h : Pending) : Excludes 13 6 29 0x477bab597989671545132301 :=
  shadow 0x477bab597989671545132301 false false 0x6a9a68785641132301 0x18 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end5869 (h : Pending) : Excludes 13 6 29 0x1a3b7bab597989671545132301 :=
  shadow 0x1a3b7bab597989671545132301 false false 0x597989671545132301 0x3a7a 0xbcac1c false [1]
    h.p85 (by decide +kernel)

theorem end5870 (h : Pending) : Excludes 13 6 29 0x195b9bab8915576745132301 :=
  shadow 0x195b9bab8915576745132301 true false 0x177989671335452301 0x39 0xbc9c8a7c6a5c4a3c2a0a true [3]
    h.p81 (by decide +kernel)

theorem end5871 (h : Pending) : Excludes 13 6 29 0x175b7bab7989671545132301 :=
  shadow 0x175b7bab7989671545132301 true false 0x177989671335452301 0x93 0xbc59483c260a true [3]
    h.p81 (by decide +kernel)

theorem end5872 (h : Pending) : Excludes 13 6 29 0x195b9bab893715576745132301 :=
  shadow 0x195b9bab893715576745132301 true false 0x177989671335452301 0x39 0xbc9c8a7c6a4a352a0a true []
    h.p81 (by decide +kernel)

theorem end5873 (h : Pending) : Excludes 13 6 29 0x175b7bab397989671545132301 :=
  shadow 0x175b7bab397989671545132301 true false 0x177989671335452301 0x93 0xbc9c594835260a true []
    h.p81 (by decide +kernel)

theorem end5874 (h : Pending) : Excludes 13 6 29 0x177bab397989671545132301 :=
  shadow 0x177bab397989671545132301 true false 0x177989671335452301 0 0xbc9c594835260a true []
    h.p81 (by decide +kernel)

theorem end5875 (h : Pending) : Excludes 13 6 29 0x177bab597989671545132301 :=
  shadow 0x177bab597989671545132301 true false 0x177989671335452301 0x95 0xbc59483c260a true [3]
    h.p81 (by decide +kernel)

theorem end5876 (h : Pending) : Excludes 13 6 29 0x467bab597989671545132301 :=
  shadow 0x467bab597989671545132301 false false 0x6a9a68785641132301 0x18 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end5877 (h : Pending) : Excludes 13 6 29 0xa3b7bab597989671545132301 :=
  shadow 0xa3b7bab597989671545132301 false false 0x597989671545132301 0x3a7a 0xbcac0c false [0]
    h.p85 (by decide +kernel)

theorem end5878 (h : Pending) : Excludes 13 6 29 0x1a5b7bab7989671545132301 :=
  shadow 0x1a5b7bab7989671545132301 true false 0x16671335452301 0x379789 0xbc9c796a352402 true [9]
    h.p38 (by decide +kernel)

theorem end5879 (h : Pending) : Excludes 13 6 29 0x1a5b7bab397989671545132301 :=
  shadow 0x1a5b7bab397989671545132301 true false 0x16671335452301 0x379789 0xbc9c796a352402 true []
    h.p38 (by decide +kernel)

theorem end5881 (h : Pending) : Excludes 13 6 29 0x1c8915576745132301 :=
  shadow 0x1c8915576745132301 true false 0x161335452301 0x78 0x9c8c7c695c493c2909 true [3]
    h.p19 (by decide +kernel)

theorem end5882 (h : Pending) : Excludes 13 6 29 0x1c893715576745132301 :=
  shadow 0x1c893715576745132301 true false 0x161335452301 0x78 0x9c8c7c6949352909 true []
    h.p19 (by decide +kernel)

theorem end5883 (h : Pending) : Excludes 13 6 29 0x174a288a9a78144656340201 :=
  shadow 0x174a288a9a78144656340201 true false 0x161335452301 0x798907 0xbcac896757473727 true []
    h.p19 (by decide +kernel)

theorem end5884 (h : Pending) : Excludes 13 6 29 0x17684a288a9a78144656340201 :=
  shadow 0x17684a288a9a78144656340201 true false 0x161335452301 0x59798907 0xbcac896757473727 true []
    h.p19 (by decide +kernel)

theorem end5885 (h : Pending) : Excludes 13 6 29 0x5a9a78155614132301 :=
  shadow 0x5a9a78155614132301 true false 0x155614132301 0x78 0xbcac true [10]
    h.p31 (by decide +kernel)

theorem end5886 (h : Pending) : Excludes 13 6 29 0x5c78155614132301 :=
  shadow 0x5c78155614132301 false false 0x4541132301 0x67 0x78685c4c1c false [1]
    h.p11 (by decide +kernel)

theorem end5887 (h : Pending) : Excludes 13 6 29 0x5889576745130201 :=
  shadow 0x5889576745130201 false false 0x201 0x57674513 0xbcac9c8c5c false [5]
    h.p0 (by decide +kernel)

theorem end5890 (h : Pending) : Excludes 13 6 29 0x689671545132301 :=
  shadow 0x689671545132301 false true 0x201 0x78562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end5892 (h : Pending) : Excludes 13 6 29 0x173b7bab597989671545132301 :=
  shadow 0x173b7bab597989671545132301 true false 0x177989671335452301 0x95 0xbc5948260a true []
    h.p81 (by decide +kernel)

theorem end5893 (h : Pending) : Excludes 13 6 29 0x688925576745130201 :=
  shadow 0x688925576745130201 false false 0x201 0x7825564513 0xbcac9c8c7c6c false [6]
    h.p0 (by decide +kernel)

theorem end5894 (h : Pending) : Excludes 13 6 29 0x498915576745022301 :=
  shadow 0x498915576745022301 false true 0x32301 0x82276745 0xbcac9c453524180c false [0]
    h.p1 (by decide +kernel)

theorem end5895 (h : Pending) : Excludes 13 6 29 0x1c6968785614132301 :=
  shadow 0x1c6968785614132301 true false 0x5114132301 0x7867 0x9c8c675915 true [8]
    h.p15 (by decide +kernel)

theorem end5896 (h : Pending) : Excludes 13 6 29 0x1c693868785614132301 :=
  shadow 0x1c693868785614132301 true false 0x5114132301 0x7867 0x9c8c675915 true []
    h.p15 (by decide +kernel)

theorem end5897 (h : Pending) : Excludes 13 6 29 0x9a89671514132301 :=
  shadow 0x9a89671514132301 true false 0x5114132301 0x67 0xbcac15 true [10]
    h.p15 (by decide +kernel)

theorem end5898 (h : Pending) : Excludes 13 6 29 0x6989671514132301 :=
  shadow 0x6989671514132301 true false 0x5114132301 0x67 0xbcac9c15 true [9]
    h.p15 (by decide +kernel)

theorem end5899 (h : Pending) : Excludes 13 6 29 0x577814465634120201 :=
  shadow 0x577814465634120201 false false 0x201 0x6714453412 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5900 : Excludes 13 6 29 0x2989671514132301 :=
  early ThreeLayers.validThirteen 0x2989671514132301 0x89671514132301 0 (0x29,2,3,false,[1,2]) (by decide +kernel)

theorem end5901 : Excludes 13 6 29 0x2c671514132301 :=
  early ThreeLayers.validThirteen 0x2c671514132301 0x671514132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end5902 (h : Pending) : Excludes 13 6 29 0x5778144656340201 :=
  shadow 0x5778144656340201 false false 0x201 0x67144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5903 (h : Pending) : Excludes 13 6 29 0x4c15576745022301 :=
  shadow 0x4c15576745022301 false false 0x201 0x71165634 0x67574c3423170c false [0]
    h.p0 (by decide +kernel)

theorem end5904 (h : Pending) : Excludes 13 6 29 0x29896745022301 :=
  shadow 0x29896745022301 false true 0x32301 0x6745 0xbcac9c23180c false [0]
    h.p1 (by decide +kernel)

theorem end5905 (h : Pending) : Excludes 13 6 29 0x29599bab89576745022301 :=
  shadow 0x29599bab89576745022301 true false 0x577989672545022301 0 0xbc9c8a7c6a4a true [7]
    h.p107 (by decide +kernel)

theorem end5906 (h : Pending) : Excludes 13 6 29 0x2a9a58576745022301 :=
  shadow 0x2a9a58576745022301 false true 0x32301 0x58576745 0xbcac23190c false [0]
    h.p1 (by decide +kernel)

theorem end5907 (h : Pending) : Excludes 13 6 29 0x295889576745022301 :=
  shadow 0x295889576745022301 false true 0x32301 0x51576745 0xbcac9c23180c false [0]
    h.p1 (by decide +kernel)

theorem end5908 : Excludes 13 6 29 0x289a58576745022301 :=
  shadow 0x289a58576745022301 false false 0x455614132301 0x78 0xbcac9c897c6c594c3624190c false [0]
    f26 (by decide +kernel)

theorem end5909 (h : Pending) : Excludes 13 6 29 0x6c26466745022301 :=
  shadow 0x6c26466745022301 false true 0x611545132301 0 0x7c675c3425170c false [0]
    h.p27 (by decide +kernel)

theorem end5911 : Excludes 13 6 29 0x3626466745022301 :=
  shadow 0x3626466745022301 false true 0x141545132301 0 0xbcac9c8c7c5c3425160c false [0]
    f29 (by decide +kernel)

theorem end5912 (h : Pending) : Excludes 13 6 29 0x265989576745022301 :=
  shadow 0x265989576745022301 false true 0x201 0x2878355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end5913 (h : Pending) : Excludes 13 6 29 0x577989672445022301 :=
  shadow 0x577989672445022301 false false 0x6376735452301 0 0xbcac9c8c6c5846382c180c false [0]
    h.p48 (by decide +kernel)

theorem end5914 (h : Pending) : Excludes 13 6 29 0x9c5c5b9bab8925576745022301 :=
  shadow 0x9c5c5b9bab8925576745022301 true false 0x9bab89576745022301 0x5b25 0 true [12]
    h.p108 (by decide +kernel)

theorem end5915 (h : Pending) : Excludes 13 6 29 0x2bab5989576745022301 :=
  shadow 0x2bab5989576745022301 false true 0x32301 0x5989576745 0xbc231a0c false [0]
    h.p1 (by decide +kernel)

theorem end5916 (h : Pending) : Excludes 13 6 29 0x586b6a8a9a78462445022301 :=
  shadow 0x586b6a8a9a78462445022301 false false 0x6376735452301 0x898568 0xbc9c8c7c685a463a2c1a0c false [0]
    h.p48 (by decide +kernel)

theorem end5917 (h : Pending) : Excludes 13 6 29 0x588a9a78462445022301 :=
  shadow 0x588a9a78462445022301 false false 0x6376735452301 0x68 0xbcac9c8c7c685946392c190c false [0]
    h.p48 (by decide +kernel)

theorem end5918 : Excludes 13 6 29 0x58566a8a9a78462445022301 :=
  shadow 0x58566a8a9a78462445022301 false false 0x36344868785624022301 0 0xbcac8c796c594c392c190c false [0]
    f115 (by decide +kernel)

theorem end5919 (h : Pending) : Excludes 13 6 29 0x2c5989576745022301 :=
  shadow 0x2c5989576745022301 false false 0x201 0x4878465634 0x8979695949392c190c false [0]
    h.p0 (by decide +kernel)

theorem end5920 (h : Pending) : Excludes 13 6 29 0x688a9a78462445022301 :=
  shadow 0x688a9a78462445022301 false false 0x4668785624022301 0 0xbcac8c796c594c392c190c false [0]
    h.p75 (by decide +kernel)

theorem end5921 (h : Pending) : Excludes 13 6 29 0x686a8a9a78462445022301 :=
  shadow 0x686a8a9a78462445022301 false false 0x464868785624022301 0 0xbcac8c796c594c392c190c false [0]
    h.p87 (by decide +kernel)

theorem end5922 (h : Pending) : Excludes 13 6 29 0x586a8a9a78462445022301 :=
  shadow 0x586a8a9a78462445022301 false false 0x6376735452301 0x8568 0xbcac9c8c7c685946392c190c false [0]
    h.p48 (by decide +kernel)

theorem end5923 : Excludes 13 6 29 0x8b6b6a8a9a78462445022301 :=
  shadow 0x8b6b6a8a9a78462445022301 false false 0x69494868785624022301 0 0xbcac9a8c7a6c5a4c3a2c1a0c false [0]
    f118 (by decide +kernel)

theorem end5924 : Excludes 13 6 29 0x599bab8925576745022301 :=
  shadow 0x599bab8925576745022301 false false 0x377989670335452301 0 0xbcac9a8c7a6c5a4c3a2c1a0c false [0]
    f106 (by decide +kernel)

theorem end5925 (h : Pending) : Excludes 13 6 29 0x5c477989672445022301 :=
  shadow 0x5c477989672445022301 false true 0x201 0x166878563134 0x89796959493423190c false [0]
    h.p0 (by decide +kernel)

theorem end5926 : Excludes 13 6 29 0x458925576745022301 :=
  early ThreeLayers.validThirteen 0x458925576745022301 0x8925576745022301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end5928 (h : Pending) : Excludes 13 6 29 0x58477989672445022301 :=
  shadow 0x58477989672445022301 false true 0x32301 0x1772674145 0xbcac9c8c483524180c false [0]
    h.p1 (by decide +kernel)

theorem end5930 : Excludes 13 6 29 0x595b9bab8925576745022301 :=
  shadow 0x595b9bab8925576745022301 false false 0x37397989670335452301 0 0xbcac9a8c7a6c5a4c3a2c1a0c false [0]
    f124 (by decide +kernel)

theorem end5931 : Excludes 13 6 29 0x358925576745022301 :=
  shadow 0x358925576745022301 false false 0x360335452301 0x78 0xbcac9c8c7c6c564c2c0c false [0]
    f20 (by decide +kernel)

theorem end5932 : Excludes 13 6 29 0x5c8925576745022301 :=
  shadow 0x5c8925576745022301 false false 0x360335452301 0x78 0x89796c594c392c190c false [0]
    f20 (by decide +kernel)

theorem end5933 (h : Pending) : Excludes 13 6 29 0x5c78462445022301 :=
  shadow 0x5c78462445022301 false true 0x201 0x67153134 0x786858483423180c false [0]
    h.p0 (by decide +kernel)

theorem end5934 (h : Pending) : Excludes 13 6 29 0x2c6745022301 :=
  shadow 0x2c6745022301 false false 0x201 0x5634 0x675747372c170c false [0]
    h.p0 (by decide +kernel)

theorem end5935 (h : Pending) : Excludes 13 6 29 0x5c46672445022301 :=
  shadow 0x5c46672445022301 false true 0x201 0x15563134 0x6757473423170c false [0]
    h.p0 (by decide +kernel)

theorem end5937 (h : Pending) : Excludes 13 6 29 0x4c25576745022301 :=
  shadow 0x4c25576745022301 false false 0x201 0x31165634 0x67574c3423170c false [0]
    h.p0 (by decide +kernel)

theorem end5938 (h : Pending) : Excludes 13 6 29 0x56672445022301 :=
  shadow 0x56672445022301 false true 0x32301 0x4145 0xbcac9c8c7c6c463524160c false [0]
    h.p1 (by decide +kernel)

theorem end5940 (h : Pending) : Excludes 13 6 29 0x9c8925576745022301 :=
  shadow 0x9c8925576745022301 false true 0x201 0x3668785634 0x89786756453423190c false [0]
    h.p0 (by decide +kernel)

theorem end5941 (h : Pending) : Excludes 13 6 29 0x498925576745022301 :=
  shadow 0x498925576745022301 false true 0x32301 0x42276745 0xbcac9c453524180c false [0]
    h.p1 (by decide +kernel)

theorem end5942 (h : Pending) : Excludes 13 6 29 0x255989576745022301 :=
  shadow 0x255989576745022301 false false 0x3376735452301 0 0xbcac9c8c786c584c382c180c false [0]
    h.p47 (by decide +kernel)

theorem end5943 (h : Pending) : Excludes 13 6 29 0x2c58576745022301 :=
  shadow 0x2c58576745022301 false false 0x201 0x47465634 0x78685848382c180c false [0]
    h.p0 (by decide +kernel)

theorem end5944 (h : Pending) : Excludes 13 6 29 0x2658576745022301 :=
  shadow 0x2658576745022301 false true 0x32301 0x466745 0xbcac9c8c5745372c1504 false [2]
    h.p1 (by decide +kernel)

theorem end5945 (h : Pending) : Excludes 13 6 29 0x5c672445022301 :=
  shadow 0x5c672445022301 false true 0x201 0x563134 0x6757473423170c false [0]
    h.p0 (by decide +kernel)

theorem end5947 (h : Pending) : Excludes 13 6 29 0x3678462445022301 :=
  shadow 0x3678462445022301 true false 0x2445131201 0x67 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end5948 (h : Pending) : Excludes 13 6 29 0x6c78462445022301 :=
  shadow 0x6c78462445022301 false true 0x4541132301 0x67 0x8c7c6c5c483c23180c false [0]
    h.p11 (by decide +kernel)

theorem end5950 : Excludes 13 6 29 0x37477989672445022301 :=
  shadow 0x37477989672445022301 false true 0x8225576745022301 0 0xbcac9c7856453727140c false [0]
    f76 (by decide +kernel)

theorem end5951 : Excludes 13 6 29 0x7c477989672445022301 :=
  shadow 0x7c477989672445022301 false true 0x8225576745022301 0 0x9c896956453427190c false [0]
    f76 (by decide +kernel)

theorem end5952 : Excludes 13 6 29 0x67477989672445022301 :=
  early ThreeLayers.validThirteen 0x67477989672445022301 0x477989672445022301 0 (0x67,24,24,true,[9]) (by decide +kernel)

theorem end5953 : Excludes 13 6 29 0x498947672445022301 :=
  shadow 0x498947672445022301 false true 0x36670335452301 0 0xbcac9c8c7c6856463525180c false [0]
    f42 (by decide +kernel)

theorem end5955 (h : Pending) : Excludes 13 6 29 0x8c78462445022301 :=
  shadow 0x8c78462445022301 false true 0x201 0x57355634 0x786756453423180c false [0]
    h.p0 (by decide +kernel)

theorem end5956 : Excludes 13 6 29 0x4878462445022301 :=
  shadow 0x4878462445022301 false true 0x455614132301 0 0xbcac9c8c675c453c23170c false [0]
    f26 (by decide +kernel)

theorem end5957 : Excludes 13 6 29 0x4c47672445022301 :=
  shadow 0x4c47672445022301 false true 0x360335452301 0 0x7c6756463525170c false [0]
    f20 (by decide +kernel)

theorem end5958 (h : Pending) : Excludes 13 6 29 0x6c46672445022301 :=
  shadow 0x6c46672445022301 false true 0x611545132301 0 0x7c675c453c23170c false [0]
    h.p27 (by decide +kernel)

theorem end5960 (h : Pending) : Excludes 13 6 29 0x1646672445022301 :=
  shadow 0x1646672445022301 false true 0x611545132301 0 0xbcac9c8c7c5c453c230c false [0]
    h.p27 (by decide +kernel)

theorem end5961 : Excludes 13 6 29 0x4c462445022301 :=
  shadow 0x4c462445022301 false true 0x5414132301 0 0x5c3c23160c false [0]
    f12 (by decide +kernel)

theorem end5963 (h : Pending) : Excludes 13 6 29 0x5a9a48784656340201 :=
  shadow 0x5a9a48784656340201 false false 0x201 0x8947674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5964 (h : Pending) : Excludes 13 6 29 0x8a8925576745130201 :=
  shadow 0x8a8925576745130201 false true 0x32301 0x25576745 0xbcac9c8c03 false [8]
    h.p1 (by decide +kernel)

theorem end5965 (h : Pending) : Excludes 13 6 29 0xac9a48784656340201 :=
  shadow 0xac9a48784656340201 false true 0x201 0x4878465634 0x2a190c false [0]
    h.p0 (by decide +kernel)

theorem end5966 (h : Pending) : Excludes 13 6 29 0x7c7814465634120201 :=
  shadow 0x7c7814465634120201 false false 0x201 0x3668785634 0x8c7c6857463524130c false [0]
    h.p0 (by decide +kernel)

theorem end5967 : Excludes 13 6 29 0x1c78161545132301 :=
  early ThreeLayers.validThirteen 0x1c78161545132301 0x78161545132301 0 (0x1c,0,1,false,[0,1]) (by decide +kernel)

theorem end5968 : Excludes 13 6 29 0x799bab89474656340201 :=
  shadow 0x799bab89474656340201 false false 0x4668785614132301 0 0xbcac9c8a796c5a493c2a190c false [0]
    f71 (by decide +kernel)

theorem end5969 (h : Pending) : Excludes 13 6 29 0x5c48784656340201 :=
  shadow 0x5c48784656340201 false false 0x201 0x46564134 0x8c7c675c28170c false [0]
    h.p0 (by decide +kernel)

theorem end5970 (h : Pending) : Excludes 13 6 29 0x7c78144656340201 :=
  shadow 0x7c78144656340201 false false 0x201 0x74465634 0x8c7c28170c false [0]
    h.p0 (by decide +kernel)

theorem end5971 : Excludes 13 6 29 0x8c488a9a784656340201 :=
  shadow 0x8c488a9a784656340201 false false 0x8515576745132301 0 0xac9c796c5a493c2a190c false [0]
    f73 (by decide +kernel)

theorem end5972 : Excludes 13 6 29 0x3789474656340201 :=
  early ThreeLayers.validThirteen 0x3789474656340201 0x89474656340201 0 (0x37,21,21,true,[6]) (by decide +kernel)

theorem end5973 : Excludes 13 6 29 0x78488a9a784656340201 :=
  early ThreeLayers.validThirteen 0x78488a9a784656340201 0x488a9a784656340201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end5974 (h : Pending) : Excludes 13 6 29 0x8a8967161545132301 :=
  shadow 0x8a8967161545132301 false false 0x17671545132301 0 0xbcac9c8c false [8]
    h.p52 (by decide +kernel)

theorem end5975 : Excludes 13 6 29 0x288967161545132301 :=
  early ThreeLayers.validThirteen 0x288967161545132301 0x8967161545132301 0 (0x28,2,3,false,[1,2]) (by decide +kernel)

theorem end5976 (h : Pending) : Excludes 13 6 29 0x9b9a786745341201 :=
  shadow 0x9b9a786745341201 false true 0x201 0x78674534 0xbcac9c1201 false [9]
    h.p0 (by decide +kernel)

theorem end5977 (h : Pending) : Excludes 13 6 29 0x3658576745022301 :=
  shadow 0x3658576745022301 false true 0x32301 0x565245 0xbcac9c8c6c27170c false [0]
    h.p1 (by decide +kernel)

theorem end5978 (h : Pending) : Excludes 13 6 29 0x79785624130201 :=
  shadow 0x79785624130201 false true 0x32301 0x5624 0xbcac9c8c7c03 false [7]
    h.p1 (by decide +kernel)

theorem end5979 (h : Pending) : Excludes 13 6 29 0x25785624130201 :=
  shadow 0x25785624130201 false false 0x201 0x674513 0xbcac9c8c7c6c5c4c2c false [2]
    h.p0 (by decide +kernel)

theorem end5981 (h : Pending) : Excludes 13 6 29 0x25785614132301 :=
  shadow 0x25785614132301 false true 0x32301 0x6745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end5983 (h : Pending) : Excludes 13 6 29 0x8a893715576745132301 :=
  shadow 0x8a893715576745132301 false false 0x37576745132301 0x15 0xbcac9c8c false [8]
    h.p53 (by decide +kernel)

theorem end5984 (h : Pending) : Excludes 13 6 29 0x688915576745132301 :=
  shadow 0x688915576745132301 false true 0x201 0x7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end5985 (h : Pending) : Excludes 13 6 29 0x889474656341201 :=
  shadow 0x889474656341201 false true 0x201 0x47465634 0xbcac9c8c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end5986 (h : Pending) : Excludes 13 6 29 0x5989474656340201 :=
  shadow 0x5989474656340201 false false 0x201 0x78464534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end5987 (h : Pending) : Excludes 13 6 29 0x8893715576745132301 :=
  shadow 0x8893715576745132301 false false 0x37576745132301 0x15 0xbcac9c8c0c false [0]
    h.p53 (by decide +kernel)

theorem end5988 (h : Pending) : Excludes 13 6 29 0x9c89474656340201 :=
  shadow 0x9c89474656340201 false true 0x201 0x47465634 0x29180c false [0]
    h.p0 (by decide +kernel)

theorem end5989 : Excludes 13 6 29 0x7c89474656340201 :=
  shadow 0x7c89474656340201 false false 0x5414132301 0x67 0x8c796c59483c29180c false [0]
    f12 (by decide +kernel)

theorem end5990 (h : Pending) : Excludes 13 6 29 0x8a896745341201 :=
  shadow 0x8a896745341201 false true 0x201 0x674534 0xbcac9c8c1201 false [8]
    h.p0 (by decide +kernel)

theorem end5991 : Excludes 13 6 29 0x7889474656340201 :=
  shadow 0x7889474656340201 false false 0x455614132301 0 0xbcac9c6c58473c28170c false [0]
    f26 (by decide +kernel)

theorem end5992 (h : Pending) : Excludes 13 6 29 0x6896745341201 :=
  shadow 0x6896745341201 false true 0x201 0x785634 0xbcac9c8c7c6c5c24130c false [0]
    h.p0 (by decide +kernel)

theorem end5993 (h : Pending) : Excludes 13 6 29 0x5c474656340201 :=
  shadow 0x5c474656340201 false false 0x201 0x454134 0x7c5c27160c false [0]
    h.p0 (by decide +kernel)

theorem end5994 (h : Pending) : Excludes 13 6 29 0x8c7856340201 :=
  shadow 0x8c7856340201 false true 0x201 0x5634 0x28170c false [0]
    h.p0 (by decide +kernel)

theorem end5995 (h : Pending) : Excludes 13 6 29 0x477856340201 :=
  shadow 0x477856340201 false false 0x201 0x5634 0xbcac9c8c7c4c false [4]
    h.p0 (by decide +kernel)

theorem end5996 (h : Pending) : Excludes 13 6 29 0x1c6745022301 :=
  shadow 0x1c6745022301 false true 0x201 0x5634 0x67574737120c false [0]
    h.p0 (by decide +kernel)

theorem end5998 (h : Pending) : Excludes 13 6 29 0x166745130201 :=
  shadow 0x166745130201 false true 0x32301 0x45 0xbcac9c8c7c6c1c03 false [1]
    h.p1 (by decide +kernel)

theorem end5999 (h : Pending) : Excludes 13 6 29 0x5c56340201 :=
  shadow 0x5c56340201 false false 0x201 0x34 0x6c5c26150c false [0]
    h.p0 (by decide +kernel)

theorem end6000 (h : Pending) : Excludes 13 6 29 0x1a7bab397989671545132301 :=
  shadow 0x1a7bab397989671545132301 true false 0x16671335452301 0x9789 0xbc9c796a352402 true []
    h.p38 (by decide +kernel)

theorem end6001 (h : Pending) : Excludes 13 6 29 0x277bab597989671545132301 :=
  shadow 0x277bab597989671545132301 true false 0x16671335452301 0x957989 0xbc6759483c27170a true [3]
    h.p38 (by decide +kernel)

theorem end6002 (h : Pending) : Excludes 13 6 29 0xa7bab397989671545132301 :=
  shadow 0xa7bab397989671545132301 false false 0x37576745132301 0x5a1989 0xbcac796859480c false [0]
    h.p53 (by decide +kernel)

theorem end6003 (h : Pending) : Excludes 13 6 29 0x1a7bab597989671545132301 :=
  shadow 0x1a7bab597989671545132301 false false 0x597989671545132301 0x7a 0xbcac1c false [1]
    h.p85 (by decide +kernel)

theorem end6004 (h : Pending) : Excludes 13 6 29 0x165b7bab7989671545132301 :=
  shadow 0x165b7bab7989671545132301 true false 0x16671335452301 0x397989 0xbc9c8a352402 true [9]
    h.p38 (by decide +kernel)

theorem end6005 (h : Pending) : Excludes 13 6 29 0x63b7bab597989671545132301 :=
  shadow 0x63b7bab597989671545132301 false true 0x201 0xa6a9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6006 (h : Pending) : Excludes 13 6 29 0x4a7bab597989671545132301 :=
  shadow 0x4a7bab597989671545132301 false false 0x597989671545132301 0x7a 0xbcac4c false [4]
    h.p85 (by decide +kernel)

theorem end6007 (h : Pending) : Excludes 13 6 29 0x165b7bab397989671545132301 :=
  shadow 0x165b7bab397989671545132301 true false 0x16671335452301 0x397989 0xbc9c8a352402 true []
    h.p38 (by decide +kernel)

theorem end6008 (h : Pending) : Excludes 13 6 29 0x67bab597989671545132301 :=
  shadow 0x67bab597989671545132301 false true 0x201 0x6a9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6009 (h : Pending) : Excludes 13 6 29 0x65b7bab7989671545132301 :=
  shadow 0x65b7bab7989671545132301 false true 0x201 0x4a6a9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6010 (h : Pending) : Excludes 13 6 29 0x4a7bab397989671545132301 :=
  shadow 0x4a7bab397989671545132301 false false 0x6a9a68785641132301 0x38 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end6011 (h : Pending) : Excludes 13 6 29 0xa7bab597989671545132301 :=
  shadow 0xa7bab597989671545132301 false false 0x597989671545132301 0x7a 0xbcac0c false [0]
    h.p85 (by decide +kernel)

theorem end6012 (h : Pending) : Excludes 13 6 29 0x465b7bab7989671545132301 :=
  shadow 0x465b7bab7989671545132301 false false 0x6a9a68785641132301 0x1a 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end6013 (h : Pending) : Excludes 13 6 29 0xa5b7bab397989671545132301 :=
  shadow 0xa5b7bab397989671545132301 false false 0x37576745132301 0x9a5a1989 0xbcac796859480c false [0]
    h.p53 (by decide +kernel)

theorem end6014 (h : Pending) : Excludes 13 6 29 0x6a7bab397989671545132301 :=
  shadow 0x6a7bab397989671545132301 false false 0x37576745132301 0x5a1989 0xbcac8c796c5948 false [6]
    h.p53 (by decide +kernel)

theorem end6015 (h : Pending) : Excludes 13 6 29 0x47bab597989671545132301 :=
  shadow 0x47bab597989671545132301 false false 0x6a9a68785641132301 0x18 0xbcac9c8c7c6c5c4c140c false [0]
    h.p83 (by decide +kernel)

theorem end6016 (h : Pending) : Excludes 13 6 29 0x6a3b7bab597989671545132301 :=
  shadow 0x6a3b7bab597989671545132301 false false 0x597989671545132301 0x3a7a 0xbcac6c false [6]
    h.p85 (by decide +kernel)

theorem end6017 (h : Pending) : Excludes 13 6 29 0x45b7bab7989671545132301 :=
  shadow 0x45b7bab7989671545132301 false false 0x6a9a68785641132301 0x1a 0xbcac9c8c7c6c5c4c140c false [0]
    h.p83 (by decide +kernel)

theorem end6018 (h : Pending) : Excludes 13 6 29 0x6a5b7bab397989671545132301 :=
  shadow 0x6a5b7bab397989671545132301 false false 0x37576745132301 0x9a5a1989 0xbcac8c796c5948 false [6]
    h.p53 (by decide +kernel)

theorem end6019 (h : Pending) : Excludes 13 6 29 0x5c4a288a9a78144656340201 :=
  shadow 0x5c4a288a9a78144656340201 false false 0x201 0x49a7798967544134 0xac9c8c7c6c5c2a150c false [0]
    h.p0 (by decide +kernel)

theorem end6020 (h : Pending) : Excludes 13 6 29 0x1c4a288a9a78144656340201 :=
  shadow 0x1c4a288a9a78144656340201 true false 0x161335452301 0x3a8a9a78 0x8c6858483828 true [8]
    h.p19 (by decide +kernel)

theorem end6021 (h : Pending) : Excludes 13 6 29 0x1c684a288a9a78144656340201 :=
  shadow 0x1c684a288a9a78144656340201 true false 0x161335452301 0x3a8a9a78 0x8c6858483828 true []
    h.p19 (by decide +kernel)

theorem end6022 (h : Pending) : Excludes 13 6 29 0x685b9bab8915576745132301 :=
  shadow 0x685b9bab8915576745132301 false true 0x201 0x2a8a9a7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6023 (h : Pending) : Excludes 13 6 29 0xa5b9bab893715576745132301 :=
  shadow 0xa5b9bab893715576745132301 false false 0x37576745132301 0x5a9a8915 0xbcac0c false [0]
    h.p53 (by decide +kernel)

theorem end6024 (h : Pending) : Excludes 13 6 29 0xa3b9bab893715576745132301 :=
  shadow 0xa3b9bab893715576745132301 false false 0x37576745132301 0x3a9a8915 0xbcac0c false [0]
    h.p53 (by decide +kernel)

theorem end6025 (h : Pending) : Excludes 13 6 29 0x5b3cacbc9a3868785614132301 :=
  shadow 0x5b3cacbc9a3868785614132301 false false 0x37576745132301 0x3bab9a18 0xbc8c7c6c5c48 false [5]
    h.p53 (by decide +kernel)

theorem end6026 (h : Pending) : Excludes 13 6 29 0xc3b7bab597989671545132301 :=
  shadow 0xc3b7bab597989671545132301 false true 0x201 0xa6a9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6027 (h : Pending) : Excludes 13 6 29 0x574a288a9a78144656340201 :=
  shadow 0x574a288a9a78144656340201 false false 0x201 0x4927798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end6028 (h : Pending) : Excludes 13 6 29 0x4bbc684a288a9a78144656340201 :=
  shadow 0x4bbc684a288a9a78144656340201 false false 0x201 0x684a288a9a7814465634 0xbc4c false [4]
    h.p0 (by decide +kernel)

theorem end6029 (h : Pending) : Excludes 13 6 29 0x57684a288a9a78144656340201 :=
  shadow 0x57684a288a9a78144656340201 false false 0x201 0x574927798967144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end6030 (h : Pending) : Excludes 13 6 29 0x234a288a9a78144656340201 :=
  shadow 0x234a288a9a78144656340201 true false 0x16671335452301 0x7989 0xbcac89695845362717 true []
    h.p38 (by decide +kernel)

theorem end6031 (h : Pending) : Excludes 13 6 29 0xac3b7bab597989671545132301 :=
  shadow 0xac3b7bab597989671545132301 false false 0x597989671545132301 0x3a7a 0xbcac false [10]
    h.p85 (by decide +kernel)

theorem end6032 (h : Pending) : Excludes 13 6 29 0x4a3b7bab597989671545132301 :=
  shadow 0x4a3b7bab597989671545132301 false false 0x6a9a68785641132301 0x3a18 0xbcac9c8c7c6c5c4c14 false [4]
    h.p83 (by decide +kernel)

theorem end6033 (h : Pending) : Excludes 13 6 29 0x7c4a288a9a78144656340201 :=
  shadow 0x7c4a288a9a78144656340201 false false 0x201 0x49a1198974465634 0xac9c8c7c2a170c false [0]
    h.p0 (by decide +kernel)

theorem end6034 (h : Pending) : Excludes 13 6 29 0x7c684a288a9a78144656340201 :=
  shadow 0x7c684a288a9a78144656340201 false false 0x201 0x6149a1198974465634 0xac9c8c7c2a170c false [0]
    h.p0 (by decide +kernel)

theorem end6035 (h : Pending) : Excludes 13 6 29 0x65b7bab397989671545132301 :=
  shadow 0x65b7bab397989671545132301 false true 0x201 0x4a6a9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6036 (h : Pending) : Excludes 13 6 29 0x2c4a288a9a78144656340201 :=
  shadow 0x2c4a288a9a78144656340201 true false 0x161335452301 0x8a9a78 0xac786a5945372818 true []
    h.p19 (by decide +kernel)

theorem end6037 (h : Pending) : Excludes 13 6 29 0x8c4a8a9a78144656340201 :=
  shadow 0x8c4a8a9a78144656340201 true false 0x78671335452301 9 0xac8a7a6959493929 true []
    h.p46 (by decide +kernel)

theorem end6042 (h : Pending) : Excludes 13 6 29 0x453a6aacbc9a68785614132301 :=
  shadow 0x453a6aacbc9a68785614132301 true false 0x9bab89576745132301 0x3959 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end6043 (h : Pending) : Excludes 13 6 29 0x458c3a6aacbc9a68785614132301 :=
  shadow 0x458c3a6aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b3959 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end6044 (h : Pending) : Excludes 13 6 29 0x456a3cacbc9a3868785614132301 :=
  shadow 0x456a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x593b37 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end6045 (h : Pending) : Excludes 13 6 29 0x463a6aacbc9a68785614132301 :=
  shadow 0x463a6aacbc9a68785614132301 true false 0x9bab89576745132301 0x3959 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end6047 (h : Pending) : Excludes 13 6 29 0x466a3cacbc9a3868785614132301 :=
  shadow 0x466a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x593b37 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end6048 (h : Pending) : Excludes 13 6 29 0x468c3a6aacbc9a68785614132301 :=
  shadow 0x468c3a6aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b3959 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end6049 (h : Pending) : Excludes 13 6 29 0x155b9bab8925576745022301 :=
  shadow 0x155b9bab8925576745022301 true false 0x158925576745022301 0 0xbc8a true []
    h.p104 (by decide +kernel)

theorem end6050 (h : Pending) : Excludes 13 6 29 0x244a8a9a78144656340201 :=
  shadow 0x244a8a9a78144656340201 true false 0x3545132301 0x798967 0xbcac7869584536231704 true []
    h.p63 (by decide +kernel)

theorem end6051 : Excludes 13 6 29 0x395b1cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x395b1cbc8c6b6a8a9a78462445022301 0x5b1cbc8c6b6a8a9a78462445022301 0 (0x39,23,23,false,[]) (by decide +kernel)

theorem end6052 (h : Pending) : Excludes 13 6 29 0x34bc9a3868785614132301 :=
  shadow 0x34bc9a3868785614132301 true false 0x624656341201 0x9a78 0xac9b8c7b6b564b362b0b true []
    h.p59 (by decide +kernel)

theorem end6053 : Excludes 13 6 29 0x3b6b6a8a9a78462445022301 :=
  shadow 0x3b6b6a8a9a78462445022301 false false 0xa9494868785624022301 0 0xbcac9a8c7a6c5a4c3a2c0c false [0]
    f117 (by decide +kernel)

theorem end6054 (h : Pending) : Excludes 13 6 29 0x6c3b9bab893715576745132301 :=
  shadow 0x6c3b9bab893715576745132301 false true 0x201 0x6a8a9a786042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6055 (h : Pending) : Excludes 13 6 29 0x63cacbc9a3868785614132301 :=
  shadow 0x63cacbc9a3868785614132301 true false 0x144656341201 0x6a8a9a78 0xac9b8c7b6b564b362b01 true []
    h.p22 (by decide +kernel)

theorem end6056 : Excludes 13 6 29 0x43a6aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x43a6aacbc9a68785614132301 0x3a6aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end6057 : Excludes 13 6 29 0x46a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x46a3cacbc9a3868785614132301 0x6a3cacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end6058 : Excludes 13 6 29 0x48c3a6aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x48c3a6aacbc9a68785614132301 0x8c3a6aacbc9a68785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end6059 (h : Pending) : Excludes 13 6 29 0x1cbc8a9a78465634120201 :=
  shadow 0x1cbc8a9a78465634120201 false true 0x32301 0x9bab89576745 0xab9a897867564534130c false [0]
    h.p1 (by decide +kernel)

theorem end6061 (h : Pending) : Excludes 13 6 29 0x6cbc6a8a9a784656341201 :=
  shadow 0x6cbc6a8a9a784656341201 true false 0x3545132301 0x9a7867 0xbcac9b8b7b6b594a3b281706 true []
    h.p63 (by decide +kernel)

theorem end6062 (h : Pending) : Excludes 13 6 29 0xcbc8a9a784656341201 :=
  shadow 0xcbc8a9a784656341201 true false 0x9a785624130201 0x8a 0x6c463b23 true [6]
    h.p51 (by decide +kernel)

theorem end6063 (h : Pending) : Excludes 13 6 29 0xcbc6a8a9a784656341201 :=
  shadow 0xcbc6a8a9a784656341201 true false 0x9a785624130201 0x8a 0xac6a463b23 true []
    h.p51 (by decide +kernel)

theorem end6064 (h : Pending) : Excludes 13 6 29 0x16bc6a8a9a784656341201 :=
  shadow 0x16bc6a8a9a784656341201 false false 0x37576745132301 0xab89 0xbcac897c68594c38291c08 false [1]
    h.p53 (by decide +kernel)

theorem end6066 (h : Pending) : Excludes 13 6 29 0x288cacbc9a68785614132301 :=
  shadow 0x288cacbc9a68785614132301 false false 0x37576745132301 0x9b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end6067 (h : Pending) : Excludes 13 6 29 0x188cacbc9a68785614132301 :=
  shadow 0x188cacbc9a68785614132301 false false 0x37576745132301 0x9bab89 0xbcab8b7a6c58493b2a1c08 false [1]
    h.p53 (by decide +kernel)

theorem end6069 : Excludes 13 6 29 0x23acbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x23acbc9a3868785614132301 0xacbc9a3868785614132301 0 (0x23,21,21,false,[]) (by decide +kernel)

theorem end6072 (h : Pending) : Excludes 13 6 29 0x233cacbc9a3868785614132301 :=
  shadow 0x233cacbc9a3868785614132301 false true 0x32301 0xb9bab8907576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end6073 (h : Pending) : Excludes 13 6 29 0x133cacbc9a3868785614132301 :=
  shadow 0x133cacbc9a3868785614132301 false false 0x37576745132301 0x3b9bab89 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end6074 (h : Pending) : Excludes 13 6 29 0x6bbc6a8a9a784656341201 :=
  shadow 0x6bbc6a8a9a784656341201 false true 0x201 0x6a8a9a78465634 0xbc6c1201 false [6]
    h.p0 (by decide +kernel)

theorem end6075 : Excludes 13 6 29 0x788cacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x788cacbc9a68785614132301 0x8cacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end6076 : Excludes 13 6 29 0x56bc6a8a9a784656341201 :=
  early ThreeLayers.validThirteen 0x56bc6a8a9a784656341201 0xbc6a8a9a784656341201 0 (0x56,23,23,false,[]) (by decide +kernel)

theorem end6077 (h : Pending) : Excludes 13 6 29 0x2cbc4a8a9a78144656340201 :=
  shadow 0x2cbc4a8a9a78144656340201 false true 0x201 0x4b9bab8974465634 0xab9a8978170c false [0]
    h.p0 (by decide +kernel)

theorem end6078 (h : Pending) : Excludes 13 6 29 0x1bab397989671545132301 :=
  shadow 0x1bab397989671545132301 true false 0x17671335452301 0x89 0xbc9c796a352402 true []
    h.p41 (by decide +kernel)

theorem end6079 (h : Pending) : Excludes 13 6 29 0xc5c5b9bab893715576745132301 :=
  shadow 0xc5c5b9bab893715576745132301 true false 0x9bab89576745132301 0x5b3715 0 true [12]
    h.p109 (by decide +kernel)

theorem end6080 (h : Pending) : Excludes 13 6 29 0x1bab597989671545132301 :=
  shadow 0x1bab597989671545132301 true false 0x17671335452301 0x89 0xbc9c796a352402 true []
    h.p41 (by decide +kernel)

theorem end6081 (h : Pending) : Excludes 13 6 29 0x9bab8967161545132301 :=
  shadow 0x9bab8967161545132301 true false 0x17671335452301 0x89 0xbc8a352402 true [11]
    h.p41 (by decide +kernel)

theorem end6082 (h : Pending) : Excludes 13 6 29 0x2c4a8a9a78144656340201 :=
  shadow 0x2c4a8a9a78144656340201 true false 0x16376735452301 0x89 0xac897a675747231301 true []
    h.p49 (by decide +kernel)

theorem end6083 (h : Pending) : Excludes 13 6 29 0x55b9bab8915576745132301 :=
  shadow 0x55b9bab8915576745132301 false true 0x201 0x4a8a9a7824465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6084 : Excludes 13 6 29 0x23ab397989671545132301 :=
  early ThreeLayers.validThirteen 0x23ab397989671545132301 0xab397989671545132301 0 (0x23,22,22,false,[]) (by decide +kernel)

theorem end6090 (h : Pending) : Excludes 13 6 29 0x4c4a8a9a78144656340201 :=
  shadow 0x4c4a8a9a78144656340201 true false 0x361335452301 0x8907 0xac897a6757473727 true []
    h.p21 (by decide +kernel)

theorem end6093 (h : Pending) : Excludes 13 6 29 0x363b9bab8915576745132301 :=
  shadow 0x363b9bab8915576745132301 false false 0x37576745132301 0x199a89 0xbcac7a6c59483c false [3]
    h.p53 (by decide +kernel)

theorem end6095 : Excludes 13 6 29 0x688cacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x688cacbc9a68785614132301 0x8cacbc9a68785614132301 0 (0x68,25,25,false,[]) (by decide +kernel)

theorem end6099 : Excludes 13 6 29 0x46bc6a8a9a784656341201 :=
  early ThreeLayers.validThirteen 0x46bc6a8a9a784656341201 0xbc6a8a9a784656341201 0 (0x46,23,23,false,[]) (by decide +kernel)

theorem end6100 : Excludes 13 6 29 0x233b9bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x233b9bab8915576745132301 0x3b9bab8915576745132301 0 (0x23,24,24,false,[]) (by decide +kernel)

theorem end6101 (h : Pending) : Excludes 13 6 29 0x4cbc4a8a9a78144656340201 :=
  shadow 0x4cbc4a8a9a78144656340201 true false 0x37671335452301 0x9a08 0xbcac8a7b6858483828 true []
    h.p45 (by decide +kernel)

theorem end6102 (h : Pending) : Excludes 13 6 29 0x5cab597989671545132301 :=
  shadow 0x5cab597989671545132301 true false 0x361335452301 0x9a78 0xbcac9c786b352402 true []
    h.p21 (by decide +kernel)

theorem end6103 (h : Pending) : Excludes 13 6 29 0x6b3cacbc9a3868785614132301 :=
  shadow 0x6b3cacbc9a3868785614132301 false false 0x37576745132301 0x3bab9a18 0xbc8c7c6c5848 false [6]
    h.p53 (by decide +kernel)

theorem end6104 (h : Pending) : Excludes 13 6 29 0x5bab597989671545132301 :=
  shadow 0x5bab597989671545132301 true false 0x37671335452301 0x89 0xbc9c796a352402 true []
    h.p45 (by decide +kernel)

theorem end6106 (h : Pending) : Excludes 13 6 29 0x3a5b9bab8925576745022301 :=
  shadow 0x3a5b9bab8925576745022301 false true 0x32301 0x52928915576745 0xbcac2a1a0c false [0]
    h.p1 (by decide +kernel)

theorem end6107 (h : Pending) : Excludes 13 6 29 0x195b9bab8925576745022301 :=
  shadow 0x195b9bab8925576745022301 false false 0x699a68785641132301 0x93 0xbcac8c786759453a26140c false [0]
    h.p82 (by decide +kernel)

theorem end6108 (h : Pending) : Excludes 13 6 29 0x695b9bab8915576745132301 :=
  shadow 0x695b9bab8915576745132301 false true 0x201 0x2a8a9a7842465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6109 : Excludes 13 6 29 0x14566a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x14566a8a9a78462445022301 0x566a8a9a78462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end6111 (h : Pending) : Excludes 13 6 29 0x5a3b9bab8915576745132301 :=
  shadow 0x5a3b9bab8915576745132301 true false 0x36671335452301 0x9789 0xbc6a574a372a0a true []
    h.p43 (by decide +kernel)

theorem end6112 (h : Pending) : Excludes 13 6 29 0x5a9bab8915576745132301 :=
  shadow 0x5a9bab8915576745132301 true false 0x36671335452301 0x9789 0xbc7c6a5c4a3c2a0a true [3]
    h.p43 (by decide +kernel)

theorem end6113 (h : Pending) : Excludes 13 6 29 0x585b9bab8915576745132301 :=
  shadow 0x585b9bab8915576745132301 false true 0x201 0x80488a9a78465634 0xbc9c7a695c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end6114 (h : Pending) : Excludes 13 6 29 0x5a5b9bab893715576745132301 :=
  shadow 0x5a5b9bab893715576745132301 false false 0x37576745132301 0x5a9a8915 0xbcac5c false [5]
    h.p53 (by decide +kernel)

theorem end6116 (h : Pending) : Excludes 13 6 29 0x366a8a9a78462445022301 :=
  shadow 0x366a8a9a78462445022301 true false 0x2445131201 0x49798967 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end6117 (h : Pending) : Excludes 13 6 29 0x458cacbc9a68785614132301 :=
  shadow 0x458cacbc9a68785614132301 true false 0x9bab89576745132301 0x7b 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end6118 (h : Pending) : Excludes 13 6 29 0x2cbc8a9a78144656340201 :=
  shadow 0x2cbc8a9a78144656340201 false true 0x201 0x9bab8974465634 0xab9a8978170c false [0]
    h.p0 (by decide +kernel)

theorem end6119 (h : Pending) : Excludes 13 6 29 0x1a3c3b9bab8937576745132301 :=
  shadow 0x1a3c3b9bab8937576745132301 false false 0x37576745132301 0x3b3a9a89 0xbcac1c false [1]
    h.p53 (by decide +kernel)

theorem end6120 (h : Pending) : Excludes 13 6 29 0x6bab397989671545132301 :=
  shadow 0x6bab397989671545132301 true false 0x6989671335452301 0 0xbc9c8a352402 true []
    h.p64 (by decide +kernel)

theorem end6121 (h : Pending) : Excludes 13 6 29 0x6bab597989671545132301 :=
  shadow 0x6bab597989671545132301 true false 0x6989671335452301 0 0xbc9c8a352402 true []
    h.p64 (by decide +kernel)

theorem end6122 (h : Pending) : Excludes 13 6 29 0x6bab7989671545132301 :=
  shadow 0x6bab7989671545132301 true false 0x6989671335452301 0 0xbc9c8a352402 true [9]
    h.p64 (by decide +kernel)

theorem end6123 (h : Pending) : Excludes 13 6 29 0x5bab8915576745132301 :=
  shadow 0x5bab8915576745132301 true false 0x37671335452301 0x89 0xbc7c6a5c4a3c2a0a true [3]
    h.p45 (by decide +kernel)

theorem end6124 (h : Pending) : Excludes 13 6 29 0x69bc684a288a9a78144656340201 :=
  shadow 0x69bc684a288a9a78144656340201 false false 0x201 0xab684928897814465634 0xbcac9c6c false [6]
    h.p0 (by decide +kernel)

theorem end6125 (h : Pending) : Excludes 13 6 29 0xa3c3b9bab8937576745132301 :=
  shadow 0xa3c3b9bab8937576745132301 false false 0x37576745132301 0x3b3a9a89 0xbcac0c false [0]
    h.p53 (by decide +kernel)

theorem end6127 (h : Pending) : Excludes 13 6 29 0x3a9bab8937576745132301 :=
  shadow 0x3a9bab8937576745132301 false false 0x37576745132301 0x9a89 0xbcac3c false [3]
    h.p53 (by decide +kernel)

theorem end6129 (h : Pending) : Excludes 13 6 29 0x3a3b9bab8937576745132301 :=
  shadow 0x3a3b9bab8937576745132301 false false 0x37576745132301 0x3a9a89 0xbcac3c false [3]
    h.p53 (by decide +kernel)

theorem end6131 : Excludes 13 6 29 0x4acbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x4acbc9a3868785614132301 0xacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end6132 : Excludes 13 6 29 0x43cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x43cacbc9a3868785614132301 0x3cacbc9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end6133 (h : Pending) : Excludes 13 6 29 0x1c8a9a78465634120201 :=
  shadow 0x1c8a9a78465634120201 false false 0x201 0x8a9a78465634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end6134 : Excludes 13 6 29 0x48cacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x48cacbc9a68785614132301 0x8cacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6135 : Excludes 13 6 29 0x4acbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x4acbc9a68785614132301 0xacbc9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6137 (h : Pending) : Excludes 13 6 29 0x9aab8937576745132301 :=
  shadow 0x9aab8937576745132301 false false 0x37576745132301 0x89 0xbcac9c false [9]
    h.p53 (by decide +kernel)

theorem end6138 (h : Pending) : Excludes 13 6 29 0x3aab8937576745132301 :=
  shadow 0x3aab8937576745132301 false false 0x37576745132301 0x89 0xbcac3c false [3]
    h.p53 (by decide +kernel)

theorem end6141 : Excludes 13 6 29 0x23ab8937576745132301 :=
  early ThreeLayers.validThirteen 0x23ab8937576745132301 0xab8937576745132301 0 (0x23,20,20,false,[]) (by decide +kernel)

theorem end6142 : Excludes 13 6 29 0x893c3b9bab8937576745132301 :=
  early ThreeLayers.validThirteen 0x893c3b9bab8937576745132301 0x3c3b9bab8937576745132301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end6143 (h : Pending) : Excludes 13 6 29 0x3cab8937576745132301 :=
  shadow 0x3cab8937576745132301 true false 0x3645132301 0x9a78 0xbcac9c8c7c6b4b24150b true []
    h.p36 (by decide +kernel)

theorem end6144 (h : Pending) : Excludes 13 6 29 0x3bab8937576745132301 :=
  shadow 0x3bab8937576745132301 true false 0x3545132301 0x8967 0xbc7c574a26170a true []
    h.p63 (by decide +kernel)

theorem end6145 (h : Pending) : Excludes 13 6 29 0x166a8a9a784656341201 :=
  shadow 0x166a8a9a784656341201 false false 0x37576745132301 0x89 0xbcac897c68594c38291c08 false [1]
    h.p53 (by decide +kernel)

theorem end6146 (h : Pending) : Excludes 13 6 29 0x6c6a8a9a784656341201 :=
  shadow 0x6c6a8a9a784656341201 true false 0x3645132301 0x8957 0xac796a58493a271504 true []
    h.p36 (by decide +kernel)

theorem end6147 : Excludes 13 6 29 0x239bab8937576745132301 :=
  early ThreeLayers.validThirteen 0x239bab8937576745132301 0x9bab8937576745132301 0 (0x23,20,20,false,[]) (by decide +kernel)

theorem end6148 (h : Pending) : Excludes 13 6 29 0x189a78465634120201 :=
  shadow 0x189a78465634120201 false true 0x32301 0x89576745 0xbcac9c8c67564534130c false [0]
    h.p1 (by decide +kernel)

theorem end6149 : Excludes 13 6 29 0x566a8a9a784656341201 :=
  early ThreeLayers.validThirteen 0x566a8a9a784656341201 0x6a8a9a784656341201 0 (0x56,23,23,false,[]) (by decide +kernel)

theorem end6150 (h : Pending) : Excludes 13 6 29 0xbab397989671545132301 :=
  shadow 0xbab397989671545132301 false true 0x201 0x9a086878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6151 : Excludes 13 6 29 0x53b9bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x53b9bab8915576745132301 0x3b9bab8915576745132301 0 (5,18,18,false,[]) (by decide +kernel)

theorem end6152 (h : Pending) : Excludes 13 6 29 0xbab597989671545132301 :=
  shadow 0xbab597989671545132301 false true 0x201 0x9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6153 (h : Pending) : Excludes 13 6 29 0xc3c3b9bab893715576745132301 :=
  shadow 0xc3c3b9bab893715576745132301 true false 0x9bab89576745132301 0x3b3715 0 true [12]
    h.p109 (by decide +kernel)

theorem end6154 (h : Pending) : Excludes 13 6 29 0x3aacbc9a3868785614132301 :=
  shadow 0x3aacbc9a3868785614132301 true false 0x35576745132301 0x9a89 0xab9a8c78695b4a28190b true []
    h.p112 (by decide +kernel)

theorem end6155 (h : Pending) : Excludes 13 6 29 0x363cacbc9a3868785614132301 :=
  shadow 0x363cacbc9a3868785614132301 true false 0x1337576745132301 0x9a89 0xab9a8c78695b4a3928190b true []
    h.p127 (by decide +kernel)

theorem end6156 (h : Pending) : Excludes 13 6 29 0x1c3c3b9bab8937576745132301 :=
  shadow 0x1c3c3b9bab8937576745132301 true false 0x9bab89576745132301 0x3b37 0 true [12]
    h.p109 (by decide +kernel)

theorem end6157 (h : Pending) : Excludes 13 6 29 0xbab7989671545132301 :=
  shadow 0xbab7989671545132301 false true 0x201 0x9a6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6158 (h : Pending) : Excludes 13 6 29 0x2a9a68785624130201 :=
  shadow 0x2a9a68785624130201 true false 0x98784656341201 0 0xbcac8c796c594c3929 true [4]
    h.p50 (by decide +kernel)

theorem end6159 (h : Pending) : Excludes 13 6 29 0x8a9a7814465634120201 :=
  shadow 0x8a9a7814465634120201 true false 0x14465634120201 0x78 0xbcac79 true [10]
    h.p40 (by decide +kernel)

theorem end6160 (h : Pending) : Excludes 13 6 29 0x128a9a78144656340201 :=
  shadow 0x128a9a78144656340201 false false 0x4541132301 0x798967 0xbcac9c8c7c6c3c25140c false [0]
    h.p11 (by decide +kernel)

theorem end6161 (h : Pending) : Excludes 13 6 29 0x55b9bab893715576745132301 :=
  shadow 0x55b9bab893715576745132301 false true 0x201 0x4a8a9a780624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6165 (h : Pending) : Excludes 13 6 29 0x5ab597989671545132301 :=
  shadow 0x5ab597989671545132301 false true 0x201 0x9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6166 (h : Pending) : Excludes 13 6 29 0x35566a8a9a78462445022301 :=
  shadow 0x35566a8a9a78462445022301 false false 0x93344868785624022301 0 0xbcac8c796c594c392c0c false [0]
    h.p114 (by decide +kernel)

theorem end6167 (h : Pending) : Excludes 13 6 29 0x148a9a784656341201 :=
  shadow 0x148a9a784656341201 true false 0x144656341201 0x78 0xbcac79 true [10]
    h.p22 (by decide +kernel)

theorem end6168 (h : Pending) : Excludes 13 6 29 0x8a9a78561514132301 :=
  shadow 0x8a9a78561514132301 true false 0x165614132301 0x78 0xbcac79 true [10]
    h.p32 (by decide +kernel)

theorem end6169 (h : Pending) : Excludes 13 6 29 0x146a8a9a784656341201 :=
  shadow 0x146a8a9a784656341201 true false 0x144656341201 0x78 0xbcac79 true []
    h.p22 (by decide +kernel)

theorem end6170 (h : Pending) : Excludes 13 6 29 0x1a9a3868785614132301 :=
  shadow 0x1a9a3868785614132301 true false 0x165614132301 0x78 0xbcac8c6859 true []
    h.p32 (by decide +kernel)

theorem end6171 (h : Pending) : Excludes 13 6 29 0x2a9a68785614132301 :=
  shadow 0x2a9a68785614132301 true false 0x98784656341201 0 0xbcac9c897c695c493c29 true [3]
    h.p50 (by decide +kernel)

theorem end6172 (h : Pending) : Excludes 13 6 29 0x2a9a3868785614132301 :=
  shadow 0x2a9a3868785614132301 true false 0x98784656341201 0 0xbcac8c796956493629 true []
    h.p50 (by decide +kernel)

theorem end6173 (h : Pending) : Excludes 13 6 29 0x8a9a78161545132301 :=
  shadow 0x8a9a78161545132301 true false 0x161335452301 0x78 0xbcac79352402 true [10]
    h.p19 (by decide +kernel)

theorem end6174 (h : Pending) : Excludes 13 6 29 0x1c397989671545132301 :=
  shadow 0x1c397989671545132301 true false 0x161335452301 0x78 0x9c7869352402 true []
    h.p19 (by decide +kernel)

theorem end6175 (h : Pending) : Excludes 13 6 29 0x1c597989671545132301 :=
  shadow 0x1c597989671545132301 true false 0x161335452301 0x78 0x9c7869352402 true []
    h.p19 (by decide +kernel)

theorem end6177 (h : Pending) : Excludes 13 6 29 0x5aab597989671545132301 :=
  shadow 0x5aab597989671545132301 false false 0x597989671545132301 0 0xbcac5c false [5]
    h.p85 (by decide +kernel)

theorem end6179 : Excludes 13 6 29 0x239a3868785614132301 :=
  early ThreeLayers.validThirteen 0x239a3868785614132301 0x9a3868785614132301 0 (0x23,21,21,false,[]) (by decide +kernel)

theorem end6181 : Excludes 13 6 29 0x13ab8937576745132301 :=
  early ThreeLayers.validThirteen 0x13ab8937576745132301 0xab8937576745132301 0 (0x13,20,20,false,[]) (by decide +kernel)

theorem end6183 (h : Pending) : Excludes 13 6 29 0x234a8a9a78144656340201 :=
  shadow 0x234a8a9a78144656340201 true false 0x13340201 0x4868785624 0xbcac8c796c5912 true [6]
    h.p3 (by decide +kernel)

theorem end6184 (h : Pending) : Excludes 13 6 29 0x124a8a9a78144656340201 :=
  shadow 0x124a8a9a78144656340201 false false 0x4541132301 0x19798967 0xbcac9c8c7c6c3c25140c false [0]
    h.p11 (by decide +kernel)

theorem end6185 (h : Pending) : Excludes 13 6 29 0x3a9a3868785614132301 :=
  shadow 0x3a9a3868785614132301 true false 0x3545132301 0x7867 0xbcac9c8c675948261709 true []
    h.p63 (by decide +kernel)

theorem end6186 (h : Pending) : Excludes 13 6 29 0x5c597989671545132301 :=
  shadow 0x5c597989671545132301 true false 0x361335452301 0x78 0x9c7869352402 true []
    h.p21 (by decide +kernel)

theorem end6187 (h : Pending) : Excludes 13 6 29 0x358b6a8a9a78462445022301 :=
  shadow 0x358b6a8a9a78462445022301 true false 0x13340201 0x7a5979896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6188 : Excludes 13 6 29 0x14bc684a288a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x14bc684a288a9a78144656340201 0xbc684a288a9a78144656340201 0 (0x14,23,23,false,[]) (by decide +kernel)

theorem end6189 (h : Pending) : Excludes 13 6 29 0x2cbc4a288a9a78144656340201 :=
  shadow 0x2cbc4a288a9a78144656340201 true false 0x17671335452301 0x9bab89 0xac9a796b5a45382919 true []
    h.p41 (by decide +kernel)

theorem end6190 : Excludes 13 6 29 0x355cbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x355cbc8c6b6a8a9a78462445022301 0x5cbc8c6b6a8a9a78462445022301 0 (0x35,23,23,false,[]) (by decide +kernel)

theorem end6191 (h : Pending) : Excludes 13 6 29 0x346aacbc9a3868785614132301 :=
  shadow 0x346aacbc9a3868785614132301 true false 0x9bab89576745132301 0x5937 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end6192 (h : Pending) : Excludes 13 6 29 0x39566a8a9a78462445022301 :=
  shadow 0x39566a8a9a78462445022301 false true 0x32301 0x56628278461445 0xbcac9c29190c false [0]
    h.p1 (by decide +kernel)

theorem end6193 (h : Pending) : Excludes 13 6 29 0x298a9a78144656340201 :=
  shadow 0x298a9a78144656340201 true false 0x13340201 0x84782656 0xbcac6c463912 true [6]
    h.p3 (by decide +kernel)

theorem end6194 (h : Pending) : Excludes 13 6 29 0x274a8a9a78144656340201 :=
  shadow 0x274a8a9a78144656340201 true false 0x16376735452301 0x89 0xbcac89675747231301 true []
    h.p49 (by decide +kernel)

theorem end6195 (h : Pending) : Excludes 13 6 29 0x343c3b9bab8937576745132301 :=
  shadow 0x343c3b9bab8937576745132301 false false 0x37576745132301 0x3b9bab89 0x3c false [3]
    h.p53 (by decide +kernel)

theorem end6196 (h : Pending) : Excludes 13 6 29 0xac9bab8937576745132301 :=
  shadow 0xac9bab8937576745132301 false false 0x37576745132301 0x9a89 0xbcac false [10]
    h.p53 (by decide +kernel)

theorem end6197 (h : Pending) : Excludes 13 6 29 0x2cbc8a9a784656340201 :=
  shadow 0x2cbc8a9a784656340201 false true 0x201 0x8a9a78465634 0x1b0c false [0]
    h.p0 (by decide +kernel)

theorem end6198 (h : Pending) : Excludes 13 6 29 0x6c9bab8937576745132301 :=
  shadow 0x6c9bab8937576745132301 false true 0x201 0x8a9a7860465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6199 (h : Pending) : Excludes 13 6 29 0xac3b9bab8937576745132301 :=
  shadow 0xac3b9bab8937576745132301 false false 0x37576745132301 0x3a9a89 0xbcac false [10]
    h.p53 (by decide +kernel)

theorem end6200 (h : Pending) : Excludes 13 6 29 0x249bab89576745130201 :=
  shadow 0x249bab89576745130201 true false 0x9a785624130201 0x8a 0xbcac9c8c7c56 true [7]
    h.p51 (by decide +kernel)

theorem end6201 (h : Pending) : Excludes 13 6 29 0x29ab89576745130201 :=
  shadow 0x29ab89576745130201 false true 0x201 0x9a68785634 0xbcac9c7867564534130c false [0]
    h.p0 (by decide +kernel)

theorem end6202 (h : Pending) : Excludes 13 6 29 0x69ab8937576745132301 :=
  shadow 0x69ab8937576745132301 false true 0x201 0x9a7860465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6203 (h : Pending) : Excludes 13 6 29 0x5bab7989671445132301 :=
  shadow 0x5bab7989671445132301 false true 0x201 0x8a9a78465634 0xbcac9a89786736251c03 false [1]
    h.p0 (by decide +kernel)

theorem end6204 (h : Pending) : Excludes 13 6 29 0x699bab8937576745132301 :=
  shadow 0x699bab8937576745132301 false true 0x201 0x8a9a7860465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6205 (h : Pending) : Excludes 13 6 29 0x1a9bab8937576745132301 :=
  shadow 0x1a9bab8937576745132301 false false 0x37576745132301 0x9a89 0xbcac1c false [1]
    h.p53 (by decide +kernel)

theorem end6206 (h : Pending) : Excludes 13 6 29 0x693b9bab893715576745132301 :=
  shadow 0x693b9bab893715576745132301 false true 0x201 0x6a8a9a786042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6208 (h : Pending) : Excludes 13 6 29 0x149bab8937576745132301 :=
  shadow 0x149bab8937576745132301 false true 0x201 0x8a9a7860465634 0xbcac9c8c7c6c36251c03 false [1]
    h.p0 (by decide +kernel)

theorem end6209 (h : Pending) : Excludes 13 6 29 0x1a3b9bab8937576745132301 :=
  shadow 0x1a3b9bab8937576745132301 false false 0x37576745132301 0x3a9a89 0xbcac1c false [1]
    h.p53 (by decide +kernel)

theorem end6210 (h : Pending) : Excludes 13 6 29 0x4bab7989671445132301 :=
  shadow 0x4bab7989671445132301 true false 0x24341201 0x79896715 0xbcac4a3c2a0a true [3]
    h.p8 (by decide +kernel)

theorem end6211 (h : Pending) : Excludes 13 6 29 0x7a9a68785624130201 :=
  shadow 0x7a9a68785624130201 false false 0x201 0x8967562413 0xbcac9c8c7c false [7]
    h.p0 (by decide +kernel)

theorem end6212 (h : Pending) : Excludes 13 6 29 0x289a78144656340201 :=
  shadow 0x289a78144656340201 false true 0x201 0x8974465634 0xbcac9c8c170c false [0]
    h.p0 (by decide +kernel)

theorem end6213 (h : Pending) : Excludes 13 6 29 0x479a68785614132301 :=
  shadow 0x479a68785614132301 false true 0x201 0x8947465634 0xbcac9c8c6c5c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end6214 (h : Pending) : Excludes 13 6 29 0x479a3868785614132301 :=
  shadow 0x479a3868785614132301 false true 0x201 0x896047465634 0xbcac9c8c6c5c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end6215 (h : Pending) : Excludes 13 6 29 0x5a9a68785614132301 :=
  shadow 0x5a9a68785614132301 true false 0x3656341201 0x4878 0xbcac9c695c493c2909 true [3]
    h.p10 (by decide +kernel)

theorem end6216 (h : Pending) : Excludes 13 6 29 0x5a9a3868785614132301 :=
  shadow 0x5a9a3868785614132301 true false 0x3656341201 0x4878 0xbcac9c8c695849382909 true []
    h.p10 (by decide +kernel)

theorem end6217 (h : Pending) : Excludes 13 6 29 0x4a9a78044656341201 :=
  shadow 0x4a9a78044656341201 true false 0x144656341201 0x78 0xbcac01 true [10]
    h.p22 (by decide +kernel)

theorem end6218 (h : Pending) : Excludes 13 6 29 0x4a9a78561514132301 :=
  shadow 0x4a9a78561514132301 true false 0x165614132301 0x78 0xbcac true [10]
    h.p32 (by decide +kernel)

theorem end6219 (h : Pending) : Excludes 13 6 29 0x6a9a78161545132301 :=
  shadow 0x6a9a78161545132301 true false 0x161335452301 0x78 0xbcac352402 true [10]
    h.p19 (by decide +kernel)

theorem end6220 (h : Pending) : Excludes 13 6 29 0x386a8a9a784656341201 :=
  shadow 0x386a8a9a784656341201 true false 0x3656341201 0x4878 0xbcac796857 true []
    h.p10 (by decide +kernel)

theorem end6221 (h : Pending) : Excludes 13 6 29 0x2a9a48784656340201 :=
  shadow 0x2a9a48784656340201 false true 0x201 0x4878465634 0xbcac190c false [0]
    h.p0 (by decide +kernel)

theorem end6222 (h : Pending) : Excludes 13 6 29 0x298915576745022301 :=
  shadow 0x298915576745022301 false true 0x32301 0x85576745 0xbcac9c23180c false [0]
    h.p1 (by decide +kernel)

theorem end6223 (h : Pending) : Excludes 13 6 29 0x6a397989671545132301 :=
  shadow 0x6a397989671545132301 false true 0x201 0x604878465634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end6224 (h : Pending) : Excludes 13 6 29 0x6a597989671545132301 :=
  shadow 0x6a597989671545132301 false true 0x201 0x804878465634 0xbcac9c786c584736251403 false [6]
    h.p0 (by decide +kernel)

theorem end6225 (h : Pending) : Excludes 13 6 29 0x698916671545132301 :=
  shadow 0x698916671545132301 true false 0x16671335452301 0 0xbcac9c352402 true [9]
    h.p38 (by decide +kernel)

theorem end6226 (h : Pending) : Excludes 13 6 29 0x598915576745132301 :=
  shadow 0x598915576745132301 true false 0x37671335452301 0 0xbcac9c7c685c483c2808 true [3]
    h.p45 (by decide +kernel)

theorem end6227 (h : Pending) : Excludes 13 6 29 0xa9bab8937576745132301 :=
  shadow 0xa9bab8937576745132301 false false 0x37576745132301 0x9a89 0xbcac0c false [0]
    h.p53 (by decide +kernel)

theorem end6228 (h : Pending) : Excludes 13 6 29 0x689bab89576745132301 :=
  shadow 0x689bab89576745132301 false true 0x201 0x8a9a78465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6229 (h : Pending) : Excludes 13 6 29 0x49bab8937576745132301 :=
  shadow 0x49bab8937576745132301 false true 0x201 0x8a9a7806465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6230 (h : Pending) : Excludes 13 6 29 0xa3b9bab8937576745132301 :=
  shadow 0xa3b9bab8937576745132301 false false 0x37576745132301 0x3a9a89 0xbcac0c false [0]
    h.p53 (by decide +kernel)

theorem end6231 (h : Pending) : Excludes 13 6 29 0x576a8a9a784656341201 :=
  shadow 0x576a8a9a784656341201 false true 0x201 0x597989674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end6232 (h : Pending) : Excludes 13 6 29 0x353c3b9bab8937576745132301 :=
  shadow 0x353c3b9bab8937576745132301 false false 0x37576745132301 0x3b9bab89 0x3c false [3]
    h.p53 (by decide +kernel)

theorem end6233 (h : Pending) : Excludes 13 6 29 0x34acbc9a3868785614132301 :=
  shadow 0x34acbc9a3868785614132301 true false 0x9bab89576745132301 0x37 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end6235 (h : Pending) : Excludes 13 6 29 0x8a8937576745132301 :=
  shadow 0x8a8937576745132301 false false 0x37576745132301 0 0xbcac9c8c false [8]
    h.p53 (by decide +kernel)

theorem end6236 : Excludes 13 6 29 0x899bab89576745132301 :=
  early ThreeLayers.validThirteen 0x899bab89576745132301 0x9bab89576745132301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end6237 : Excludes 13 6 29 0x459bab8937576745132301 :=
  early ThreeLayers.validThirteen 0x459bab8937576745132301 0x9bab8937576745132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end6238 : Excludes 13 6 29 0x899bab8937576745132301 :=
  early ThreeLayers.validThirteen 0x899bab8937576745132301 0x9bab8937576745132301 0 (0x89,26,26,true,[11]) (by decide +kernel)

theorem end6239 : Excludes 13 6 29 0x893b9bab8937576745132301 :=
  early ThreeLayers.validThirteen 0x893b9bab8937576745132301 0x3b9bab8937576745132301 0 (0x89,26,26,false,[]) (by decide +kernel)

theorem end6244 (h : Pending) : Excludes 13 6 29 0x388937576745132301 :=
  shadow 0x388937576745132301 false false 0x37576745132301 0 0xbcac9c8c3c false [3]
    h.p53 (by decide +kernel)

theorem end6246 (h : Pending) : Excludes 13 6 29 0x398937576745132301 :=
  shadow 0x398937576745132301 true false 0x3545132301 0x67 0xbcac9c7c5748261708 true []
    h.p63 (by decide +kernel)

theorem end6247 (h : Pending) : Excludes 13 6 29 0x3c8937576745132301 :=
  shadow 0x3c8937576745132301 true false 0x3645132301 0x78 0x9c8c7c6949241509 true []
    h.p36 (by decide +kernel)

theorem end6248 (h : Pending) : Excludes 13 6 29 0x3bacbc9a3868785614132301 :=
  shadow 0x3bacbc9a3868785614132301 false false 0x37576745132301 0xab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end6249 (h : Pending) : Excludes 13 6 29 0x3b3cacbc9a3868785614132301 :=
  shadow 0x3b3cacbc9a3868785614132301 false false 0x37576745132301 0x3bab9a18 0xbc786858483c false [3]
    h.p53 (by decide +kernel)

theorem end6250 (h : Pending) : Excludes 13 6 29 0x1878465634120201 :=
  shadow 0x1878465634120201 false true 0x32301 0x576745 0xbcac9c8c67564534130c false [0]
    h.p1 (by decide +kernel)

theorem end6251 (h : Pending) : Excludes 13 6 29 0x358a9a78462445022301 :=
  shadow 0x358a9a78462445022301 true false 0x13340201 0x79896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6252 (h : Pending) : Excludes 13 6 29 0x356a8a9a78462445022301 :=
  shadow 0x356a8a9a78462445022301 true false 0x13340201 0x5979896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6253 (h : Pending) : Excludes 13 6 29 0x356b6a8a9a78462445022301 :=
  shadow 0x356b6a8a9a78462445022301 true false 0x13340201 0x5a5979896735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6254 (h : Pending) : Excludes 13 6 29 0xc3c3b9bab8937576745132301 :=
  shadow 0xc3c3b9bab8937576745132301 true false 0x9bab89576745132301 0x3b37 0 true [12]
    h.p109 (by decide +kernel)

theorem end6255 (h : Pending) : Excludes 13 6 29 0x4bab397989671545132301 :=
  shadow 0x4bab397989671545132301 false false 0x37576745132301 0x9a18 0xbcac9c8c786c584c false [4]
    h.p53 (by decide +kernel)

theorem end6256 : Excludes 13 6 29 0x235c5b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x235c5b9bab893715576745132301 0x5c5b9bab893715576745132301 0 (0x23,20,20,false,[]) (by decide +kernel)

theorem end6257 (h : Pending) : Excludes 13 6 29 0xbcab597989671545132301 :=
  shadow 0xbcab597989671545132301 true false 0x78671335452301 0x9a 0xab9c897a6b352402 true []
    h.p46 (by decide +kernel)

theorem end6258 (h : Pending) : Excludes 13 6 29 0x9bab8925576745130201 :=
  shadow 0x9bab8925576745130201 true false 0x16376735452301 0x89 0xbc8a5746362301 true [11]
    h.p49 (by decide +kernel)

theorem end6259 (h : Pending) : Excludes 13 6 29 0x1c78465634120201 :=
  shadow 0x1c78465634120201 false false 0x201 0x78465634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end6260 : Excludes 13 6 29 0x49a68785614132301 :=
  early ThreeLayers.validThirteen 0x49a68785614132301 0x9a68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6261 : Excludes 13 6 29 0x49a3868785614132301 :=
  early ThreeLayers.validThirteen 0x49a3868785614132301 0x9a3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end6262 : Excludes 13 6 29 0x453c3b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x453c3b9bab893715576745132301 0x3c3b9bab893715576745132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end6263 (h : Pending) : Excludes 13 6 29 0x238a9a78144656340201 :=
  shadow 0x238a9a78144656340201 true false 0x13340201 0x68785624 0xbcac8c796c5912 true [6]
    h.p3 (by decide +kernel)

theorem end6264 (h : Pending) : Excludes 13 6 29 0x3bab79896745341201 :=
  shadow 0x3bab79896745341201 true false 0x98784656341201 0 0xbc8c7a695c4a39 true [5]
    h.p50 (by decide +kernel)

theorem end6265 (h : Pending) : Excludes 13 6 29 0x3cbc9a3868785614132301 :=
  shadow 0x3cbc9a3868785614132301 true false 0x3545132301 0x9a7867 0xbc8c675b4826170b true []
    h.p63 (by decide +kernel)

theorem end6267 (h : Pending) : Excludes 13 6 29 0x34ab397989671545132301 :=
  shadow 0x34ab397989671545132301 false false 0x37576745132301 0x9a18 0xbcac9c8c786c584c3c false [3]
    h.p53 (by decide +kernel)

theorem end6268 (h : Pending) : Excludes 13 6 29 0x363b9bab893715576745132301 :=
  shadow 0x363b9bab893715576745132301 false true 0x201 0x6a8a9a786042465634 0xbcac9c8c7c3c251403 false [3]
    h.p0 (by decide +kernel)

theorem end6269 (h : Pending) : Excludes 13 6 29 0x3c3b9bab8915576745132301 :=
  shadow 0x3c3b9bab8915576745132301 true false 0x3645132301 0x588a9a78 0xbc9b8b7a69584724150b true []
    h.p36 (by decide +kernel)

theorem end6272 (h : Pending) : Excludes 13 6 29 0x188937576745132301 :=
  shadow 0x188937576745132301 false false 0x37576745132301 0 0xbcac9c8c1c false [1]
    h.p53 (by decide +kernel)

theorem end6273 (h : Pending) : Excludes 13 6 29 0x8c8a9a784656341201 :=
  shadow 0x8c8a9a784656341201 true false 0x98784656341201 0 0xac9a897a true [10]
    h.p50 (by decide +kernel)

theorem end6274 (h : Pending) : Excludes 13 6 29 0x8c6a8a9a784656341201 :=
  shadow 0x8c6a8a9a784656341201 true false 0x98784656341201 0 0xac9a897a true []
    h.p50 (by decide +kernel)

theorem end6275 (h : Pending) : Excludes 13 6 29 0x1c68785624130201 :=
  shadow 0x1c68785624130201 true false 0x13340201 0x6725 0x8c675845 true [8]
    h.p3 (by decide +kernel)

theorem end6276 (h : Pending) : Excludes 13 6 29 0x379896745341201 :=
  shadow 0x379896745341201 false true 0x201 0x68785634 0xbcac9c8c7c6c5c24130c false [0]
    h.p0 (by decide +kernel)

theorem end6277 (h : Pending) : Excludes 13 6 29 0x2968785614132301 :=
  shadow 0x2968785614132301 false true 0x32301 0x576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end6278 (h : Pending) : Excludes 13 6 29 0x293868785614132301 :=
  shadow 0x293868785614132301 false true 0x32301 0x7576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end6281 (h : Pending) : Excludes 13 6 29 0x1c68785614132301 :=
  shadow 0x1c68785614132301 true false 0x5114132301 0x67 0x8c675815 true [8]
    h.p15 (by decide +kernel)

theorem end6282 (h : Pending) : Excludes 13 6 29 0x1c3868785614132301 :=
  shadow 0x1c3868785614132301 true false 0x5114132301 0x67 0x8c675815 true []
    h.p15 (by decide +kernel)

theorem end6283 (h : Pending) : Excludes 13 6 29 0xa7989671545132301 :=
  shadow 0xa7989671545132301 false true 0x201 0x6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6284 (h : Pending) : Excludes 13 6 29 0xa397989671545132301 :=
  shadow 0xa397989671545132301 false true 0x201 0x86878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6285 (h : Pending) : Excludes 13 6 29 0xa597989671545132301 :=
  shadow 0xa597989671545132301 false true 0x201 0x486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6287 (h : Pending) : Excludes 13 6 29 0x3aab397989671545132301 :=
  shadow 0x3aab397989671545132301 false false 0x37576745132301 0x1989 0xbcac796859483c false [3]
    h.p53 (by decide +kernel)

theorem end6288 (h : Pending) : Excludes 13 6 29 0x3cab397989671545132301 :=
  shadow 0x3cab397989671545132301 true false 0x3645132301 0x9a5878 0xbcac9c786b584724150b true []
    h.p36 (by decide +kernel)

theorem end6289 (h : Pending) : Excludes 13 6 29 0x454a8a9a78144656340201 :=
  shadow 0x454a8a9a78144656340201 false false 0x201 0x49798967144534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end6290 (h : Pending) : Excludes 13 6 29 0x399bab8937576745132301 :=
  shadow 0x399bab8937576745132301 true false 0x35576745132301 0x89 0xbc8a7c68594a28190a true []
    h.p112 (by decide +kernel)

theorem end6291 (h : Pending) : Excludes 13 6 29 0x133b9bab8937576745132301 :=
  shadow 0x133b9bab8937576745132301 true false 0x1337576745132301 0x89 0xbc8a7c68594a true []
    h.p127 (by decide +kernel)

theorem end6292 (h : Pending) : Excludes 13 6 29 0x3bab397989671545132301 :=
  shadow 0x3bab397989671545132301 true false 0x3545132301 0x798967 0xbc9c8a6a594826170a true []
    h.p63 (by decide +kernel)

theorem end6297 (h : Pending) : Excludes 13 6 29 0x5597989671545132301 :=
  shadow 0x5597989671545132301 false true 0x201 0x486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6299 : Excludes 13 6 29 0x35bc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x35bc8c6b6a8a9a78462445022301 0xbc8c6b6a8a9a78462445022301 0 (0x35,23,23,true,[12]) (by decide +kernel)

theorem end6300 (h : Pending) : Excludes 13 6 29 0x34ab693868785614132301 :=
  shadow 0x34ab693868785614132301 true false 0x624656341201 0x8947 0xbcac9a8c7a6a564a362a0a true []
    h.p59 (by decide +kernel)

theorem end6301 (h : Pending) : Excludes 13 6 29 0x359bab8947672445022301 :=
  shadow 0x359bab8947672445022301 true false 0x13340201 0x8a9a783656 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6302 : Excludes 13 6 29 0x37acbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x37acbc9a3868785614132301 0xacbc9a3868785614132301 0 (0x37,16,16,false,[]) (by decide +kernel)

theorem end6303 (h : Pending) : Excludes 13 6 29 0x198a9a784656340201 :=
  shadow 0x198a9a784656340201 true false 0x13340201 0x847856 0xbcac6c4639 true [6]
    h.p3 (by decide +kernel)

theorem end6304 (h : Pending) : Excludes 13 6 29 0x38566a8a9a78462445022301 :=
  shadow 0x38566a8a9a78462445022301 true false 0x2445131201 0x5449798967 0xbcac9c8c6747371301 true [8]
    h.p16 (by decide +kernel)

theorem end6305 (h : Pending) : Excludes 13 6 29 0x695b9bab893715576745132301 :=
  shadow 0x695b9bab893715576745132301 false true 0x201 0x2a8a9a786042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6306 : Excludes 13 6 29 0x3a3b9bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x3a3b9bab8915576745132301 0x3b9bab8915576745132301 0 (0x3a,16,16,false,[]) (by decide +kernel)

theorem end6307 (h : Pending) : Excludes 13 6 29 0x567989671445132301 :=
  shadow 0x567989671445132301 true false 0x144656341201 0x78 0xbcac9c7856362503 true [9]
    h.p22 (by decide +kernel)

theorem end6308 (h : Pending) : Excludes 13 6 29 0x4bab6968785614132301 :=
  shadow 0x4bab6968785614132301 true false 0x24341201 0x69687856 0xbcac4a3c2a0a true [3]
    h.p8 (by decide +kernel)

theorem end6309 (h : Pending) : Excludes 13 6 29 0x4bab693868785614132301 :=
  shadow 0x4bab693868785614132301 true false 0x24341201 0x69687856 0xbcac8c4a382a0a true []
    h.p8 (by decide +kernel)

theorem end6310 (h : Pending) : Excludes 13 6 29 0x6989576745130201 :=
  shadow 0x6989576745130201 false false 0x201 0x78564513 0xbcac9c8c7c6c false [6]
    h.p0 (by decide +kernel)

theorem end6311 (h : Pending) : Excludes 13 6 29 0x487989671445132301 :=
  shadow 0x487989671445132301 true false 0x2445131201 0x7567 0xbcac9c5c483c2808 true [3]
    h.p16 (by decide +kernel)

theorem end6312 : Excludes 13 6 29 0x38ab397989671545132301 :=
  early ThreeLayers.validThirteen 0x38ab397989671545132301 0xab397989671545132301 0 (0x38,16,16,false,[]) (by decide +kernel)

theorem end6313 (h : Pending) : Excludes 13 6 29 0x9cbc6a8a9a784656341201 :=
  shadow 0x9cbc6a8a9a784656341201 true false 0x98784656341201 0xab 0xbcac8b7a true []
    h.p50 (by decide +kernel)

theorem end6314 (h : Pending) : Excludes 13 6 29 0x49acbc9a3868785614132301 :=
  shadow 0x49acbc9a3868785614132301 true false 0x9bab89576745132301 0x37 0xbcac9c78685848 true [9]
    h.p109 (by decide +kernel)

theorem end6315 (h : Pending) : Excludes 13 6 29 0x45acbc9a3868785614132301 :=
  shadow 0x45acbc9a3868785614132301 true false 0x9bab89576745132301 0x37 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end6316 (h : Pending) : Excludes 13 6 29 0x453cacbc9a3868785614132301 :=
  shadow 0x453cacbc9a3868785614132301 true false 0x9bab89576745132301 0x3b37 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end6317 (h : Pending) : Excludes 13 6 29 0x45acbc9a68785614132301 :=
  shadow 0x45acbc9a68785614132301 true false 0x9bab89576745132301 0 0xbcac9c8c7c6c5c true [5]
    h.p109 (by decide +kernel)

theorem end6318 (h : Pending) : Excludes 13 6 29 0x198a9a78465634120201 :=
  shadow 0x198a9a78465634120201 false false 0x201 0x897846563412 0xbcac9c1c false [1]
    h.p0 (by decide +kernel)

theorem end6319 (h : Pending) : Excludes 13 6 29 0x3cbc8a9a784656341201 :=
  shadow 0x3cbc8a9a784656341201 true false 0x3656341201 0x8a9a78 0x6c5b true [6]
    h.p10 (by decide +kernel)

theorem end6320 (h : Pending) : Excludes 13 6 29 0x4cbc9a3868785614132301 :=
  shadow 0x4cbc9a3868785614132301 true false 0x24341201 0x9a687856 0xbc8c4b382b0b true []
    h.p8 (by decide +kernel)

theorem end6321 (h : Pending) : Excludes 13 6 29 0x4cbc9a68785614132301 :=
  shadow 0x4cbc9a68785614132301 true false 0x24341201 0x9a687856 0xbc4b3c2b0b true [3]
    h.p8 (by decide +kernel)

theorem end6322 (h : Pending) : Excludes 13 6 29 0x2989576745022301 :=
  shadow 0x2989576745022301 false true 0x32301 0x576745 0xbcac9c23180c false [0]
    h.p1 (by decide +kernel)

theorem end6323 (h : Pending) : Excludes 13 6 29 0x98a9a784656341201 :=
  shadow 0x98a9a784656341201 false true 0x201 0x8978465634 0xbcac9c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end6324 (h : Pending) : Excludes 13 6 29 0x96a8a9a784656341201 :=
  shadow 0x96a8a9a784656341201 false true 0x201 0x698978465634 0xbcac9c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end6325 (h : Pending) : Excludes 13 6 29 0x2a9a784656340201 :=
  shadow 0x2a9a784656340201 false true 0x201 0x78465634 0xbcac190c false [0]
    h.p0 (by decide +kernel)

theorem end6326 (h : Pending) : Excludes 13 6 29 0x6a8937576745132301 :=
  shadow 0x6a8937576745132301 false true 0x201 0x7860465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6327 (h : Pending) : Excludes 13 6 29 0x2989576745130201 :=
  shadow 0x2989576745130201 false true 0x201 0x68785634 0xbcac9c7867564534130c false [0]
    h.p0 (by decide +kernel)

theorem end6328 (h : Pending) : Excludes 13 6 29 0x698937576745132301 :=
  shadow 0x698937576745132301 false true 0x201 0x7860465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6329 : Excludes 13 6 29 0x9a6a3cacbc9a3868785614132301 :=
  early ThreeLayers.validThirteen 0x9a6a3cacbc9a3868785614132301 0x6a3cacbc9a3868785614132301 0 (0x9a,27,27,false,[]) (by decide +kernel)

theorem end6330 : Excludes 13 6 29 0x788c3a6aacbc9a68785614132301 :=
  early ThreeLayers.validThirteen 0x788c3a6aacbc9a68785614132301 0x8c3a6aacbc9a68785614132301 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end6331 : Excludes 13 6 29 0x3bbc5bbc8c6b6a8a9a78462445022301 :=
  early ThreeLayers.validThirteen 0x3bbc5bbc8c6b6a8a9a78462445022301 0xbc5bbc8c6b6a8a9a78462445022301 0 (0x3b,20,20,true,[11]) (by decide +kernel)

theorem end6332 (h : Pending) : Excludes 13 6 29 0x14785634120201 :=
  shadow 0x14785634120201 false true 0x32301 0x6745 0xbcac9c8c7c6c5c4c130c false [0]
    h.p1 (by decide +kernel)

theorem end6333 (h : Pending) : Excludes 13 6 29 0x2489576745130201 :=
  shadow 0x2489576745130201 true false 0x13340201 0x6725 0xbcac9c7c68453512 true [7]
    h.p3 (by decide +kernel)

theorem end6334 (h : Pending) : Excludes 13 6 29 0x25896745130201 :=
  shadow 0x25896745130201 false true 0x201 0x785634 0xbcac9c8c7c6c5c34130c false [0]
    h.p0 (by decide +kernel)

theorem end6335 (h : Pending) : Excludes 13 6 29 0x398925576745022301 :=
  shadow 0x398925576745022301 false true 0x201 0x3668785634 0xbcac9c7867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end6336 (h : Pending) : Excludes 13 6 29 0x5789671445132301 :=
  shadow 0x5789671445132301 false true 0x201 0x78465634 0xbcac9c8c7c6c36251c03 false [1]
    h.p0 (by decide +kernel)

theorem end6337 (h : Pending) : Excludes 13 6 29 0x148937576745132301 :=
  shadow 0x148937576745132301 false true 0x201 0x7860465634 0xbcac9c8c7c6c36251c03 false [1]
    h.p0 (by decide +kernel)

theorem end6338 (h : Pending) : Excludes 13 6 29 0x5989671514132301 :=
  shadow 0x5989671514132301 true false 0x5114132301 0x67 0xbcac9c15 true [9]
    h.p15 (by decide +kernel)

theorem end6339 (h : Pending) : Excludes 13 6 29 0x4989671445132301 :=
  shadow 0x4989671445132301 true false 0x24341201 0x6715 0xbcac9c8c483c2808 true [3]
    h.p8 (by decide +kernel)

theorem end6340 (h : Pending) : Excludes 13 6 29 0x4989671514132301 :=
  shadow 0x4989671514132301 true false 0x5114132301 0x67 0xbcac9c15 true [9]
    h.p15 (by decide +kernel)

theorem end6341 (h : Pending) : Excludes 13 6 29 0x398915576745022301 :=
  shadow 0x398915576745022301 false true 0x201 0x4668785634 0xbcac9c7867564523140c false [0]
    h.p0 (by decide +kernel)

theorem end6342 (h : Pending) : Excludes 13 6 29 0x6397989671545132301 :=
  shadow 0x6397989671545132301 false true 0x201 0x86878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6343 (h : Pending) : Excludes 13 6 29 0x48597989671545132301 :=
  shadow 0x48597989671545132301 false true 0x201 0x804878465634 0xbcac9c786c584c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end6344 (h : Pending) : Excludes 13 6 29 0x67989671545132301 :=
  shadow 0x67989671545132301 false true 0x201 0x6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6345 (h : Pending) : Excludes 13 6 29 0x7968785624130201 :=
  shadow 0x7968785624130201 false true 0x32301 0x675624 0xbcac9c8c7c03 false [7]
    h.p1 (by decide +kernel)

theorem end6346 (h : Pending) : Excludes 13 6 29 0x2989474656340201 :=
  shadow 0x2989474656340201 false true 0x201 0x47465634 0xbcac9c180c false [0]
    h.p0 (by decide +kernel)

theorem end6347 (h : Pending) : Excludes 13 6 29 0x593868785614132301 :=
  shadow 0x593868785614132301 false true 0x201 0x6047465634 0xbcac9c8c6c5c4736251403 false [5]
    h.p0 (by decide +kernel)

theorem end6348 (h : Pending) : Excludes 13 6 29 0x5878155614132301 :=
  shadow 0x5878155614132301 true false 0x155614132301 0 0xbcac9c8c true [8]
    h.p31 (by decide +kernel)

theorem end6349 (h : Pending) : Excludes 13 6 29 0x46397989671545132301 :=
  shadow 0x46397989671545132301 false false 0x37576745132301 0x18 0xbcac9c8c786c584c false [4]
    h.p53 (by decide +kernel)

theorem end6350 (h : Pending) : Excludes 13 6 29 0x6597989671545132301 :=
  shadow 0x6597989671545132301 false true 0x201 0x486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6351 (h : Pending) : Excludes 13 6 29 0x4878044656341201 :=
  shadow 0x4878044656341201 true false 0x144656341201 0 0xbcac9c8c01 true [8]
    h.p22 (by decide +kernel)

theorem end6352 (h : Pending) : Excludes 13 6 29 0x4878561514132301 :=
  shadow 0x4878561514132301 true false 0x165614132301 0 0xbcac9c8c true [8]
    h.p32 (by decide +kernel)

theorem end6353 (h : Pending) : Excludes 13 6 29 0x2878144656340201 :=
  shadow 0x2878144656340201 false true 0x201 0x74465634 0xbcac9c8c170c false [0]
    h.p0 (by decide +kernel)

theorem end6354 (h : Pending) : Excludes 13 6 29 0x4768785614132301 :=
  shadow 0x4768785614132301 false true 0x201 0x47465634 0xbcac9c8c6c5c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end6355 (h : Pending) : Excludes 13 6 29 0x6878161545132301 :=
  shadow 0x6878161545132301 true false 0x161335452301 0 0xbcac9c8c352402 true [8]
    h.p19 (by decide +kernel)

theorem end6356 (h : Pending) : Excludes 13 6 29 0x473868785614132301 :=
  shadow 0x473868785614132301 false true 0x201 0x6047465634 0xbcac9c8c6c5c4c36251403 false [4]
    h.p0 (by decide +kernel)

theorem end6357 (h : Pending) : Excludes 13 6 29 0x489576745132301 :=
  shadow 0x489576745132301 false true 0x201 0x78465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6358 (h : Pending) : Excludes 13 6 29 0x48937576745132301 :=
  shadow 0x48937576745132301 false true 0x201 0x7806465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6359 (h : Pending) : Excludes 13 6 29 0xa6a3cacbc9a3868785614132301 :=
  shadow 0xa6a3cacbc9a3868785614132301 true false 0x36671335452301 0x957a7989 0xbcac9c8c79675b4a39281703 true []
    h.p43 (by decide +kernel)

theorem end6360 (h : Pending) : Excludes 13 6 29 0x288c3a6aacbc9a68785614132301 :=
  shadow 0x288c3a6aacbc9a68785614132301 false false 0x37576745132301 0xa5159b9a89 0x9b8a7c69584b3a2c1908 false [2]
    h.p53 (by decide +kernel)

theorem end6361 (h : Pending) : Excludes 13 6 29 0x6878462445022301 :=
  shadow 0x6878462445022301 false true 0x66335452301 0 0xbcac9c8c453525170c false [0]
    h.p24 (by decide +kernel)

theorem end6362 (h : Pending) : Excludes 13 6 29 0x357989672445022301 :=
  shadow 0x357989672445022301 true false 0x13340201 0x687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6363 : Excludes 13 6 29 0x279bab89474656340201 :=
  shadow 0x279bab89474656340201 false false 0x5414132301 0x798967 0xbcac9a8c7a6c4a3c251a0c false [0]
    f12 (by decide +kernel)

theorem end6364 (h : Pending) : Excludes 13 6 29 0x3c9bab8937576745132301 :=
  shadow 0x3c9bab8937576745132301 true false 0x3645132301 0x8a9a78 0xbcac9c8c7c6b4b24150b true []
    h.p36 (by decide +kernel)

theorem end6365 : Excludes 13 6 29 0x139bab8937576745132301 :=
  early ThreeLayers.validThirteen 0x139bab8937576745132301 0x9bab8937576745132301 0 (0x13,20,20,false,[]) (by decide +kernel)

theorem end6367 : Excludes 13 6 29 0x2337576745132301 :=
  early ThreeLayers.validThirteen 0x2337576745132301 0x37576745132301 0 (0x23,20,20,false,[]) (by decide +kernel)

theorem end6369 (h : Pending) : Excludes 13 6 29 0x3c37576745132301 :=
  shadow 0x3c37576745132301 true false 0x3645132301 0 0x7c6747241507 true []
    h.p36 (by decide +kernel)

theorem end6372 (h : Pending) : Excludes 13 6 29 0x4aacbc9a3868785614132301 :=
  shadow 0x4aacbc9a3868785614132301 true false 0x9bab89576745132301 0x37 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end6373 (h : Pending) : Excludes 13 6 29 0xacbc9a48784656341201 :=
  shadow 0xacbc9a48784656341201 true false 0x78671335452301 0x9a 0x9b67574738281706 true [12]
    h.p46 (by decide +kernel)

theorem end6374 (h : Pending) : Excludes 13 6 29 0x46acbc9a68785614132301 :=
  shadow 0x46acbc9a68785614132301 true false 0x9bab89576745132301 0 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end6375 (h : Pending) : Excludes 13 6 29 0x355c5b9bab893715576745132301 :=
  shadow 0x355c5b9bab893715576745132301 false false 0x37576745132301 0x5b9bab8915 0x5c3c false [3]
    h.p53 (by decide +kernel)

theorem end6377 (h : Pending) : Excludes 13 6 29 0x353c3b9bab893715576745132301 :=
  shadow 0x353c3b9bab893715576745132301 false false 0x37576745132301 0x3b9bab8915 0x3c false [3]
    h.p53 (by decide +kernel)

theorem end6378 (h : Pending) : Excludes 13 6 29 0x468cacbc9a68785614132301 :=
  shadow 0x468cacbc9a68785614132301 true false 0x9bab89576745132301 0x7b 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end6379 (h : Pending) : Excludes 13 6 29 0x46acbc9a3868785614132301 :=
  shadow 0x46acbc9a3868785614132301 true false 0x9bab89576745132301 0x37 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end6380 (h : Pending) : Excludes 13 6 29 0x463cacbc9a3868785614132301 :=
  shadow 0x463cacbc9a3868785614132301 true false 0x9bab89576745132301 0x3b37 0xbcac9c8c7c6c45 true [6]
    h.p109 (by decide +kernel)

theorem end6381 (h : Pending) : Excludes 13 6 29 0xbcab397989671545132301 :=
  shadow 0xbcab397989671545132301 true false 0x78671335452301 0x9a 0xab9c897a6b352402 true []
    h.p46 (by decide +kernel)

theorem end6383 : Excludes 13 6 29 0x453b9bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x453b9bab8915576745132301 0x3b9bab8915576745132301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end6384 : Excludes 13 6 29 0x459bab8915576745132301 :=
  early ThreeLayers.validThirteen 0x459bab8915576745132301 0x9bab8915576745132301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end6385 (h : Pending) : Excludes 13 6 29 0x1778465634120201 :=
  shadow 0x1778465634120201 false false 0x201 0x46563412 0xbcac9c8c7c1c false [1]
    h.p0 (by decide +kernel)

theorem end6386 : Excludes 13 6 29 0x379a3868785614132301 :=
  early ThreeLayers.validThirteen 0x379a3868785614132301 0x9a3868785614132301 0 (0x37,16,16,false,[]) (by decide +kernel)

theorem end6387 (h : Pending) : Excludes 13 6 29 0x4c9a68785614132301 :=
  shadow 0x4c9a68785614132301 true false 0x231201 0x89576745 0x9a8a7a6a5a4a3c2a0a true [3]
    h.p2 (by decide +kernel)

theorem end6388 (h : Pending) : Excludes 13 6 29 0x3c9a3868785614132301 :=
  shadow 0x3c9a3868785614132301 true false 0x3645132301 0x8957 0xac9c8c6a5a4724150a true []
    h.p36 (by decide +kernel)

theorem end6389 : Excludes 13 6 29 0x459bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x459bab893715576745132301 0x9bab893715576745132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end6390 : Excludes 13 6 29 0x239bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x239bab893715576745132301 0x9bab893715576745132301 0 (0x23,20,20,false,[]) (by decide +kernel)

theorem end6391 (h : Pending) : Excludes 13 6 29 0x57989671445132301 :=
  shadow 0x57989671445132301 false true 0x201 0x6878562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6392 (h : Pending) : Excludes 13 6 29 0x1268785624130201 :=
  shadow 0x1268785624130201 false false 0x201 0x57674523 0xbcac9c8c7c6c5c4c3c1c false [1]
    h.p0 (by decide +kernel)

theorem end6393 (h : Pending) : Excludes 13 6 29 0x1c576745130201 :=
  shadow 0x1c576745130201 true false 0x13340201 0x56 0x7c5647 true [7]
    h.p3 (by decide +kernel)

theorem end6394 (h : Pending) : Excludes 13 6 29 0x2c576745022301 :=
  shadow 0x2c576745022301 false false 0x201 0x465634 0x675747372c170c false [0]
    h.p0 (by decide +kernel)

theorem end6395 (h : Pending) : Excludes 13 6 29 0x1c576745022301 :=
  shadow 0x1c576745022301 false true 0x201 0x465634 0x67574737120c false [0]
    h.p0 (by decide +kernel)

theorem end6397 : Excludes 13 6 29 0x47989671445132301 :=
  early ThreeLayers.validThirteen 0x47989671445132301 0x7989671445132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6398 : Excludes 13 6 29 0x4589576745132301 :=
  early ThreeLayers.validThirteen 0x4589576745132301 0x89576745132301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end6399 : Excludes 13 6 29 0x458937576745132301 :=
  early ThreeLayers.validThirteen 0x458937576745132301 0x8937576745132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end6401 (h : Pending) : Excludes 13 6 29 0x499a68785614132301 :=
  shadow 0x499a68785614132301 true false 0x231201 0x68785614 0xbcac9c493c291209 true [3]
    h.p2 (by decide +kernel)

theorem end6402 (h : Pending) : Excludes 13 6 29 0x4c7989671445132301 :=
  shadow 0x4c7989671445132301 true false 0x231201 0x68785614 0x89796959493c2909 true [3]
    h.p2 (by decide +kernel)

theorem end6403 (h : Pending) : Excludes 13 6 29 0x4a397989671545132301 :=
  shadow 0x4a397989671545132301 false false 0x37576745132301 0x18 0xbcac9c8c786c584c false [4]
    h.p53 (by decide +kernel)

theorem end6404 (h : Pending) : Excludes 13 6 29 0x499a3868785614132301 :=
  shadow 0x499a3868785614132301 false false 0x37576745132301 0x18 0xbcac9c8c7c6c5c4c false [4]
    h.p53 (by decide +kernel)

theorem end6405 (h : Pending) : Excludes 13 6 29 0x3c79896745341201 :=
  shadow 0x3c79896745341201 true false 0x3656341201 0x78 0x9c78695645 true [9]
    h.p10 (by decide +kernel)

theorem end6406 (h : Pending) : Excludes 13 6 29 0x399a3868785614132301 :=
  shadow 0x399a3868785614132301 false false 0x37576745132301 0x18 0xbcac9c786858483c false [3]
    h.p53 (by decide +kernel)

theorem end6408 (h : Pending) : Excludes 13 6 29 0x4c9a3868785614132301 :=
  shadow 0x4c9a3868785614132301 true false 0x231201 0x89576745 0xac9c8c7a6a5a4a372a0a true []
    h.p2 (by decide +kernel)

theorem end6409 (h : Pending) : Excludes 13 6 29 0x46bc684a288a9a78144656340201 :=
  shadow 0x46bc684a288a9a78144656340201 true false 0x35397989671545132301 0xab 0xbcac89685846362717 true []
    h.p125 (by decide +kernel)

theorem end6410 (h : Pending) : Excludes 13 6 29 0x5c3c3b9bab893715576745132301 :=
  shadow 0x5c3c3b9bab893715576745132301 true false 0x9bab89576745132301 0x3b3715 0 true [12]
    h.p109 (by decide +kernel)

theorem end6411 (h : Pending) : Excludes 13 6 29 0x3c5c5b9bab893715576745132301 :=
  shadow 0x3c5c5b9bab893715576745132301 true false 0x9bab89576745132301 0x5b3715 0 true [12]
    h.p109 (by decide +kernel)

theorem end6412 : Excludes 13 6 29 0x453b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x453b9bab893715576745132301 0x3b9bab893715576745132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end6413 : Excludes 13 6 29 0x235b9bab893715576745132301 :=
  early ThreeLayers.validThirteen 0x235b9bab893715576745132301 0x5b9bab893715576745132301 0 (0x23,20,20,false,[]) (by decide +kernel)

theorem end6414 (h : Pending) : Excludes 13 6 29 0x349a3868785614132301 :=
  shadow 0x349a3868785614132301 true false 0x624656341201 0x78 0xbcac8c79695649362909 true []
    h.p59 (by decide +kernel)

theorem end6415 : Excludes 13 6 29 0x466a8a9a784656341201 :=
  early ThreeLayers.validThirteen 0x466a8a9a784656341201 0x6a8a9a784656341201 0 (0x46,23,23,false,[]) (by decide +kernel)

theorem end6416 (h : Pending) : Excludes 13 6 29 0x1c465634120201 :=
  shadow 0x1c465634120201 false false 0x201 0x465634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end6419 : Excludes 13 6 29 0x468785614132301 :=
  early ThreeLayers.validThirteen 0x468785614132301 0x68785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6420 : Excludes 13 6 29 0x43868785614132301 :=
  early ThreeLayers.validThirteen 0x43868785614132301 0x3868785614132301 0 (4,18,18,false,[]) (by decide +kernel)

theorem end6423 (h : Pending) : Excludes 13 6 29 0x34397989671545132301 :=
  shadow 0x34397989671545132301 false false 0x37576745132301 0x18 0xbcac9c8c786c584c3c false [3]
    h.p53 (by decide +kernel)

theorem end6424 (h : Pending) : Excludes 13 6 29 0x3c397989671545132301 :=
  shadow 0x3c397989671545132301 true false 0x3645132301 0x5878 0x9c78695847241509 true []
    h.p36 (by decide +kernel)

theorem end6425 (h : Pending) : Excludes 13 6 29 0x598947672445022301 :=
  shadow 0x598947672445022301 false true 0x201 0x5878355634 0xbcac9c8c78675c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end6426 (h : Pending) : Excludes 13 6 29 0x398947672445022301 :=
  shadow 0x398947672445022301 true false 0x13340201 0x783656 0xbcac9c786858483812 true [9]
    h.p3 (by decide +kernel)

theorem end6427 (h : Pending) : Excludes 13 6 29 0x358947672445022301 :=
  shadow 0x358947672445022301 true false 0x13340201 0x783656 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6428 : Excludes 13 6 29 0x489a7814465634120201 :=
  shadow 0x489a7814465634120201 false false 0x37670335452301 0x89 0xbcac9c8c7c6c5c4c3c2c1c0c false [0]
    f44 (by decide +kernel)

theorem end6429 (h : Pending) : Excludes 13 6 29 0x1c47672445022301 :=
  shadow 0x1c47672445022301 false true 0x201 0x36561334 0x67574737120c false [0]
    h.p0 (by decide +kernel)

theorem end6430 (h : Pending) : Excludes 13 6 29 0x5c47672445022301 :=
  shadow 0x5c47672445022301 false true 0x201 0x16563134 0x6757473423170c false [0]
    h.p0 (by decide +kernel)

theorem end6431 (h : Pending) : Excludes 13 6 29 0x3a6a3cacbc9a3868785614132301 :=
  shadow 0x3a6a3cacbc9a3868785614132301 true false 0x35397989671545132301 0x7a 0xab9c8c675b4a281706 true []
    h.p125 (by decide +kernel)

theorem end6432 (h : Pending) : Excludes 13 6 29 0x188c3a6aacbc9a68785614132301 :=
  shadow 0x188c3a6aacbc9a68785614132301 false false 0x37ab79896735452301 0x59b71b 0xbcac9b8a7c6b5a4c3b2a1c false [1]
    h.p80 (by decide +kernel)

theorem end6433 (h : Pending) : Excludes 13 6 29 0x1a6a3cacbc9a3868785614132301 :=
  shadow 0x1a6a3cacbc9a3868785614132301 false false 0x37576745132301 0x593b9bab89 0xbcac9c8c7c6c5c4c1c false [1]
    h.p53 (by decide +kernel)

theorem end6434 (h : Pending) : Excludes 13 6 29 0x3a5c5b9bab893715576745132301 :=
  shadow 0x3a5c5b9bab893715576745132301 false false 0x37576745132301 0x5b5a9a8915 0xbcac3c false [3]
    h.p53 (by decide +kernel)

theorem end6435 (h : Pending) : Excludes 13 6 29 0x8c3c3b9bab893715576745132301 :=
  shadow 0x8c3c3b9bab893715576745132301 true false 0x9bab89576745132301 0x3b3715 0 true [12]
    h.p109 (by decide +kernel)

theorem end6436 (h : Pending) : Excludes 13 6 29 0x8c5c5b9bab893715576745132301 :=
  shadow 0x8c5c5b9bab893715576745132301 true false 0x9bab89576745132301 0x5b3715 0 true [12]
    h.p109 (by decide +kernel)

theorem end6438 (h : Pending) : Excludes 13 6 29 0x13784656340201 :=
  shadow 0x13784656340201 true false 0x13340201 0x56 0xbcac9c8c6c57 true [6]
    h.p3 (by decide +kernel)

theorem end6439 (h : Pending) : Excludes 13 6 29 0x5878462445022301 :=
  shadow 0x5878462445022301 false true 0x201 0x57355634 0xbcac9c8c7c675c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end6440 (h : Pending) : Excludes 13 6 29 0x58784656340201 :=
  shadow 0x58784656340201 false false 0x201 0x674534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end6441 : Excludes 13 6 29 0x494a8a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x494a8a9a78144656340201 0x4a8a9a78144656340201 0 (0x49,16,16,false,[]) (by decide +kernel)

theorem end6442 (h : Pending) : Excludes 13 6 29 0x9b6a8a9a784656341201 :=
  shadow 0x9b6a8a9a784656341201 false true 0x201 0x698978465634 0xbcac9c1201 false [9]
    h.p0 (by decide +kernel)

theorem end6443 (h : Pending) : Excludes 13 6 29 0x9b8a9a784656341201 :=
  shadow 0x9b8a9a784656341201 false true 0x201 0x8978465634 0xbcac9c1201 false [9]
    h.p0 (by decide +kernel)

theorem end6444 (h : Pending) : Excludes 13 6 29 0x28784656340201 :=
  shadow 0x28784656340201 false true 0x201 0x465634 0xbcac9c8c170c false [0]
    h.p0 (by decide +kernel)

theorem end6445 (h : Pending) : Excludes 13 6 29 0x6837576745132301 :=
  shadow 0x6837576745132301 false true 0x201 0x60465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6446 (h : Pending) : Excludes 13 6 29 0x4a9a3868785614132301 :=
  shadow 0x4a9a3868785614132301 true false 0x24341201 0x687856 0xbcac9c8c49382909 true []
    h.p8 (by decide +kernel)

theorem end6447 (h : Pending) : Excludes 13 6 29 0x4a9a68785614132301 :=
  shadow 0x4a9a68785614132301 true false 0x24341201 0x687856 0xbcac9c493c2909 true [3]
    h.p8 (by decide +kernel)

theorem end6450 (h : Pending) : Excludes 13 6 29 0x5a3c3b9bab893715576745132301 :=
  shadow 0x5a3c3b9bab893715576745132301 false false 0x37576745132301 0x3b3a9a8915 0xbcac5c false [5]
    h.p53 (by decide +kernel)

theorem end6451 (h : Pending) : Excludes 13 6 29 0x1a9a4878465634120201 :=
  shadow 0x1a9a4878465634120201 true false 0x4878465634120201 0 0xbcac true [10]
    h.p66 (by decide +kernel)

theorem end6452 (h : Pending) : Excludes 13 6 29 0x1578465634120201 :=
  shadow 0x1578465634120201 false false 0x201 0x67453412 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end6453 (h : Pending) : Excludes 13 6 29 0x4a9a785614132301 :=
  shadow 0x4a9a785614132301 true false 0x24341201 0x7856 0xbcac9c493c2909 true [3]
    h.p8 (by decide +kernel)

theorem end6454 (h : Pending) : Excludes 13 6 29 0x3a9a784656341201 :=
  shadow 0x3a9a784656341201 true false 0x3656341201 0x78 0xbcac6c59 true [6]
    h.p10 (by decide +kernel)

theorem end6455 : Excludes 13 6 29 0x58ab597989671545132301 :=
  early ThreeLayers.validThirteen 0x58ab597989671545132301 0xab597989671545132301 0 (0x58,20,20,false,[]) (by decide +kernel)

theorem end6456 : Excludes 13 6 29 0x1447672445022301 :=
  early ThreeLayers.validThirteen 0x1447672445022301 0x47672445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end6457 (h : Pending) : Excludes 13 6 29 0x3878462445022301 :=
  shadow 0x3878462445022301 true false 0x2445131201 0x67 0xbcac9c8c6747371301 true [8]
    h.p16 (by decide +kernel)

theorem end6458 (h : Pending) : Excludes 13 6 29 0x388a9a784656341201 :=
  shadow 0x388a9a784656341201 true false 0x3656341201 0x4878 0xbcac796857 true [10]
    h.p10 (by decide +kernel)

theorem end6459 (h : Pending) : Excludes 13 6 29 0x1568785624130201 :=
  shadow 0x1568785624130201 true false 0x13340201 0x6725 0xbcac9c8c6745 true [8]
    h.p3 (by decide +kernel)

theorem end6460 (h : Pending) : Excludes 13 6 29 0x2568785614132301 :=
  shadow 0x2568785614132301 false true 0x32301 0x576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end6461 (h : Pending) : Excludes 13 6 29 0x253868785614132301 :=
  shadow 0x253868785614132301 false true 0x32301 0x7576745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end6462 (h : Pending) : Excludes 13 6 29 0x5784656341201 :=
  shadow 0x5784656341201 false true 0x201 0x674534 0xbcac9c8c7c6c5c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end6463 (h : Pending) : Excludes 13 6 29 0x68576745130201 :=
  shadow 0x68576745130201 false true 0x32301 0x5645 0xbcac9c8c7c6c03 false [6]
    h.p1 (by decide +kernel)

theorem end6464 (h : Pending) : Excludes 13 6 29 0x287856340201 :=
  shadow 0x287856340201 false true 0x201 0x5634 0xbcac9c8c170c false [0]
    h.p0 (by decide +kernel)

theorem end6465 (h : Pending) : Excludes 13 6 29 0x276745022301 :=
  shadow 0x276745022301 false true 0x32301 0x45 0xbcac9c8c7c23160c false [0]
    h.p1 (by decide +kernel)

theorem end6466 (h : Pending) : Excludes 13 6 29 0x145634120201 :=
  shadow 0x145634120201 false true 0x32301 0x45 0xbcac9c8c7c6c5c4c130c false [0]
    h.p1 (by decide +kernel)

theorem end6467 (h : Pending) : Excludes 13 6 29 0x47671445132301 :=
  shadow 0x47671445132301 true false 0x24341201 0x15 0xbcac9c8c7c6c463c2606 true [3]
    h.p8 (by decide +kernel)

theorem end6468 (h : Pending) : Excludes 13 6 29 0x47671514132301 :=
  shadow 0x47671514132301 true false 0x5114132301 0 0xbcac9c8c7c15 true [7]
    h.p15 (by decide +kernel)

theorem end6469 (h : Pending) : Excludes 13 6 29 0x24576745130201 :=
  shadow 0x24576745130201 true false 0x13340201 0x25 0xbcac9c8c7c453512 true [7]
    h.p3 (by decide +kernel)

theorem end6470 (h : Pending) : Excludes 13 6 29 0x256745130201 :=
  shadow 0x256745130201 false true 0x201 0x5634 0xbcac9c8c7c6c5c34130c false [0]
    h.p0 (by decide +kernel)

theorem end6471 (h : Pending) : Excludes 13 6 29 0x57671445132301 :=
  shadow 0x57671445132301 false true 0x201 0x465634 0xbcac9c8c7c6c36251c03 false [1]
    h.p0 (by decide +kernel)

theorem end6472 (h : Pending) : Excludes 13 6 29 0x1437576745132301 :=
  shadow 0x1437576745132301 false true 0x201 0x60465634 0xbcac9c8c7c6c36251c03 false [1]
    h.p0 (by decide +kernel)

theorem end6473 (h : Pending) : Excludes 13 6 29 0x57671514132301 :=
  shadow 0x57671514132301 true false 0x5114132301 0 0xbcac9c8c7c15 true [7]
    h.p15 (by decide +kernel)

theorem end6474 : Excludes 13 6 29 0x38397989671545132301 :=
  early ThreeLayers.validThirteen 0x38397989671545132301 0x397989671545132301 0 (0x38,16,16,false,[]) (by decide +kernel)

theorem end6475 (h : Pending) : Excludes 13 6 29 0x578a9a784656341201 :=
  shadow 0x578a9a784656341201 false true 0x201 0x7989674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end6476 (h : Pending) : Excludes 13 6 29 0x3547672445022301 :=
  shadow 0x3547672445022301 true false 0x13340201 0x3656 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6477 (h : Pending) : Excludes 13 6 29 0x4576745132301 :=
  shadow 0x4576745132301 false true 0x201 0x465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6478 (h : Pending) : Excludes 13 6 29 0x437576745132301 :=
  shadow 0x437576745132301 false true 0x201 0x6465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6479 (h : Pending) : Excludes 13 6 29 0x3647672445022301 :=
  shadow 0x3647672445022301 true false 0x13340201 0x3656 0xbcac9c8c7c6c453512 true [6]
    h.p3 (by decide +kernel)

theorem end6480 (h : Pending) : Excludes 13 6 29 0x5647672445022301 :=
  shadow 0x5647672445022301 false true 0x611545132301 0 0xbcac9c8c7c6c5c4535251303 false [5]
    h.p27 (by decide +kernel)

theorem end6482 : Excludes 13 6 29 0x598925576745022301 :=
  shadow 0x598925576745022301 false false 0x37670335452301 0 0xbcac9c8c786c584c382c180c false [0]
    f44 (by decide +kernel)

theorem end6483 : Excludes 13 6 29 0x487814465634120201 :=
  shadow 0x487814465634120201 false false 0x37670335452301 0 0xbcac9c8c7c6c5c4c3c2c1c0c false [0]
    f44 (by decide +kernel)

theorem end6484 (h : Pending) : Excludes 13 6 29 0x5c3b9bab8915576745132301 :=
  shadow 0x5c3b9bab8915576745132301 true false 0x361335452301 0x8a9a78 0xbc9a8a7a6b5a4b3a2b0b true []
    h.p21 (by decide +kernel)

theorem end6485 (h : Pending) : Excludes 13 6 29 0x5c9bab8915576745132301 :=
  shadow 0x5c9bab8915576745132301 true false 0x361335452301 0x8a9a78 0xbcac9c8c7c6b5c4b3c2b0b true [3]
    h.p21 (by decide +kernel)

theorem end6486 (h : Pending) : Excludes 13 6 29 0x3c9bab893715576745132301 :=
  shadow 0x3c9bab893715576745132301 true false 0x3645132301 0x8a9a7851 0xbcac9c8c7c6b4b24150b true []
    h.p36 (by decide +kernel)

theorem end6487 (h : Pending) : Excludes 13 6 29 0x3c5b9bab893715576745132301 :=
  shadow 0x3c5b9bab893715576745132301 true false 0x3645132301 0x1a8a9a7851 0xbcac9c8c7c6b4b24150b true []
    h.p36 (by decide +kernel)

theorem end6489 (h : Pending) : Excludes 13 6 29 0x5c9bab893715576745132301 :=
  shadow 0x5c9bab893715576745132301 true false 0x361335452301 0x8a9a78 0xbcac9c8c7c6b4b352b0b true []
    h.p21 (by decide +kernel)

theorem end6490 (h : Pending) : Excludes 13 6 29 0x5c3b9bab893715576745132301 :=
  shadow 0x5c3b9bab893715576745132301 true false 0x361335452301 0x5a8a9a78 0xbcac9c8c7c6b4b352b0b true []
    h.p21 (by decide +kernel)

theorem end6491 (h : Pending) : Excludes 13 6 29 0x3a9bab893715576745132301 :=
  shadow 0x3a9bab893715576745132301 false false 0x37576745132301 0x9a8915 0xbcac3c false [3]
    h.p53 (by decide +kernel)

theorem end6492 (h : Pending) : Excludes 13 6 29 0x3a3b9bab893715576745132301 :=
  shadow 0x3a3b9bab893715576745132301 false false 0x37576745132301 0x3a9a8915 0xbcac3c false [3]
    h.p53 (by decide +kernel)

theorem end6494 (h : Pending) : Excludes 13 6 29 0x5a9bab893715576745132301 :=
  shadow 0x5a9bab893715576745132301 false false 0x37576745132301 0x9a8915 0xbcac5c false [5]
    h.p53 (by decide +kernel)

theorem end6495 (h : Pending) : Excludes 13 6 29 0x5746672445022301 :=
  shadow 0x5746672445022301 false true 0x201 0x51355634 0xbcac9c8c7c6c5c45362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end6496 (h : Pending) : Excludes 13 6 29 0x26576745022301 :=
  shadow 0x26576745022301 false true 0x201 0x355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end6497 (h : Pending) : Excludes 13 6 29 0x5c4656340201 :=
  shadow 0x5c4656340201 false false 0x201 0x4134 0x6c5c26150c false [0]
    h.p0 (by decide +kernel)

theorem end6498 (h : Pending) : Excludes 13 6 29 0x7989474656340201 :=
  shadow 0x7989474656340201 true false 0x24341201 0x5756 0xbcac9c6c4638271605 true [6]
    h.p8 (by decide +kernel)

theorem end6499 (h : Pending) : Excludes 13 6 29 0x8c784656340201 :=
  shadow 0x8c784656340201 false true 0x201 0x465634 0x28170c false [0]
    h.p0 (by decide +kernel)

theorem end6500 : Excludes 13 6 29 0x786a8a9a784656341201 :=
  early ThreeLayers.validThirteen 0x786a8a9a784656341201 0x6a8a9a784656341201 0 (0x78,25,25,false,[]) (by decide +kernel)

theorem end6501 : Excludes 13 6 29 0x788a9a784656341201 :=
  early ThreeLayers.validThirteen 0x788a9a784656341201 0x8a9a784656341201 0 (0x78,25,25,true,[10]) (by decide +kernel)

theorem end6502 (h : Pending) : Excludes 13 6 29 0x359bab893715576745132301 :=
  shadow 0x359bab893715576745132301 true false 0x351545132301 0x798967 0xbc9c8a7c6a4a2a0a true []
    h.p62 (by decide +kernel)

theorem end6503 (h : Pending) : Excludes 13 6 29 0x49ab6968785614132301 :=
  shadow 0x49ab6968785614132301 true false 0x27474656341201 0x89 0xbc9c8a7c6a5c4a3c2a0a true [3]
    h.p61 (by decide +kernel)

theorem end6504 (h : Pending) : Excludes 13 6 29 0x49ab693868785614132301 :=
  shadow 0x49ab693868785614132301 true false 0x27474656341201 0x89 0xbcac9a8c7a6a564a362a0a true []
    h.p61 (by decide +kernel)

theorem end6506 (h : Pending) : Excludes 13 6 29 0x3a5b9bab893715576745132301 :=
  shadow 0x3a5b9bab893715576745132301 false false 0x37576745132301 0x5a9a8915 0xbcac3c false [3]
    h.p53 (by decide +kernel)

theorem end6507 (h : Pending) : Excludes 13 6 29 0x5a3b9bab893715576745132301 :=
  shadow 0x5a3b9bab893715576745132301 false false 0x37576745132301 0x3a9a8915 0xbcac5c false [5]
    h.p53 (by decide +kernel)

theorem end6509 : Excludes 13 6 29 0x238937576745132301 :=
  early ThreeLayers.validThirteen 0x238937576745132301 0x8937576745132301 0 (0x23,20,20,false,[]) (by decide +kernel)

theorem end6510 : Excludes 13 6 29 0x138937576745132301 :=
  early ThreeLayers.validThirteen 0x138937576745132301 0x8937576745132301 0 (0x13,20,20,false,[]) (by decide +kernel)

theorem end6511 (h : Pending) : Excludes 13 6 29 0x134656340201 :=
  shadow 0x134656340201 true false 0x13340201 0 0xbcac9c8c7c6c true [6]
    h.p3 (by decide +kernel)

theorem end6514 : Excludes 13 6 29 0x45576745132301 :=
  early ThreeLayers.validThirteen 0x45576745132301 0x576745132301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end6515 : Excludes 13 6 29 0x4537576745132301 :=
  early ThreeLayers.validThirteen 0x4537576745132301 0x37576745132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end6516 : Excludes 13 6 29 0x373868785614132301 :=
  early ThreeLayers.validThirteen 0x373868785614132301 0x3868785614132301 0 (0x37,16,16,false,[]) (by decide +kernel)

theorem end6518 (h : Pending) : Excludes 13 6 29 0x343868785614132301 :=
  shadow 0x343868785614132301 true false 0x624656341201 0 0xbcac9c8c675647362707 true []
    h.p59 (by decide +kernel)

theorem end6519 (h : Pending) : Excludes 13 6 29 0x4c68785614132301 :=
  shadow 0x4c68785614132301 true false 0x231201 0x576745 0x786858483c2808 true [3]
    h.p2 (by decide +kernel)

theorem end6520 (h : Pending) : Excludes 13 6 29 0x3c3868785614132301 :=
  shadow 0x3c3868785614132301 true false 0x3645132301 0x57 0x8c685847241508 true []
    h.p36 (by decide +kernel)

theorem end6521 (h : Pending) : Excludes 13 6 29 0x4c3868785614132301 :=
  shadow 0x4c3868785614132301 true false 0x231201 0x576745 0x8c78685848372808 true []
    h.p2 (by decide +kernel)

theorem end6522 (h : Pending) : Excludes 13 6 29 0x46684a288a9a78144656340201 :=
  shadow 0x46684a288a9a78144656340201 true false 0x35397989671545132301 0 0xbcac89685846362717 true []
    h.p125 (by decide +kernel)

theorem end6523 (h : Pending) : Excludes 13 6 29 0x6bab79896745341201 :=
  shadow 0x6bab79896745341201 true false 0x786745341201 0x9a 0xbc9c897a67 true [9]
    h.p30 (by decide +kernel)

theorem end6524 (h : Pending) : Excludes 13 6 29 0x3546672445022301 :=
  shadow 0x3546672445022301 true false 0x13340201 0x3556 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6525 (h : Pending) : Excludes 13 6 29 0x5bab893715576745132301 :=
  shadow 0x5bab893715576745132301 true false 0x37671335452301 0x89 0xbc7c6a4a352a0a true []
    h.p45 (by decide +kernel)

theorem end6526 (h : Pending) : Excludes 13 6 29 0x7bab89474656341201 :=
  shadow 0x7bab89474656341201 true false 0x24341201 0x896756 0xbc6c463a271605 true [6]
    h.p8 (by decide +kernel)

theorem end6527 (h : Pending) : Excludes 13 6 29 0x3bab893715576745132301 :=
  shadow 0x3bab893715576745132301 true false 0x3545132301 0x897167 0xbc7c574a26170a true []
    h.p63 (by decide +kernel)

theorem end6528 (h : Pending) : Excludes 13 6 29 0x3746672445022301 :=
  shadow 0x3746672445022301 true false 0x13340201 0x3556 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end6529 (h : Pending) : Excludes 13 6 29 0x37672445022301 :=
  shadow 0x37672445022301 true false 0x13340201 0x56 0xbcac9c8c7c56463612 true [7]
    h.p3 (by decide +kernel)

theorem end6530 (h : Pending) : Excludes 13 6 29 0x3679896745341201 :=
  shadow 0x3679896745341201 true false 0x3656341201 0x78 0xbcac9c785645 true [9]
    h.p10 (by decide +kernel)

theorem end6531 (h : Pending) : Excludes 13 6 29 0x14576745130201 :=
  shadow 0x14576745130201 true false 0x13340201 0x56 0xbcac9c8c7c56 true [7]
    h.p3 (by decide +kernel)

theorem end6532 : Excludes 13 6 29 0x2789474656340201 :=
  shadow 0x2789474656340201 false false 0x5414132301 0x67 0xbcac9c8c786c483c25180c false [0]
    f12 (by decide +kernel)

theorem end6533 (h : Pending) : Excludes 13 6 29 0x59784656341201 :=
  shadow 0x59784656341201 false true 0x201 0x674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end6534 : Excludes 13 6 29 0x2858576745022301 :=
  shadow 0x2858576745022301 false false 0x455614132301 0 0xbcac9c8c7c6c574c3624170c false [0]
    f26 (by decide +kernel)

theorem end6535 (h : Pending) : Excludes 13 6 29 0x2545022301 :=
  shadow 0x2545022301 false true 0x32301 0 0xbcac9c8c7c6c5c23140c false [0]
    h.p1 (by decide +kernel)

theorem end6536 (h : Pending) : Excludes 13 6 29 0x1434120201 :=
  shadow 0x1434120201 false true 0x32301 0 0xbcac9c8c7c6c5c4c130c false [0]
    h.p1 (by decide +kernel)

theorem end6537 (h : Pending) : Excludes 13 6 29 0x15465634120201 :=
  shadow 0x15465634120201 false false 0x201 0x453412 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end6538 (h : Pending) : Excludes 13 6 29 0x54656341201 :=
  shadow 0x54656341201 false true 0x201 0x4534 0xbcac9c8c7c6c5c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end6539 (h : Pending) : Excludes 13 6 29 0x2656340201 :=
  shadow 0x2656340201 false true 0x201 0x34 0xbcac9c8c7c6c150c false [0]
    h.p0 (by decide +kernel)

theorem end6540 (h : Pending) : Excludes 13 6 29 0x2545130201 :=
  shadow 0x2545130201 false true 0x201 0x34 0xbcac9c8c7c6c5c34130c false [0]
    h.p0 (by decide +kernel)

theorem end6541 (h : Pending) : Excludes 13 6 29 0x48785614132301 :=
  shadow 0x48785614132301 true false 0x24341201 0x56 0xbcac9c8c7c473c2707 true [3]
    h.p8 (by decide +kernel)

theorem end6542 (h : Pending) : Excludes 13 6 29 0x38784656341201 :=
  shadow 0x38784656341201 true false 0x3656341201 0 0xbcac9c8c6c57 true [6]
    h.p10 (by decide +kernel)

theorem end6543 : Excludes 13 6 29 0x58597989671545132301 :=
  early ThreeLayers.validThirteen 0x58597989671545132301 0x597989671545132301 0 (0x58,20,20,false,[]) (by decide +kernel)

theorem end6544 (h : Pending) : Excludes 13 6 29 0x4a6aacbc9a68785614132301 :=
  shadow 0x4a6aacbc9a68785614132301 true false 0x9bab89576745132301 0x59 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end6545 (h : Pending) : Excludes 13 6 29 0x488c6aacbc9a68785614132301 :=
  shadow 0x488c6aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b59 0xbcac9c8c675747 true [8]
    h.p109 (by decide +kernel)

theorem end6546 (h : Pending) : Excludes 13 6 29 0x4a6aacbc9a3868785614132301 :=
  shadow 0x4a6aacbc9a3868785614132301 true false 0x9bab89576745132301 0x5937 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end6547 (h : Pending) : Excludes 13 6 29 0x4a8c6aacbc9a68785614132301 :=
  shadow 0x4a8c6aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b59 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end6548 (h : Pending) : Excludes 13 6 29 0x343a6aacbc9a68785614132301 :=
  shadow 0x343a6aacbc9a68785614132301 true false 0x9bab89576745132301 0x3959 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end6549 (h : Pending) : Excludes 13 6 29 0xacbc9a786745341201 :=
  shadow 0xacbc9a786745341201 true false 0x786745341201 0x9a 0x9b true [12]
    h.p30 (by decide +kernel)

theorem end6550 (h : Pending) : Excludes 13 6 29 0x35672445022301 :=
  shadow 0x35672445022301 true false 0x13340201 0x56 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6551 (h : Pending) : Excludes 13 6 29 0x3578462445022301 :=
  shadow 0x3578462445022301 true false 0x13340201 0x6735 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6552 (h : Pending) : Excludes 13 6 29 0x35477989672445022301 :=
  shadow 0x35477989672445022301 true false 0x13340201 0x36687856 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6553 (h : Pending) : Excludes 13 6 29 0x346a3cacbc9a3868785614132301 :=
  shadow 0x346a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x593b37 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end6554 (h : Pending) : Excludes 13 6 29 0x348c3a6aacbc9a68785614132301 :=
  shadow 0x348c3a6aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b3959 0xbcac9c8c7c6c5c4c true [4]
    h.p109 (by decide +kernel)

theorem end6555 : Excludes 13 6 29 0x4a699a68785614132301 :=
  shadow 0x4a699a68785614132301 false false 0x5414132301 0x798967 0xbcac89786c5645 false [6]
    f12 (by decide +kernel)

theorem end6556 (h : Pending) : Excludes 13 6 29 0x3526466745022301 :=
  shadow 0x3526466745022301 false true 0x201 0x35155634 0xbcac9c8c7c6c5c23140c false [0]
    h.p0 (by decide +kernel)

theorem end6557 : Excludes 13 6 29 0x49699a68785614132301 :=
  shadow 0x49699a68785614132301 false false 0x4668785614132301 0 0xbcac9c6c false [6]
    f71 (by decide +kernel)

theorem end6558 : Excludes 13 6 29 0x28488a9a784656340201 :=
  shadow 0x28488a9a784656340201 false false 0x8515576745132301 0 0xbcac9c796c58493c28190c false [0]
    f73 (by decide +kernel)

theorem end6559 (h : Pending) : Excludes 13 6 29 0x8a79896745341201 :=
  shadow 0x8a79896745341201 false true 0x201 0x78674534 0xbcac9c8c1201 false [8]
    h.p0 (by decide +kernel)

theorem end6560 (h : Pending) : Excludes 13 6 29 0x488c3a6aacbc9a68785614132301 :=
  shadow 0x488c3a6aacbc9a68785614132301 true false 0x9bab89576745132301 0x7b3959 0xbcac9c8c675747 true [8]
    h.p109 (by decide +kernel)

theorem end6561 (h : Pending) : Excludes 13 6 29 0x4a6a3cacbc9a3868785614132301 :=
  shadow 0x4a6a3cacbc9a3868785614132301 true false 0x9bab89576745132301 0x593b37 0xbcac8979695949 true [10]
    h.p109 (by decide +kernel)

theorem end6562 (h : Pending) : Excludes 13 6 29 0x352445022301 :=
  shadow 0x352445022301 true false 0x13340201 0 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6563 (h : Pending) : Excludes 13 6 29 0x24340201 :=
  shadow 0x24340201 false true 0x201 0 0xbcac9c8c7c6c5c4c130c false [0]
    h.p0 (by decide +kernel)

theorem end6565 (h : Pending) : Excludes 13 6 29 0x35462445022301 :=
  shadow 0x35462445022301 true false 0x13340201 0x35 0xbcac9c8c7c6c5c3412 true [5]
    h.p3 (by decide +kernel)

theorem end6566 (h : Pending) : Excludes 13 6 29 0x465614132301 :=
  shadow 0x465614132301 true false 0x24341201 0 0xbcac9c8c7c6c5c453c2505 true [3]
    h.p8 (by decide +kernel)

theorem end6567 : Excludes 13 6 29 0x27474656340201 :=
  shadow 0x27474656340201 false false 0x5414132301 0 0xbcac9c8c7c6c463c25160c false [0]
    f12 (by decide +kernel)

theorem end6568 (h : Pending) : Excludes 13 6 29 0x574656341201 :=
  shadow 0x574656341201 false true 0x201 0x4534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end6569 : Excludes 13 6 29 0x1337576745132301 :=
  early ThreeLayers.validThirteen 0x1337576745132301 0x37576745132301 0 (0x13,20,20,false,[]) (by decide +kernel)

theorem end6571 (h : Pending) : Excludes 13 6 29 0x59893715576745132301 :=
  shadow 0x59893715576745132301 true false 0x37671335452301 0 0xbcac9c7c6848352808 true []
    h.p45 (by decide +kernel)

theorem end6572 (h : Pending) : Excludes 13 6 29 0x7989474656341201 :=
  shadow 0x7989474656341201 true false 0x24341201 0x6756 0xbcac9c6c4638271605 true [6]
    h.p8 (by decide +kernel)

theorem end6573 (h : Pending) : Excludes 13 6 29 0x496968785614132301 :=
  shadow 0x496968785614132301 true false 0x27474656341201 0 0xbcac9c7c685c483c2808 true [3]
    h.p61 (by decide +kernel)

theorem end6574 (h : Pending) : Excludes 13 6 29 0x49693868785614132301 :=
  shadow 0x49693868785614132301 true false 0x27474656341201 0 0xbcac9c8c78685648362808 true []
    h.p61 (by decide +kernel)

theorem end6575 (h : Pending) : Excludes 13 6 29 0x39893715576745132301 :=
  shadow 0x39893715576745132301 true false 0x3545132301 0x7167 0xbcac9c7c5748261708 true []
    h.p63 (by decide +kernel)

theorem end6577 (h : Pending) : Excludes 13 6 29 0x353b7bab597989671545132301 :=
  shadow 0x353b7bab597989671545132301 true false 0x35397989671545132301 0 0xbc8a6a4826170a true []
    h.p125 (by decide +kernel)

theorem end6578 (h : Pending) : Excludes 13 6 29 0x5c5b7bab7989671545132301 :=
  shadow 0x5c5b7bab7989671545132301 true false 0x361335452301 0x8a9a78 0xbcab9a8b78695a4b3a291807 true []
    h.p21 (by decide +kernel)

theorem end6579 (h : Pending) : Excludes 13 6 29 0x9c3c3b9bab893715576745132301 :=
  shadow 0x9c3c3b9bab893715576745132301 true false 0x9bab89576745132301 0x3b3715 0 true [12]
    h.p109 (by decide +kernel)

theorem end6580 (h : Pending) : Excludes 13 6 29 0x5c7bab597989671545132301 :=
  shadow 0x5c7bab597989671545132301 true false 0x361335452301 0x8a9a78 0xbcac9c786b352402 true []
    h.p21 (by decide +kernel)

theorem end6581 (h : Pending) : Excludes 13 6 29 0x565b7bab7989671545132301 :=
  shadow 0x565b7bab7989671545132301 true false 0x36671335452301 0x7989 0xbc352402 true []
    h.p43 (by decide +kernel)

theorem end6582 (h : Pending) : Excludes 13 6 29 0x599bab8915576745132301 :=
  shadow 0x599bab8915576745132301 true false 0x577989671545132301 0 0xbc9c8a7c6a4a3c240a true [3]
    h.p111 (by decide +kernel)

theorem end6583 (h : Pending) : Excludes 13 6 29 0x4cbc4a288a9a78144656340201 :=
  shadow 0x4cbc4a288a9a78144656340201 true false 0x37671335452301 0x8a9a08 0xbcac8a7b6858483828 true []
    h.p45 (by decide +kernel)

theorem end6584 (h : Pending) : Excludes 13 6 29 0x4c4a288a9a78144656340201 :=
  shadow 0x4c4a288a9a78144656340201 true false 0x361335452301 0x798907 0xac897a6757473727 true []
    h.p21 (by decide +kernel)

theorem end6585 (h : Pending) : Excludes 13 6 29 0x595b9bab8915576745132301 :=
  shadow 0x595b9bab8915576745132301 true false 0x57597989671545132301 0 0xbc9c8a7c6a4a3c240a true [3]
    h.p126 (by decide +kernel)

theorem end6588 (h : Pending) : Excludes 13 6 29 0x399bab893715576745132301 :=
  shadow 0x399bab893715576745132301 true false 0x35576745132301 0x9189 0xbc8a7c68594a28190a true []
    h.p112 (by decide +kernel)

theorem end6589 (h : Pending) : Excludes 13 6 29 0x393b9bab893715576745132301 :=
  shadow 0x393b9bab893715576745132301 true false 0x1337576745132301 0x9589 0xbc8a7c3928190a true []
    h.p127 (by decide +kernel)

theorem end6591 (h : Pending) : Excludes 13 6 29 0x593b9bab8915576745132301 :=
  shadow 0x593b9bab8915576745132301 true false 0x577989671545132301 0 0xbc8a796a4a39240a true []
    h.p111 (by decide +kernel)

theorem end6592 (h : Pending) : Excludes 13 6 29 0x599bab893715576745132301 :=
  shadow 0x599bab893715576745132301 true false 0x577989671545132301 0 0xbc9c8a7c6a4a240a true []
    h.p111 (by decide +kernel)

theorem end6593 (h : Pending) : Excludes 13 6 29 0xac9a48784656341201 :=
  shadow 0xac9a48784656341201 true false 0x98784656341201 0 0x9a8c7a6c5a3a true [6]
    h.p50 (by decide +kernel)

theorem end6594 (h : Pending) : Excludes 13 6 29 0x57bab597989671545132301 :=
  shadow 0x57bab597989671545132301 false true 0x201 0x6a9a486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6596 (h : Pending) : Excludes 13 6 29 0x395c5b9bab893715576745132301 :=
  shadow 0x395c5b9bab893715576745132301 true false 0x35576745132301 0x1a179189 0xbcab8b7c68594b28190b true []
    h.p112 (by decide +kernel)

theorem end6597 (h : Pending) : Excludes 13 6 29 0x3c5b7bab397989671545132301 :=
  shadow 0x3c5b7bab397989671545132301 true false 0x3645132301 0x8a1a9a5878 0xbcac9c786b584724150b true []
    h.p36 (by decide +kernel)

theorem end6598 : Excludes 13 6 29 0x587bab597989671545132301 :=
  early ThreeLayers.validThirteen 0x587bab597989671545132301 0x7bab597989671545132301 0 (0x58,20,20,false,[]) (by decide +kernel)

theorem end6600 (h : Pending) : Excludes 13 6 29 0x9c5c5b9bab8915576745132301 :=
  shadow 0x9c5c5b9bab8915576745132301 true false 0x9bab89576745132301 0x5b15 0 true [12]
    h.p109 (by decide +kernel)

theorem end6601 (h : Pending) : Excludes 13 6 29 0x3c7bab397989671545132301 :=
  shadow 0x3c7bab397989671545132301 true false 0x3645132301 0x1a9a5878 0xbcac9c786b584724150b true []
    h.p36 (by decide +kernel)

theorem end6603 : Excludes 13 6 29 0x237bab397989671545132301 :=
  early ThreeLayers.validThirteen 0x237bab397989671545132301 0x7bab397989671545132301 0 (0x23,22,22,false,[]) (by decide +kernel)

theorem end6604 (h : Pending) : Excludes 13 6 29 0x498925576745130201 :=
  shadow 0x498925576745130201 true false 0x16376735452301 0 0xbcac9c5746362301 true [9]
    h.p49 (by decide +kernel)

theorem end6605 : Excludes 13 6 29 0x155b7bab7989671545132301 :=
  early ThreeLayers.validThirteen 0x155b7bab7989671545132301 0x5b7bab7989671545132301 0 (0x15,26,26,false,[]) (by decide +kernel)

theorem end6606 : Excludes 13 6 29 0x155b7bab397989671545132301 :=
  early ThreeLayers.validThirteen 0x155b7bab397989671545132301 0x5b7bab397989671545132301 0 (0x15,26,26,false,[]) (by decide +kernel)

theorem end6607 : Excludes 13 6 29 0x347814465634120201 :=
  early ThreeLayers.validThirteen 0x347814465634120201 0x7814465634120201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end6608 (h : Pending) : Excludes 13 6 29 0x2378144656340201 :=
  shadow 0x2378144656340201 true false 0x13340201 0x5624 0xbcac9c8c6c5712 true [6]
    h.p3 (by decide +kernel)

theorem end6610 : Excludes 13 6 29 0x137bab397989671545132301 :=
  early ThreeLayers.validThirteen 0x137bab397989671545132301 0x7bab397989671545132301 0 (0x13,22,22,false,[]) (by decide +kernel)

theorem end6611 (h : Pending) : Excludes 13 6 29 0x6a9a68785624130201 :=
  shadow 0x6a9a68785624130201 true false 0x78671335452301 0 0xbcac786957483c271906 true [3]
    h.p46 (by decide +kernel)

theorem end6612 : Excludes 13 6 29 0x298967161545132301 :=
  early ThreeLayers.validThirteen 0x298967161545132301 0x8967161545132301 0 (0x29,2,3,false,[1,2]) (by decide +kernel)

theorem end6613 (h : Pending) : Excludes 13 6 29 0x498967161545132301 :=
  shadow 0x498967161545132301 true false 0x17671335452301 0 0xbcac9c352402 true [9]
    h.p41 (by decide +kernel)

theorem end6614 (h : Pending) : Excludes 13 6 29 0x3a9a48784656341201 :=
  shadow 0x3a9a48784656341201 true false 0x3656341201 0x4878 0xbcac6c59 true [6]
    h.p10 (by decide +kernel)

theorem end6615 (h : Pending) : Excludes 13 6 29 0x7a9a48784656341201 :=
  shadow 0x7a9a48784656341201 true false 0x98784656341201 0 0xbcac8c79 true [8]
    h.p50 (by decide +kernel)

theorem end6616 (h : Pending) : Excludes 13 6 29 0x593c3b9bab893715576745132301 :=
  shadow 0x593c3b9bab893715576745132301 true false 0x577989671545132301 0x3a39 0xbcab9c8b7c6b4b240b true []
    h.p111 (by decide +kernel)

theorem end6617 (h : Pending) : Excludes 13 6 29 0x789671545132301 :=
  shadow 0x789671545132301 false true 0x201 0x78562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6619 : Excludes 13 6 29 0x4c7814465634120201 :=
  shadow 0x4c7814465634120201 false false 0x360335452301 0x78 0x6c5c4c3c2c1c0c false [0]
    f20 (by decide +kernel)

theorem end6621 (h : Pending) : Excludes 13 6 29 0x1278144656340201 :=
  shadow 0x1278144656340201 false false 0x4541132301 0x67 0xbcac9c8c7c6c3c25140c false [0]
    h.p11 (by decide +kernel)

theorem end6622 (h : Pending) : Excludes 13 6 29 0x469a68785614132301 :=
  shadow 0x469a68785614132301 true false 0x244656341201 0x78 0xbcac9c897c695c493c2909 true [3]
    h.p35 (by decide +kernel)

theorem end6623 (h : Pending) : Excludes 13 6 29 0x469a3868785614132301 :=
  shadow 0x469a3868785614132301 true false 0x244656341201 0x78 0xbcac8c79695649362909 true []
    h.p35 (by decide +kernel)

theorem end6624 (h : Pending) : Excludes 13 6 29 0x789474656341201 :=
  shadow 0x789474656341201 true false 0x4504341201 0x67 0xbcac9c8c786c5838 true [6]
    h.p14 (by decide +kernel)

theorem end6625 : Excludes 13 6 29 0x4785614132301 :=
  early ThreeLayers.validThirteen 0x4785614132301 0x785614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6626 (h : Pending) : Excludes 13 6 29 0x1c5634120201 :=
  shadow 0x1c5634120201 false false 0x201 0x5634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end6627 : Excludes 13 6 29 0x458915576745132301 :=
  early ThreeLayers.validThirteen 0x458915576745132301 0x8915576745132301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end6628 : Excludes 13 6 29 0x3789474656341201 :=
  early ThreeLayers.validThirteen 0x3789474656341201 0x89474656341201 0 (0x37,21,21,true,[6]) (by decide +kernel)

theorem end6629 : Excludes 13 6 29 0x2678161545132301 :=
  early ThreeLayers.validThirteen 0x2678161545132301 0x78161545132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end6630 : Excludes 13 6 29 0x3478044656341201 :=
  early ThreeLayers.validThirteen 0x3478044656341201 0x78044656341201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end6631 : Excludes 13 6 29 0x478561514132301 :=
  early ThreeLayers.validThirteen 0x478561514132301 0x78561514132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6632 (h : Pending) : Excludes 13 6 29 0x26785624130201 :=
  shadow 0x26785624130201 false false 0x201 0x674513 0xbcac9c8c7c6c5c4c2c false [2]
    h.p0 (by decide +kernel)

theorem end6633 (h : Pending) : Excludes 13 6 29 0x1478044656341201 :=
  shadow 0x1478044656341201 true false 0x1404341201 0x56 0xbcac9c8c6c5737 true [6]
    h.p13 (by decide +kernel)

theorem end6634 (h : Pending) : Excludes 13 6 29 0x4578561514132301 :=
  shadow 0x4578561514132301 false false 0x4541132301 0x67 0xbcac9c8c7c6c5c4c14 false [4]
    h.p11 (by decide +kernel)

theorem end6635 : Excludes 13 6 29 0x45893715576745132301 :=
  early ThreeLayers.validThirteen 0x45893715576745132301 0x893715576745132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end6636 (h : Pending) : Excludes 13 6 29 0x5a7bab597989671545132301 :=
  shadow 0x5a7bab597989671545132301 false false 0x597989671545132301 0x7a 0xbcac5c false [5]
    h.p85 (by decide +kernel)

theorem end6637 (h : Pending) : Excludes 13 6 29 0x9c5c5b9bab893715576745132301 :=
  shadow 0x9c5c5b9bab893715576745132301 true false 0x9bab89576745132301 0x5b3715 0 true [12]
    h.p109 (by decide +kernel)

theorem end6638 (h : Pending) : Excludes 13 6 29 0x3a7bab397989671545132301 :=
  shadow 0x3a7bab397989671545132301 false false 0x37576745132301 0x5a1989 0xbcac796859483c false [3]
    h.p53 (by decide +kernel)

theorem end6640 (h : Pending) : Excludes 13 6 29 0x1c4878465634120201 :=
  shadow 0x1c4878465634120201 false false 0x201 0x4878465634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end6641 (h : Pending) : Excludes 13 6 29 0x698967161545132301 :=
  shadow 0x698967161545132301 true false 0x17671335452301 0 0xbcac9c352402 true [9]
    h.p41 (by decide +kernel)

theorem end6642 (h : Pending) : Excludes 13 6 29 0x9a8967161545132301 :=
  shadow 0x9a8967161545132301 true false 0x17671335452301 0 0xbcac352402 true [10]
    h.p41 (by decide +kernel)

theorem end6643 (h : Pending) : Excludes 13 6 29 0x144878465634120201 :=
  shadow 0x144878465634120201 true false 0x14465634120201 0 0xbcac9c8c6c5737 true [6]
    h.p40 (by decide +kernel)

theorem end6644 (h : Pending) : Excludes 13 6 29 0xac9a786745341201 :=
  shadow 0xac9a786745341201 true false 0x786745341201 0 0x8c7a695c4a392c1a09 true [2]
    h.p30 (by decide +kernel)

theorem end6645 (h : Pending) : Excludes 13 6 29 0x245989576745130201 :=
  shadow 0x245989576745130201 true false 0x78671335452301 0 0xbcac9c8c6c574c381706 true [4]
    h.p46 (by decide +kernel)

theorem end6646 (h : Pending) : Excludes 13 6 29 0x198925576745130201 :=
  shadow 0x198925576745130201 true false 0x16376735452301 0 0xbcac9c5746362301 true [9]
    h.p49 (by decide +kernel)

theorem end6648 (h : Pending) : Excludes 13 6 29 0x7a9a786745341201 :=
  shadow 0x7a9a786745341201 true false 0x786745341201 0 0xbcac8c69 true [8]
    h.p30 (by decide +kernel)

theorem end6650 (h : Pending) : Excludes 13 6 29 0x154878465634120201 :=
  shadow 0x154878465634120201 false false 0x201 0x4767453412 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end6651 (h : Pending) : Excludes 13 6 29 0x174878465634120201 :=
  shadow 0x174878465634120201 true false 0x16376735452301 0 0xbcac9c8c7c6c5c4c3c2c true [2]
    h.p49 (by decide +kernel)

theorem end6652 (h : Pending) : Excludes 13 6 29 0x897814465634120201 :=
  shadow 0x897814465634120201 true false 0x14465634120201 0 0xbcac9c true [9]
    h.p40 (by decide +kernel)

theorem end6653 (h : Pending) : Excludes 13 6 29 0x387814465634120201 :=
  shadow 0x387814465634120201 true false 0x14465634120201 0 0xbcac9c8c true [8]
    h.p40 (by decide +kernel)

theorem end6654 : Excludes 13 6 29 0x25155614132301 :=
  early ThreeLayers.validThirteen 0x25155614132301 0x155614132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end6655 : Excludes 13 6 29 0x2616671545132301 :=
  early ThreeLayers.validThirteen 0x2616671545132301 0x16671545132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end6656 : Excludes 13 6 29 0x1215576745022301 :=
  shadow 0x1215576745022301 false false 0x141545132301 0 0xbcac9c8c7c6c4c36240c false [0]
    f29 (by decide +kernel)

theorem end6657 : Excludes 13 6 29 0x4616671545132301 :=
  shadow 0x4616671545132301 false false 0x141545132301 0 0xbcac9c8c7c6c4c1c false [1]
    f29 (by decide +kernel)

theorem end6659 : Excludes 13 6 29 0x455b7bab7989671545132301 :=
  early ThreeLayers.validThirteen 0x455b7bab7989671545132301 0x5b7bab7989671545132301 0 (0x45,26,26,false,[]) (by decide +kernel)

theorem end6660 : Excludes 13 6 29 0x455b7bab397989671545132301 :=
  early ThreeLayers.validThirteen 0x455b7bab397989671545132301 0x5b7bab397989671545132301 0 (0x45,26,26,false,[]) (by decide +kernel)

theorem end6662 (h : Pending) : Excludes 13 6 29 0x6c68785624130201 :=
  shadow 0x6c68785624130201 true false 0x3656341201 0x47 0x8c7868584736241503 true [8]
    h.p10 (by decide +kernel)

theorem end6663 : Excludes 13 6 29 0x494a288a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x494a288a9a78144656340201 0x4a288a9a78144656340201 0 (0x49,16,16,false,[]) (by decide +kernel)

theorem end6664 (h : Pending) : Excludes 13 6 29 0x595b9bab893715576745132301 :=
  shadow 0x595b9bab893715576745132301 true false 0x57597989671545132301 0 0xbc9c8a7c6a4a240a true []
    h.p126 (by decide +kernel)

theorem end6665 (h : Pending) : Excludes 13 6 29 0x96968785614132301 :=
  shadow 0x96968785614132301 true false 0x16376735452301 0 0xbcac9c7c6c58463c2801 true [3]
    h.p49 (by decide +kernel)

theorem end6666 (h : Pending) : Excludes 13 6 29 0x9693868785614132301 :=
  shadow 0x9693868785614132301 true false 0x16376735452301 0 0xbcac9c8c78685846352801 true []
    h.p49 (by decide +kernel)

theorem end6668 : Excludes 13 6 29 0x477814465634120201 :=
  shadow 0x477814465634120201 false false 0x36670335452301 0 0xbcac9c8c7c6c5c4c3c2c1c0c false [0]
    f42 (by decide +kernel)

theorem end6669 (h : Pending) : Excludes 13 6 29 0x5c8915576745132301 :=
  shadow 0x5c8915576745132301 true false 0x361335452301 0x78 0x9c8c7c695c493c2909 true [3]
    h.p21 (by decide +kernel)

theorem end6670 (h : Pending) : Excludes 13 6 29 0x3c14465634120201 :=
  shadow 0x3c14465634120201 false false 0x201 0x31165634 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end6672 : Excludes 13 6 29 0x2c67161545132301 :=
  early ThreeLayers.validThirteen 0x2c67161545132301 0x67161545132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end6673 (h : Pending) : Excludes 13 6 29 0x4c78044656341201 :=
  shadow 0x4c78044656341201 true false 0x4504341201 0x67 0x8c7c6c5838 true [6]
    h.p14 (by decide +kernel)

theorem end6674 (h : Pending) : Excludes 13 6 29 0x4c78561514132301 :=
  shadow 0x4c78561514132301 true false 0x4504341201 0x67 0x8c7c6c583c231808 true [3]
    h.p14 (by decide +kernel)

theorem end6675 (h : Pending) : Excludes 13 6 29 0x6c785624130201 :=
  shadow 0x6c785624130201 false true 0x201 0x785634 0x56463425130c false [0]
    h.p0 (by decide +kernel)

theorem end6678 (h : Pending) : Excludes 13 6 29 0x4867161545132301 :=
  shadow 0x4867161545132301 false false 0x465641132301 0 0xbcac9c8c7c6c5c4c14 false [4]
    h.p25 (by decide +kernel)

theorem end6679 (h : Pending) : Excludes 13 6 29 0x4778044656341201 :=
  shadow 0x4778044656341201 false true 0x201 0x14465634 0xbcac9c8c7c4c1201 false [4]
    h.p0 (by decide +kernel)

theorem end6680 (h : Pending) : Excludes 13 6 29 0x4778561514132301 :=
  shadow 0x4778561514132301 false false 0x465641132301 0 0xbcac9c8c7c4c14 false [4]
    h.p25 (by decide +kernel)

theorem end6681 (h : Pending) : Excludes 13 6 29 0x6867161545132301 :=
  shadow 0x6867161545132301 false false 0x611545132301 0 0xbcac9c8c7c6c16 false [6]
    h.p27 (by decide +kernel)

theorem end6682 (h : Pending) : Excludes 13 6 29 0x5c893715576745132301 :=
  shadow 0x5c893715576745132301 true false 0x361335452301 0x78 0x9c8c7c6949352909 true []
    h.p21 (by decide +kernel)

theorem end6683 (h : Pending) : Excludes 13 6 29 0x3c893715576745132301 :=
  shadow 0x3c893715576745132301 true false 0x3645132301 0x7851 0x9c8c7c6949241509 true []
    h.p36 (by decide +kernel)

theorem end6685 : Excludes 13 6 29 0x23893715576745132301 :=
  early ThreeLayers.validThirteen 0x23893715576745132301 0x893715576745132301 0 (0x23,20,20,false,[]) (by decide +kernel)

theorem end6687 (h : Pending) : Excludes 13 6 29 0x6815576745132301 :=
  shadow 0x6815576745132301 false true 0x201 0x42465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6688 (h : Pending) : Excludes 13 6 29 0x683715576745132301 :=
  shadow 0x683715576745132301 false true 0x201 0x6042465634 0xbcac9c8c7c6c36251403 false [6]
    h.p0 (by decide +kernel)

theorem end6690 (h : Pending) : Excludes 13 6 29 0x1c044656341201 :=
  shadow 0x1c044656341201 false false 0x201 0x465634 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end6691 (h : Pending) : Excludes 13 6 29 0x57561514132301 :=
  shadow 0x57561514132301 false false 0x4541132301 0 0xbcac9c8c7c6c5c14 false [5]
    h.p11 (by decide +kernel)

theorem end6692 : Excludes 13 6 29 0x45576745130201 :=
  early ThreeLayers.validThirteen 0x45576745130201 0x576745130201 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end6693 (h : Pending) : Excludes 13 6 29 0x56462445022301 :=
  shadow 0x56462445022301 false true 0x4541132301 0 0xbcac9c8c7c6c4c3c2c1303 false [2]
    h.p11 (by decide +kernel)

theorem end6694 : Excludes 13 6 29 0x344656340201 :=
  early ThreeLayers.validThirteen 0x344656340201 0x4656340201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end6696 (h : Pending) : Excludes 13 6 29 0x454a288a9a78144656340201 :=
  shadow 0x454a288a9a78144656340201 false false 0x201 0x4927798967144534 0xbcac9c8c7c6c5c4c false [4]
    h.p0 (by decide +kernel)

theorem end6697 (h : Pending) : Excludes 13 6 29 0x198915576745132301 :=
  shadow 0x198915576745132301 true false 0x17671335452301 0 0xbcac9c7c685c483c2808 true [3]
    h.p41 (by decide +kernel)

theorem end6698 (h : Pending) : Excludes 13 6 29 0x19893715576745132301 :=
  shadow 0x19893715576745132301 true false 0x17671335452301 0 0xbcac9c7c6848352808 true []
    h.p41 (by decide +kernel)

theorem end6699 (h : Pending) : Excludes 13 6 29 0x177989671545132301 :=
  shadow 0x177989671545132301 true false 0x17671335452301 0 0xbcac9c68352402 true [9]
    h.p41 (by decide +kernel)

theorem end6700 (h : Pending) : Excludes 13 6 29 0x17397989671545132301 :=
  shadow 0x17397989671545132301 true false 0x17671335452301 0 0xbcac9c68352402 true []
    h.p41 (by decide +kernel)

theorem end6701 (h : Pending) : Excludes 13 6 29 0x17597989671545132301 :=
  shadow 0x17597989671545132301 true false 0x17671335452301 0 0xbcac9c68352402 true []
    h.p41 (by decide +kernel)

theorem end6702 (h : Pending) : Excludes 13 6 29 0x47597989671545132301 :=
  shadow 0x47597989671545132301 true false 0x16376735452301 0 0xbcac9c7868574535241302 true []
    h.p49 (by decide +kernel)

theorem end6703 (h : Pending) : Excludes 13 6 29 0x29893715576745132301 :=
  shadow 0x29893715576745132301 true false 0x78671335452301 0 0xbcac9c8c7c67473527 true []
    h.p46 (by decide +kernel)

theorem end6704 (h : Pending) : Excludes 13 6 29 0x9c8915576745132301 :=
  shadow 0x9c8915576745132301 true false 0x78671335452301 0 0x9c897c695c493c2909 true [3]
    h.p46 (by decide +kernel)

theorem end6705 (h : Pending) : Excludes 13 6 29 0x9c893715576745132301 :=
  shadow 0x9c893715576745132301 true false 0x78671335452301 0 0x9c897c6949352909 true []
    h.p46 (by decide +kernel)

theorem end6706 (h : Pending) : Excludes 13 6 29 0x3bab693868785614132301 :=
  shadow 0x3bab693868785614132301 true false 0x3545132301 0x197867 0xbcac8c675a4826170a true []
    h.p63 (by decide +kernel)

theorem end6707 : Excludes 13 6 29 0x596968785614132301 :=
  early ThreeLayers.validThirteen 0x596968785614132301 0x6968785614132301 0 (0x59,23,23,true,[8]) (by decide +kernel)

theorem end6710 (h : Pending) : Excludes 13 6 29 0x7397989671545132301 :=
  shadow 0x7397989671545132301 false true 0x201 0x86878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6711 (h : Pending) : Excludes 13 6 29 0x1668785614132301 :=
  shadow 0x1668785614132301 true false 0x165614132301 0 0xbcac9c8c57 true [8]
    h.p32 (by decide +kernel)

theorem end6712 (h : Pending) : Excludes 13 6 29 0x163868785614132301 :=
  shadow 0x163868785614132301 true false 0x165614132301 0 0xbcac9c8c57 true []
    h.p32 (by decide +kernel)

theorem end6713 (h : Pending) : Excludes 13 6 29 0x7597989671545132301 :=
  shadow 0x7597989671545132301 false true 0x201 0x486878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6714 : Excludes 13 6 29 0x59693868785614132301 :=
  early ThreeLayers.validThirteen 0x59693868785614132301 0x693868785614132301 0 (0x59,23,23,false,[]) (by decide +kernel)

theorem end6716 (h : Pending) : Excludes 13 6 29 0x698915576745132301 :=
  shadow 0x698915576745132301 true false 0x78671335452301 0 0xbcac9c8c7c67352402 true [7]
    h.p46 (by decide +kernel)

theorem end6717 (h : Pending) : Excludes 13 6 29 0x26785614132301 :=
  shadow 0x26785614132301 false true 0x32301 0x6745 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end6718 (h : Pending) : Excludes 13 6 29 0x7c7989671545132301 :=
  shadow 0x7c7989671545132301 true false 0x78671335452301 0 0x9c8969352402 true [9]
    h.p46 (by decide +kernel)

theorem end6719 (h : Pending) : Excludes 13 6 29 0x7c397989671545132301 :=
  shadow 0x7c397989671545132301 true false 0x78671335452301 0 0x9c8969352402 true []
    h.p46 (by decide +kernel)

theorem end6720 (h : Pending) : Excludes 13 6 29 0x4c6968785614132301 :=
  shadow 0x4c6968785614132301 true false 0x231201 0x58576745 0x89796959493c2909 true [3]
    h.p2 (by decide +kernel)

theorem end6721 (h : Pending) : Excludes 13 6 29 0x77989671545132301 :=
  shadow 0x77989671545132301 false true 0x201 0x6878562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6722 (h : Pending) : Excludes 13 6 29 0x577989671445132301 :=
  shadow 0x577989671445132301 true false 0x16376735452301 0 0xbcac9c685c463c2808 true [3]
    h.p49 (by decide +kernel)

theorem end6723 (h : Pending) : Excludes 13 6 29 0x196968785614132301 :=
  shadow 0x196968785614132301 true false 0x16376735452301 0 0xbcac9c7c6c58463c2808 true [3]
    h.p49 (by decide +kernel)

theorem end6724 (h : Pending) : Excludes 13 6 29 0x8978044656341201 :=
  shadow 0x8978044656341201 true false 0x144656341201 0 0xbcac9c01 true [9]
    h.p22 (by decide +kernel)

theorem end6725 (h : Pending) : Excludes 13 6 29 0x8978561514132301 :=
  shadow 0x8978561514132301 true false 0x165614132301 0 0xbcac9c true [9]
    h.p32 (by decide +kernel)

theorem end6726 (h : Pending) : Excludes 13 6 29 0x1878044656341201 :=
  shadow 0x1878044656341201 true false 0x144656341201 0 0xbcac9c8c01 true [8]
    h.p22 (by decide +kernel)

theorem end6727 (h : Pending) : Excludes 13 6 29 0x5878561514132301 :=
  shadow 0x5878561514132301 true false 0x165614132301 0 0xbcac9c8c true [8]
    h.p32 (by decide +kernel)

theorem end6728 (h : Pending) : Excludes 13 6 29 0x3c693868785614132301 :=
  shadow 0x3c693868785614132301 true false 0x3645132301 0x1857 0x9c8c695947241509 true []
    h.p36 (by decide +kernel)

theorem end6730 : Excludes 13 6 29 0x23693868785614132301 :=
  early ThreeLayers.validThirteen 0x23693868785614132301 0x693868785614132301 0 (0x23,21,21,false,[]) (by decide +kernel)

theorem end6731 : Excludes 13 6 29 0x13693868785614132301 :=
  early ThreeLayers.validThirteen 0x13693868785614132301 0x693868785614132301 0 (0x13,21,21,false,[]) (by decide +kernel)

theorem end6733 (h : Pending) : Excludes 13 6 29 0x668785614132301 :=
  shadow 0x668785614132301 true false 0x144656341201 0 0xbcac9c8c7c675c473c2701 true [3]
    h.p22 (by decide +kernel)

theorem end6734 (h : Pending) : Excludes 13 6 29 0x63868785614132301 :=
  shadow 0x63868785614132301 true false 0x144656341201 0 0xbcac9c8c675647362701 true []
    h.p22 (by decide +kernel)

theorem end6735 (h : Pending) : Excludes 13 6 29 0x4c693868785614132301 :=
  shadow 0x4c693868785614132301 true false 0x231201 0x58576745 0x9c8c79695949372909 true []
    h.p2 (by decide +kernel)

theorem end6736 (h : Pending) : Excludes 13 6 29 0x47397989671545132301 :=
  shadow 0x47397989671545132301 false false 0x37576745132301 0x18 0xbcac9c8c786c584c false [4]
    h.p53 (by decide +kernel)

theorem end6737 (h : Pending) : Excludes 13 6 29 0x46693868785614132301 :=
  shadow 0x46693868785614132301 false false 0x37576745132301 0x18 0xbcac9c78685c4c false [4]
    h.p53 (by decide +kernel)

theorem end6738 (h : Pending) : Excludes 13 6 29 0x3989474656341201 :=
  shadow 0x3989474656341201 true false 0x3656341201 0x47 0xbcac9c6c58 true [6]
    h.p10 (by decide +kernel)

theorem end6739 (h : Pending) : Excludes 13 6 29 0x3878044656341201 :=
  shadow 0x3878044656341201 true false 0x144656341201 0 0xbcac9c8c01 true [8]
    h.p22 (by decide +kernel)

theorem end6740 : Excludes 13 6 29 0x2878561514132301 :=
  early ThreeLayers.validThirteen 0x2878561514132301 0x78561514132301 0 (0x28,2,3,false,[1,2]) (by decide +kernel)

theorem end6741 (h : Pending) : Excludes 13 6 29 0x5671445132301 :=
  shadow 0x5671445132301 false true 0x201 0x562334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6742 : Excludes 13 6 29 0x25671514132301 :=
  early ThreeLayers.validThirteen 0x25671514132301 0x671514132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end6743 (h : Pending) : Excludes 13 6 29 0x5c044656341201 :=
  shadow 0x5c044656341201 true false 0x13340201 0x25 0x6c46362512 true [6]
    h.p3 (by decide +kernel)

theorem end6744 : Excludes 13 6 29 0x2c561514132301 :=
  early ThreeLayers.validThirteen 0x2c561514132301 0x561514132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end6745 (h : Pending) : Excludes 13 6 29 0x27671445132301 :=
  shadow 0x27671445132301 true false 0x3656341201 0 0xbcac9c8c7c56463c231305 true [3]
    h.p10 (by decide +kernel)

theorem end6746 (h : Pending) : Excludes 13 6 29 0x2615576745022301 :=
  shadow 0x2615576745022301 false true 0x201 0x42355634 0xbcac9c8c7c6c5c362c1403 false [2]
    h.p0 (by decide +kernel)

theorem end6747 (h : Pending) : Excludes 13 6 29 0x7c79896745341201 :=
  shadow 0x7c79896745341201 true false 0x786745341201 0 0x9c8969 true [9]
    h.p30 (by decide +kernel)

theorem end6748 (h : Pending) : Excludes 13 6 29 0x47784656341201 :=
  shadow 0x47784656341201 true false 0x3656341201 0 0xbcac9c8c7c6c4737 true [6]
    h.p10 (by decide +kernel)

theorem end6749 (h : Pending) : Excludes 13 6 29 0x61445132301 :=
  shadow 0x61445132301 false true 0x201 0x2334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6752 (h : Pending) : Excludes 13 6 29 0x35893715576745132301 :=
  shadow 0x35893715576745132301 true false 0x351545132301 0x67 0xbcac9c7c68482808 true []
    h.p62 (by decide +kernel)

theorem end6756 : Excludes 13 6 29 0x67397989671545132301 :=
  early ThreeLayers.validThirteen 0x67397989671545132301 0x397989671545132301 0 (0x67,24,24,false,[]) (by decide +kernel)

theorem end6757 : Excludes 13 6 29 0x67597989671545132301 :=
  early ThreeLayers.validThirteen 0x67597989671545132301 0x597989671545132301 0 (0x67,24,24,false,[]) (by decide +kernel)

theorem end6758 : Excludes 13 6 29 0x677989671545132301 :=
  early ThreeLayers.validThirteen 0x677989671545132301 0x7989671545132301 0 (0x67,24,24,true,[9]) (by decide +kernel)

theorem end6763 (h : Pending) : Excludes 13 6 29 0x1348784656340201 :=
  shadow 0x1348784656340201 true false 0x13340201 0x4656 0xbcac9c8c6c57 true [6]
    h.p3 (by decide +kernel)

theorem end6764 (h : Pending) : Excludes 13 6 29 0x1c25576745130201 :=
  shadow 0x1c25576745130201 true false 0x13340201 0x2656 0x7c5647 true [7]
    h.p3 (by decide +kernel)

theorem end6765 (h : Pending) : Excludes 13 6 29 0x2c15576745022301 :=
  shadow 0x2c15576745022301 false false 0x201 0x74465634 0x675747372c170c false [0]
    h.p0 (by decide +kernel)

theorem end6766 (h : Pending) : Excludes 13 6 29 0x7c16671545132301 :=
  shadow 0x7c16671545132301 true false 0x144656341201 0 0x56453c2307 true [3]
    h.p22 (by decide +kernel)

theorem end6767 : Excludes 13 6 29 0x2878161545132301 :=
  early ThreeLayers.validThirteen 0x2878161545132301 0x78161545132301 0 (0x28,2,3,false,[1,2]) (by decide +kernel)

theorem end6768 (h : Pending) : Excludes 13 6 29 0x8978161545132301 :=
  shadow 0x8978161545132301 true false 0x161335452301 0 0xbcac9c352402 true [9]
    h.p19 (by decide +kernel)

theorem end6769 (h : Pending) : Excludes 13 6 29 0x2c25576745130201 :=
  shadow 0x2c25576745130201 true false 0x161335452301 0 0x7c675c473c2717 true [3]
    h.p19 (by decide +kernel)

theorem end6770 : Excludes 13 6 29 0x1c14465634120201 :=
  early ThreeLayers.validThirteen 0x1c14465634120201 0x14465634120201 0 (0x1c,0,1,false,[0,1]) (by decide +kernel)

theorem end6771 : Excludes 13 6 29 0x2c161545132301 :=
  early ThreeLayers.validThirteen 0x2c161545132301 0x161545132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end6772 (h : Pending) : Excludes 13 6 29 0x1c144656340201 :=
  shadow 0x1c144656340201 false false 0x4541132301 0 0x6c563c26140c false [0]
    h.p11 (by decide +kernel)

theorem end6773 (h : Pending) : Excludes 13 6 29 0x7c89474656341201 :=
  shadow 0x7c89474656341201 true false 0x231201 0x785645 0x9c8c7c6c4539261504 true [6]
    h.p2 (by decide +kernel)

theorem end6774 (h : Pending) : Excludes 13 6 29 0x6825576745130201 :=
  shadow 0x6825576745130201 false true 0x32301 0x255645 0xbcac9c8c7c6c03 false [6]
    h.p1 (by decide +kernel)

theorem end6775 (h : Pending) : Excludes 13 6 29 0x5948784656341201 :=
  shadow 0x5948784656341201 false true 0x201 0x47674534 0xbcac9c8c7c6c5c1201 false [5]
    h.p0 (by decide +kernel)

theorem end6776 : Excludes 13 6 29 0x6779896745341201 :=
  early ThreeLayers.validThirteen 0x6779896745341201 0x79896745341201 0 (0x67,24,24,true,[9]) (by decide +kernel)

theorem end6778 : Excludes 13 6 29 0x5668785624130201 :=
  early ThreeLayers.validThirteen 0x5668785624130201 0x68785624130201 0 (0x56,23,23,true,[8]) (by decide +kernel)

theorem end6779 (h : Pending) : Excludes 13 6 29 0x548784656341201 :=
  shadow 0x548784656341201 false true 0x201 0x47674534 0xbcac9c8c7c6c5c2c120c false [0]
    h.p0 (by decide +kernel)

theorem end6780 (h : Pending) : Excludes 13 6 29 0x3c15576745022301 :=
  shadow 0x3c15576745022301 false true 0x201 0x74465634 0x6757473727170c false [0]
    h.p0 (by decide +kernel)

theorem end6781 (h : Pending) : Excludes 13 6 29 0x5878144656340201 :=
  shadow 0x5878144656340201 false false 0x201 0x67144534 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end6782 (h : Pending) : Excludes 13 6 29 0x67785624130201 :=
  shadow 0x67785624130201 false false 0x201 0x562413 0xbcac9c8c7c6c false [6]
    h.p0 (by decide +kernel)

theorem end6783 (h : Pending) : Excludes 13 6 29 0x13474656340201 :=
  shadow 0x13474656340201 true false 0x13340201 0x45 0xbcac9c8c7c6c56 true [6]
    h.p3 (by decide +kernel)

theorem end6784 (h : Pending) : Excludes 13 6 29 0x8671545132301 :=
  shadow 0x8671545132301 false true 0x201 0x562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6786 (h : Pending) : Excludes 13 6 29 0x47785614132301 :=
  shadow 0x47785614132301 true false 0x231201 0x5614 0xbcac9c8c7c473c271207 true [3]
    h.p2 (by decide +kernel)

theorem end6787 : Excludes 13 6 29 0x4671445132301 :=
  early ThreeLayers.validThirteen 0x4671445132301 0x671445132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6788 : Excludes 13 6 29 0x4671514132301 :=
  early ThreeLayers.validThirteen 0x4671514132301 0x671514132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6789 (h : Pending) : Excludes 13 6 29 0x1c5624130201 :=
  shadow 0x1c5624130201 false false 0x201 0x5634 0x3c231c0c false [0]
    h.p0 (by decide +kernel)

theorem end6790 (h : Pending) : Excludes 13 6 29 0x125624130201 :=
  shadow 0x125624130201 false false 0x201 0x4523 0xbcac9c8c7c6c5c4c3c1c false [1]
    h.p0 (by decide +kernel)

theorem end6791 (h : Pending) : Excludes 13 6 29 0x588915576745132301 :=
  shadow 0x588915576745132301 true false 0x36671335452301 0 0xbcac9c7c685c483c2808 true [3]
    h.p43 (by decide +kernel)

theorem end6792 (h : Pending) : Excludes 13 6 29 0x477989671445132301 :=
  shadow 0x477989671445132301 true false 0x36671335452301 0 0xbcac9c8c7868574c3c281308 true [3]
    h.p43 (by decide +kernel)

theorem end6793 (h : Pending) : Excludes 13 6 29 0x1c25576745022301 :=
  shadow 0x1c25576745022301 false true 0x201 0x14465634 0x67574737120c false [0]
    h.p0 (by decide +kernel)

theorem end6794 (h : Pending) : Excludes 13 6 29 0x8c78144656340201 :=
  shadow 0x8c78144656340201 false true 0x201 0x74465634 0x28170c false [0]
    h.p0 (by decide +kernel)

theorem end6795 (h : Pending) : Excludes 13 6 29 0x7889474656341201 :=
  shadow 0x7889474656341201 false true 0x201 0x47465634 0xbcac9c8c7c1201 false [7]
    h.p0 (by decide +kernel)

theorem end6796 (h : Pending) : Excludes 13 6 29 0x3625576745022301 :=
  shadow 0x3625576745022301 false true 0x32301 0x155245 0xbcac9c8c7c6c26160c false [0]
    h.p1 (by decide +kernel)

theorem end6797 : Excludes 13 6 29 0x2667161545132301 :=
  early ThreeLayers.validThirteen 0x2667161545132301 0x67161545132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end6798 (h : Pending) : Excludes 13 6 29 0x4667161545132301 :=
  shadow 0x4667161545132301 false false 0x611545132301 0 0xbcac9c8c7c6c4c16 false [4]
    h.p27 (by decide +kernel)

theorem end6799 (h : Pending) : Excludes 13 6 29 0x6c16671545132301 :=
  shadow 0x6c16671545132301 false false 0x611545132301 0 0x1c false [1]
    h.p27 (by decide +kernel)

theorem end6800 : Excludes 13 6 29 0x1c67161545132301 :=
  early ThreeLayers.validThirteen 0x1c67161545132301 0x67161545132301 0 (0x1c,0,1,false,[0,1]) (by decide +kernel)

theorem end6801 (h : Pending) : Excludes 13 6 29 0x1c786745341201 :=
  shadow 0x1c786745341201 true false 0x3656341201 0 0x8c6c5c4837261305 true [5]
    h.p10 (by decide +kernel)

theorem end6802 (h : Pending) : Excludes 13 6 29 0x1425576745130201 :=
  shadow 0x1425576745130201 true false 0x13340201 0x2656 0xbcac9c8c7c56 true [7]
    h.p3 (by decide +kernel)

theorem end6803 (h : Pending) : Excludes 13 6 29 0x3615576745022301 :=
  shadow 0x3615576745022301 false true 0x32301 0x655245 0xbcac9c8c7c6c26160c false [0]
    h.p1 (by decide +kernel)

theorem end6804 (h : Pending) : Excludes 13 6 29 0x37786745341201 :=
  shadow 0x37786745341201 true false 0x3656341201 0 0xbcac9c8c6c5c47 true [5]
    h.p10 (by decide +kernel)

theorem end6805 (h : Pending) : Excludes 13 6 29 0x155634120201 :=
  shadow 0x155634120201 false false 0x201 0x3412 0xbcac9c8c7c6c5c1c false [1]
    h.p0 (by decide +kernel)

theorem end6806 : Excludes 13 6 29 0x1225576745022301 :=
  early ThreeLayers.validThirteen 0x1225576745022301 0x25576745022301 0 (0x12,2,2,false,[0]) (by decide +kernel)

theorem end6807 (h : Pending) : Excludes 13 6 29 0x38893715576745132301 :=
  shadow 0x38893715576745132301 false false 0x37576745132301 0x15 0xbcac9c8c3c false [3]
    h.p53 (by decide +kernel)

theorem end6808 (h : Pending) : Excludes 13 6 29 0x58893715576745132301 :=
  shadow 0x58893715576745132301 false false 0x37576745132301 0x15 0xbcac9c8c5c false [5]
    h.p53 (by decide +kernel)

theorem end6809 (h : Pending) : Excludes 13 6 29 0x5c576745130201 :=
  shadow 0x5c576745130201 true false 0x3656341201 0 0x7c4736241503 true [7]
    h.p10 (by decide +kernel)

theorem end6810 (h : Pending) : Excludes 13 6 29 0x415576745132301 :=
  shadow 0x415576745132301 false true 0x201 0x24465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6811 (h : Pending) : Excludes 13 6 29 0x43715576745132301 :=
  shadow 0x43715576745132301 false true 0x201 0x624465634 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6812 : Excludes 13 6 29 0x5668785614132301 :=
  early ThreeLayers.validThirteen 0x5668785614132301 0x68785614132301 0 (0x56,23,23,true,[8]) (by decide +kernel)

theorem end6813 : Excludes 13 6 29 0x563868785614132301 :=
  early ThreeLayers.validThirteen 0x563868785614132301 0x3868785614132301 0 (0x56,23,23,false,[]) (by decide +kernel)

theorem end6814 (h : Pending) : Excludes 13 6 29 0x5474656341201 :=
  shadow 0x5474656341201 true false 0x3656341201 0 0xbcac9c8c7c6c45261503 true [6]
    h.p10 (by decide +kernel)

theorem end6815 (h : Pending) : Excludes 13 6 29 0x275614132301 :=
  shadow 0x275614132301 false true 0x32301 0x45 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end6816 (h : Pending) : Excludes 13 6 29 0x3c474656341201 :=
  shadow 0x3c474656341201 true false 0x3656341201 0 0x7c6c5745 true [6]
    h.p10 (by decide +kernel)

theorem end6817 (h : Pending) : Excludes 13 6 29 0x15044656341201 :=
  shadow 0x15044656341201 false true 0x201 0x144534 0xbcac9c8c7c6c5c2c1c01 false [1]
    h.p0 (by decide +kernel)

theorem end6818 : Excludes 13 6 29 0x25561514132301 :=
  early ThreeLayers.validThirteen 0x25561514132301 0x561514132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end6819 (h : Pending) : Excludes 13 6 29 0x4c785614132301 :=
  shadow 0x4c785614132301 true false 0x231201 0x6745 0x786858483c2808 true [3]
    h.p2 (by decide +kernel)

theorem end6820 : Excludes 13 6 29 0x34784656341201 :=
  early ThreeLayers.validThirteen 0x34784656341201 0x784656341201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end6822 (h : Pending) : Excludes 13 6 29 0x4c671445132301 :=
  shadow 0x4c671445132301 true false 0x231201 0x5614 0x6757473c2707 true [3]
    h.p2 (by decide +kernel)

theorem end6823 (h : Pending) : Excludes 13 6 29 0x4c671514132301 :=
  shadow 0x4c671514132301 true false 0x231201 0x5614 0x6757473c2707 true [3]
    h.p2 (by decide +kernel)

theorem end6824 (h : Pending) : Excludes 13 6 29 0x5c144656340201 :=
  shadow 0x5c144656340201 false false 0x201 0x544134 0x6c5c26150c false [0]
    h.p0 (by decide +kernel)

theorem end6825 (h : Pending) : Excludes 13 6 29 0x1c462445022301 :=
  shadow 0x1c462445022301 false true 0x201 0x351334 0x564636120c false [0]
    h.p0 (by decide +kernel)

theorem end6826 : Excludes 13 6 29 0x14462445022301 :=
  early ThreeLayers.validThirteen 0x14462445022301 0x462445022301 0 (0x14,2,4,false,[0,2]) (by decide +kernel)

theorem end6827 (h : Pending) : Excludes 13 6 29 0x5c6745130201 :=
  shadow 0x5c6745130201 false true 0x201 0x5634 0x67573427130c false [0]
    h.p0 (by decide +kernel)

theorem end6828 (h : Pending) : Excludes 13 6 29 0x566745130201 :=
  shadow 0x566745130201 false false 0x201 0x4513 0xbcac9c8c7c6c5c false [5]
    h.p0 (by decide +kernel)

theorem end6829 (h : Pending) : Excludes 13 6 29 0x36745341201 :=
  shadow 0x36745341201 false true 0x201 0x5634 0xbcac9c8c7c6c5c24130c false [0]
    h.p0 (by decide +kernel)

theorem end6830 : Excludes 13 6 29 0x16745132301 :=
  early ThreeLayers.validThirteen 0x16745132301 0x6745132301 0 (1,18,18,true,[3]) (by decide +kernel)

theorem end6834 (h : Pending) : Excludes 13 6 29 0x1c45130201 :=
  shadow 0x1c45130201 false false 0x201 0x34 0x5c4c3c251c0c false [0]
    h.p0 (by decide +kernel)

theorem end6835 (h : Pending) : Excludes 13 6 29 0x46671445132301 :=
  shadow 0x46671445132301 true false 0x2445131201 0 0xbcac9c8c7c5c463c2606 true [3]
    h.p16 (by decide +kernel)

theorem end6836 (h : Pending) : Excludes 13 6 29 0x46671514132301 :=
  shadow 0x46671514132301 false false 0x4541132301 0 0xbcac9c8c7c6c4c14 false [4]
    h.p11 (by decide +kernel)

theorem end6837 (h : Pending) : Excludes 13 6 29 0x1c2445022301 :=
  shadow 0x1c2445022301 false true 0x201 0x1334 0x4535120c false [0]
    h.p0 (by decide +kernel)

theorem end6838 (h : Pending) : Excludes 13 6 29 0x1c15576745132301 :=
  shadow 0x1c15576745132301 true false 0x161335452301 0 0x7c675c473c2707 true [3]
    h.p19 (by decide +kernel)

theorem end6839 (h : Pending) : Excludes 13 6 29 0x1c3715576745132301 :=
  shadow 0x1c3715576745132301 true false 0x161335452301 0 0x7c6747352707 true []
    h.p19 (by decide +kernel)

theorem end6840 (h : Pending) : Excludes 13 6 29 0x5c155614132301 :=
  shadow 0x5c155614132301 false false 0x4541132301 0 0x5c4c1c false [1]
    h.p11 (by decide +kernel)

theorem end6843 (h : Pending) : Excludes 13 6 29 0x6671545132301 :=
  shadow 0x6671545132301 false true 0x201 0x562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6844 (h : Pending) : Excludes 13 6 29 0x4c474656341201 :=
  shadow 0x4c474656341201 true false 0x3656341201 0 0x7c6c4737 true [6]
    h.p10 (by decide +kernel)

theorem end6845 : Excludes 13 6 29 0x27671514132301 :=
  early ThreeLayers.validThirteen 0x27671514132301 0x671514132301 0 (0x27,2,3,false,[1,2]) (by decide +kernel)

theorem end6846 : Excludes 13 6 29 0x2c1514132301 :=
  early ThreeLayers.validThirteen 0x2c1514132301 0x1514132301 0 (0x2c,2,3,false,[1,2]) (by decide +kernel)

theorem end6847 : Excludes 13 6 29 0x1c161545132301 :=
  early ThreeLayers.validThirteen 0x1c161545132301 0x161545132301 0 (0x1c,0,1,false,[0,1]) (by decide +kernel)

theorem end6848 : Excludes 13 6 29 0x3525576745022301 :=
  shadow 0x3525576745022301 false false 0x360335452301 0 0xbcac9c8c7c6c564c2c0c false [0]
    f20 (by decide +kernel)

theorem end6849 : Excludes 13 6 29 0x5c25576745022301 :=
  shadow 0x5c25576745022301 false false 0x360335452301 0 0x6c574c372c170c false [0]
    f20 (by decide +kernel)

theorem end6850 : Excludes 13 6 29 0x4525576745022301 :=
  early ThreeLayers.validThirteen 0x4525576745022301 0x25576745022301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end6851 (h : Pending) : Excludes 13 6 29 0x5c462445022301 :=
  shadow 0x5c462445022301 false true 0x201 0x153134 0x56463423160c false [0]
    h.p0 (by decide +kernel)

theorem end6853 (h : Pending) : Excludes 13 6 29 0x2c45022301 :=
  shadow 0x2c45022301 false false 0x201 0x34 0x45352c150c false [0]
    h.p0 (by decide +kernel)

theorem end6855 (h : Pending) : Excludes 13 6 29 0x5c2445022301 :=
  shadow 0x5c2445022301 false true 0x201 0x3134 0x453423150c false [0]
    h.p0 (by decide +kernel)

theorem end6857 (h : Pending) : Excludes 13 6 29 0x36462445022301 :=
  shadow 0x36462445022301 true false 0x2445131201 0 0xbcac9c8c7c6c341301 true [6]
    h.p16 (by decide +kernel)

theorem end6858 (h : Pending) : Excludes 13 6 29 0x6c462445022301 :=
  shadow 0x6c462445022301 false true 0x4541132301 0 0x6c5c463c23160c false [0]
    h.p11 (by decide +kernel)

theorem end6860 : Excludes 13 6 29 0x7c474656340201 :=
  shadow 0x7c474656340201 false false 0x5414132301 0 0x6c57463c27160c false [0]
    f12 (by decide +kernel)

theorem end6861 (h : Pending) : Excludes 13 6 29 0x686745341201 :=
  shadow 0x686745341201 false true 0x201 0x4534 0xbcac9c8c7c6c1201 false [6]
    h.p0 (by decide +kernel)

theorem end6862 : Excludes 13 6 29 0x37474656340201 :=
  early ThreeLayers.validThirteen 0x37474656340201 0x474656340201 0 (0x37,21,21,true,[6]) (by decide +kernel)

theorem end6863 (h : Pending) : Excludes 13 6 29 0x5c5624130201 :=
  shadow 0x5c5624130201 false false 0x201 0x5634 0x5c463425130c false [0]
    h.p0 (by decide +kernel)

theorem end6864 (h : Pending) : Excludes 13 6 29 0x66745341201 :=
  shadow 0x66745341201 false true 0x201 0x5634 0xbcac9c8c7c6c5c24130c false [0]
    h.p0 (by decide +kernel)

theorem end6865 (h : Pending) : Excludes 13 6 29 0x255624130201 :=
  shadow 0x255624130201 false false 0x201 0x4513 0xbcac9c8c7c6c5c4c2c false [2]
    h.p0 (by decide +kernel)

theorem end6867 (h : Pending) : Excludes 13 6 29 0x255614132301 :=
  shadow 0x255614132301 false true 0x32301 0x45 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end6868 (h : Pending) : Excludes 13 6 29 0x6c56340201 :=
  shadow 0x6c56340201 false true 0x201 0x34 0x26150c false [0]
    h.p0 (by decide +kernel)

theorem end6869 (h : Pending) : Excludes 13 6 29 0x4c45130201 :=
  shadow 0x4c45130201 false false 0x201 0x34 0x5c4c3425130c false [0]
    h.p0 (by decide +kernel)

theorem end6870 (h : Pending) : Excludes 13 6 29 0x1c45022301 :=
  shadow 0x1c45022301 false true 0x201 0x34 0x4535120c false [0]
    h.p0 (by decide +kernel)

theorem end6872 (h : Pending) : Excludes 13 6 29 0x1445130201 :=
  shadow 0x1445130201 false true 0x32301 0 0xbcac9c8c7c6c5c4c1c03 false [1]
    h.p1 (by decide +kernel)

theorem end6873 (h : Pending) : Excludes 13 6 29 0x3c340201 :=
  shadow 0x3c340201 false false 0x201 0 0x4c3c24130c false [0]
    h.p0 (by decide +kernel)

theorem end6874 (h : Pending) : Excludes 13 6 29 0x5c5b7bab397989671545132301 :=
  shadow 0x5c5b7bab397989671545132301 true false 0x361335452301 0xa58a9a78 0xbcab9a8b78695a4b3a291807 true []
    h.p21 (by decide +kernel)

theorem end6875 (h : Pending) : Excludes 13 6 29 0x6a288a9a78144656340201 :=
  shadow 0x6a288a9a78144656340201 false false 0x37576745132301 0x9581 0xbcac9c89786c59483c29180c false [0]
    h.p53 (by decide +kernel)

theorem end6876 (h : Pending) : Excludes 13 6 29 0x7c597989671545132301 :=
  shadow 0x7c597989671545132301 true false 0x78671335452301 0 0x9c8969352402 true []
    h.p46 (by decide +kernel)

theorem end6877 : Excludes 13 6 29 0x233b7bab597989671545132301 :=
  early ThreeLayers.validThirteen 0x233b7bab597989671545132301 0x3b7bab597989671545132301 0 (0x23,26,26,false,[]) (by decide +kernel)

theorem end6878 : Excludes 13 6 29 0x56684a288a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x56684a288a9a78144656340201 0x684a288a9a78144656340201 0 (0x56,18,18,false,[]) (by decide +kernel)

theorem end6880 : Excludes 13 6 29 0x133b7bab597989671545132301 :=
  early ThreeLayers.validThirteen 0x133b7bab597989671545132301 0x3b7bab597989671545132301 0 (0x13,26,26,false,[]) (by decide +kernel)

theorem end6881 : Excludes 13 6 29 0x16684a288a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x16684a288a9a78144656340201 0x684a288a9a78144656340201 0 (0x16,18,18,false,[]) (by decide +kernel)

theorem end6883 (h : Pending) : Excludes 13 6 29 0x565b7bab397989671545132301 :=
  shadow 0x565b7bab397989671545132301 true false 0x36671335452301 0x597989 0xbc352402 true []
    h.p43 (by decide +kernel)

theorem end6884 (h : Pending) : Excludes 13 6 29 0x3c3b7bab597989671545132301 :=
  shadow 0x3c3b7bab597989671545132301 true false 0x3645132301 0x5a8a9a7815 0xbcab9a897867 true []
    h.p36 (by decide +kernel)

theorem end6885 : Excludes 13 6 29 0x153b7bab597989671545132301 :=
  early ThreeLayers.validThirteen 0x153b7bab597989671545132301 0x3b7bab597989671545132301 0 (0x15,22,22,false,[]) (by decide +kernel)

theorem end6886 : Excludes 13 6 29 0x135b7bab397989671545132301 :=
  early ThreeLayers.validThirteen 0x135b7bab397989671545132301 0x5b7bab397989671545132301 0 (0x13,22,22,false,[]) (by decide +kernel)

theorem end6887 : Excludes 13 6 29 0x235b7bab397989671545132301 :=
  early ThreeLayers.validThirteen 0x235b7bab397989671545132301 0x5b7bab397989671545132301 0 (0x23,22,22,false,[]) (by decide +kernel)

theorem end6888 : Excludes 13 6 29 0x23397989671545132301 :=
  early ThreeLayers.validThirteen 0x23397989671545132301 0x397989671545132301 0 (0x23,22,22,false,[]) (by decide +kernel)

theorem end6892 : Excludes 13 6 29 0x453b7bab597989671545132301 :=
  early ThreeLayers.validThirteen 0x453b7bab597989671545132301 0x3b7bab597989671545132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end6893 (h : Pending) : Excludes 13 6 29 0x363b7bab597989671545132301 :=
  shadow 0x363b7bab597989671545132301 false true 0x201 0x6a2a9a804878465634 0xbcac9c7858473c251403 false [3]
    h.p0 (by decide +kernel)

theorem end6895 (h : Pending) : Excludes 13 6 29 0x4cbc684a288a9a78144656340201 :=
  shadow 0x4cbc684a288a9a78144656340201 true false 0x37671335452301 0x5a8a9a08 0xbcac8a7b6858483828 true []
    h.p45 (by decide +kernel)

theorem end6896 (h : Pending) : Excludes 13 6 29 0x4c684a288a9a78144656340201 :=
  shadow 0x4c684a288a9a78144656340201 true false 0x361335452301 0x59798907 0xac897a6757473727 true []
    h.p21 (by decide +kernel)

theorem end6897 (h : Pending) : Excludes 13 6 29 0x69684a288a9a78144656340201 :=
  shadow 0x69684a288a9a78144656340201 false false 0x201 0x684928897814465634 0xbcac9c6c false [6]
    h.p0 (by decide +kernel)

theorem end6898 : Excludes 13 6 29 0x233868785614132301 :=
  early ThreeLayers.validThirteen 0x233868785614132301 0x3868785614132301 0 (0x23,21,21,false,[]) (by decide +kernel)

theorem end6900 : Excludes 13 6 29 0x14684a288a9a78144656340201 :=
  early ThreeLayers.validThirteen 0x14684a288a9a78144656340201 0x684a288a9a78144656340201 0 (0x14,23,23,false,[]) (by decide +kernel)

theorem end6901 (h : Pending) : Excludes 13 6 29 0x5a3b7bab597989671545132301 :=
  shadow 0x5a3b7bab597989671545132301 false false 0x597989671545132301 0x3a7a 0xbcac5c false [5]
    h.p85 (by decide +kernel)

theorem end6902 (h : Pending) : Excludes 13 6 29 0x3a5b7bab397989671545132301 :=
  shadow 0x3a5b7bab397989671545132301 false false 0x37576745132301 0x9a5a1989 0xbcac796859483c false [3]
    h.p53 (by decide +kernel)

theorem end6903 (h : Pending) : Excludes 13 6 29 0x34693868785614132301 :=
  shadow 0x34693868785614132301 true false 0x624656341201 0x47 0xbcac9c8c78685648362808 true []
    h.p59 (by decide +kernel)

theorem end6904 (h : Pending) : Excludes 13 6 29 0x395b9bab893715576745132301 :=
  shadow 0x395b9bab893715576745132301 true false 0x35576745132301 0x179189 0xbc8a7c68594a28190a true []
    h.p112 (by decide +kernel)

theorem end6905 (h : Pending) : Excludes 13 6 29 0x593b9bab893715576745132301 :=
  shadow 0x593b9bab893715576745132301 true false 0x577989671545132301 0x39 0xbc9c8a7c6a4a240a true []
    h.p111 (by decide +kernel)

theorem end6910 (h : Pending) : Excludes 13 6 29 0x7671545132301 :=
  shadow 0x7671545132301 false true 0x201 0x562434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6913 : Excludes 13 6 29 0x4c14465634120201 :=
  shadow 0x4c14465634120201 false false 0x360335452301 0 0x6c5c4c3c2c1c0c false [0]
    f20 (by decide +kernel)

theorem end6914 : Excludes 13 6 29 0x3414465634120201 :=
  early ThreeLayers.validThirteen 0x3414465634120201 0x14465634120201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end6916 (h : Pending) : Excludes 13 6 29 0x12144656340201 :=
  shadow 0x12144656340201 false false 0x4541132301 0 0xbcac9c8c7c6c3c25140c false [0]
    h.p11 (by decide +kernel)

theorem end6918 (h : Pending) : Excludes 13 6 29 0x4668785614132301 :=
  shadow 0x4668785614132301 true false 0x244656341201 0 0xbcac9c8c7c675c473c2707 true [3]
    h.p35 (by decide +kernel)

theorem end6919 (h : Pending) : Excludes 13 6 29 0x61545132301 :=
  shadow 0x61545132301 false true 0x201 0x2434 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6921 (h : Pending) : Excludes 13 6 29 0x463868785614132301 :=
  shadow 0x463868785614132301 true false 0x244656341201 0 0xbcac9c8c675647362707 true []
    h.p35 (by decide +kernel)

theorem end6922 (h : Pending) : Excludes 13 6 29 0x23144656340201 :=
  shadow 0x23144656340201 true false 0x13340201 0x24 0xbcac9c8c7c6c12 true [6]
    h.p3 (by decide +kernel)

theorem end6923 (h : Pending) : Excludes 13 6 29 0x5c15576745132301 :=
  shadow 0x5c15576745132301 true false 0x361335452301 0 0x7c675c473c2707 true [3]
    h.p21 (by decide +kernel)

theorem end6924 (h : Pending) : Excludes 13 6 29 0x7c474656341201 :=
  shadow 0x7c474656341201 true false 0x231201 0x5645 0x7c6c4537261504 true [6]
    h.p2 (by decide +kernel)

theorem end6925 (h : Pending) : Excludes 13 6 29 0x7474656341201 :=
  shadow 0x7474656341201 true false 0x4504341201 0 0xbcac9c8c7c6c5636 true [6]
    h.p14 (by decide +kernel)

theorem end6926 : Excludes 13 6 29 0x45614132301 :=
  early ThreeLayers.validThirteen 0x45614132301 0x5614132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6927 (h : Pending) : Excludes 13 6 29 0x1c34120201 :=
  shadow 0x1c34120201 false false 0x201 0x34 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end6928 : Excludes 13 6 29 0x4515576745132301 :=
  early ThreeLayers.validThirteen 0x4515576745132301 0x15576745132301 0 (0x45,22,22,true,[7]) (by decide +kernel)

theorem end6931 : Excludes 13 6 29 0x37474656341201 :=
  early ThreeLayers.validThirteen 0x37474656341201 0x474656341201 0 (0x37,21,21,true,[6]) (by decide +kernel)

theorem end6932 (h : Pending) : Excludes 13 6 29 0x4c044656341201 :=
  shadow 0x4c044656341201 true false 0x4504341201 0 0x6c5636 true [6]
    h.p14 (by decide +kernel)

theorem end6933 (h : Pending) : Excludes 13 6 29 0x4c561514132301 :=
  shadow 0x4c561514132301 true false 0x4504341201 0 0x6c563c231606 true [3]
    h.p14 (by decide +kernel)

theorem end6934 : Excludes 13 6 29 0x26161545132301 :=
  early ThreeLayers.validThirteen 0x26161545132301 0x161545132301 0 (0x26,2,3,false,[1,2]) (by decide +kernel)

theorem end6935 (h : Pending) : Excludes 13 6 29 0x6c5624130201 :=
  shadow 0x6c5624130201 false true 0x201 0x5634 0x56463425130c false [0]
    h.p0 (by decide +kernel)

theorem end6936 : Excludes 13 6 29 0x34044656341201 :=
  early ThreeLayers.validThirteen 0x34044656341201 0x44656341201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end6937 : Excludes 13 6 29 0x4561514132301 :=
  early ThreeLayers.validThirteen 0x4561514132301 0x561514132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6938 (h : Pending) : Excludes 13 6 29 0x265624130201 :=
  shadow 0x265624130201 false false 0x201 0x4513 0xbcac9c8c7c6c5c4c2c false [2]
    h.p0 (by decide +kernel)

theorem end6939 (h : Pending) : Excludes 13 6 29 0x14044656341201 :=
  shadow 0x14044656341201 true false 0x1404341201 0 0xbcac9c8c7c6c35 true [6]
    h.p13 (by decide +kernel)

theorem end6940 (h : Pending) : Excludes 13 6 29 0x45561514132301 :=
  shadow 0x45561514132301 false false 0x4541132301 0 0xbcac9c8c7c6c5c4c14 false [4]
    h.p11 (by decide +kernel)

theorem end6943 (h : Pending) : Excludes 13 6 29 0x5c3715576745132301 :=
  shadow 0x5c3715576745132301 true false 0x361335452301 0 0x7c6747352707 true []
    h.p21 (by decide +kernel)

theorem end6944 : Excludes 13 6 29 0x453715576745132301 :=
  early ThreeLayers.validThirteen 0x453715576745132301 0x3715576745132301 0 (0x45,22,22,false,[]) (by decide +kernel)

theorem end6945 (h : Pending) : Excludes 13 6 29 0x3c3715576745132301 :=
  shadow 0x3c3715576745132301 true false 0x3645132301 0x51 0x7c6747241507 true []
    h.p36 (by decide +kernel)

theorem end6947 : Excludes 13 6 29 0x233715576745132301 :=
  early ThreeLayers.validThirteen 0x233715576745132301 0x3715576745132301 0 (0x23,20,20,false,[]) (by decide +kernel)

theorem end6951 (h : Pending) : Excludes 13 6 29 0x265614132301 :=
  shadow 0x265614132301 false true 0x32301 0x45 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end6953 (h : Pending) : Excludes 13 6 29 0x51445132301 :=
  shadow 0x51445132301 false true 0x201 0x2334 0xbcac9c8c7c6c5c4c3c120c false [0]
    h.p0 (by decide +kernel)

theorem end6954 : Excludes 13 6 29 0x251514132301 :=
  early ThreeLayers.validThirteen 0x251514132301 0x1514132301 0 (0x25,2,3,false,[1,2]) (by decide +kernel)

theorem end6955 (h : Pending) : Excludes 13 6 29 0x353715576745132301 :=
  shadow 0x353715576745132301 true false 0x351545132301 0 0xbcac9c8c7c462606 true []
    h.p62 (by decide +kernel)

theorem end6957 (h : Pending) : Excludes 13 6 29 0x4c5614132301 :=
  shadow 0x4c5614132301 true false 0x231201 0x45 0x56463c2606 true [3]
    h.p2 (by decide +kernel)

theorem end6958 : Excludes 13 6 29 0x344656341201 :=
  early ThreeLayers.validThirteen 0x344656341201 0x4656341201 0 (0x34,21,21,true,[6]) (by decide +kernel)

theorem end6960 (h : Pending) : Excludes 13 6 29 0x455614132301 :=
  shadow 0x455614132301 true false 0x231201 0x14 0xbcac9c8c7c6c5c453c251205 true [3]
    h.p2 (by decide +kernel)

theorem end6961 (h : Pending) : Excludes 13 6 29 0x4c1445132301 :=
  shadow 0x4c1445132301 true false 0x231201 0x14 0x453c2505 true [3]
    h.p2 (by decide +kernel)

theorem end6962 (h : Pending) : Excludes 13 6 29 0x4c1514132301 :=
  shadow 0x4c1514132301 true false 0x231201 0x14 0x453c2505 true [3]
    h.p2 (by decide +kernel)

theorem end6963 (h : Pending) : Excludes 13 6 29 0x5c45130201 :=
  shadow 0x5c45130201 false true 0x201 0x34 0x3425130c false [0]
    h.p0 (by decide +kernel)

theorem end6964 : Excludes 13 6 29 0x41445132301 :=
  early ThreeLayers.validThirteen 0x41445132301 0x1445132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6965 : Excludes 13 6 29 0x41514132301 :=
  early ThreeLayers.validThirteen 0x41514132301 0x1514132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6966 (h : Pending) : Excludes 13 6 29 0x1c24130201 :=
  shadow 0x1c24130201 false false 0x201 0x34 0x3c231c0c false [0]
    h.p0 (by decide +kernel)

theorem end6967 (h : Pending) : Excludes 13 6 29 0x345341201 :=
  shadow 0x345341201 false true 0x201 0x34 0xbcac9c8c7c6c5c24130c false [0]
    h.p0 (by decide +kernel)

theorem end6968 (h : Pending) : Excludes 13 6 29 0x1334120201 :=
  shadow 0x1334120201 false false 0x201 0x12 0xbcac9c8c7c6c5c4c3c1c false [1]
    h.p0 (by decide +kernel)

theorem end6969 (h : Pending) : Excludes 13 6 29 0x1224130201 :=
  shadow 0x1224130201 false false 0x201 0x23 0xbcac9c8c7c6c5c4c3c1c false [1]
    h.p0 (by decide +kernel)

theorem end6970 (h : Pending) : Excludes 13 6 29 0x2514132301 :=
  shadow 0x2514132301 false true 0x32301 0 0xbcac9c8c7c6c5c4c2c1301 false [2]
    h.p1 (by decide +kernel)

theorem end6971 : Excludes 13 6 29 0x145132301 :=
  early ThreeLayers.validThirteen 0x145132301 0x45132301 0 (1,18,18,true,[3]) (by decide +kernel)

theorem end6975 (h : Pending) : Excludes 13 6 29 0x1c130201 :=
  shadow 0x1c130201 false false 0x201 0 0x3c231c0c false [0]
    h.p0 (by decide +kernel)

theorem end6978 (h : Pending) : Excludes 13 6 29 0x2c022301 :=
  shadow 0x2c022301 false false 0x201 0 0x2c130c false [0]
    h.p0 (by decide +kernel)

theorem end6979 (h : Pending) : Excludes 13 6 29 0x4c340201 :=
  shadow 0x4c340201 false true 0x201 0 0x24130c false [0]
    h.p0 (by decide +kernel)

theorem end6980 (h : Pending) : Excludes 13 6 29 0x1c022301 :=
  shadow 0x1c022301 false true 0x201 0 0x120c false [0]
    h.p0 (by decide +kernel)

theorem end6982 (h : Pending) : Excludes 13 6 29 0x4c14132301 :=
  shadow 0x4c14132301 true false 0x231201 0 0x3c2404 true [3]
    h.p2 (by decide +kernel)

theorem end6984 : Excludes 13 6 29 0x414132301 :=
  early ThreeLayers.validThirteen 0x414132301 0x14132301 0 (4,18,18,true,[3]) (by decide +kernel)

theorem end6986 (h : Pending) : Excludes 13 6 29 0x1c120201 :=
  shadow 0x1c120201 false false 0x201 0 0x2c1c0c false [0]
    h.p0 (by decide +kernel)

theorem end6988 : Excludes 13 6 29 0x1132301 :=
  early ThreeLayers.validThirteen 0x1132301 0x132301 0 (1,18,18,true,[3]) (by decide +kernel)

#print axioms end6988
end Frontier
