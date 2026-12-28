import TenFour

/-! 12 wires. Prefixes at depths 14 and above. -/

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Order12
open Packed LayerCuts GapBounds

private def pairs : List Nat := [1,2,3,4,5,6,7,8,9,0xa,0xb,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x23,0x24,0x25,0x26,0x27,0x28,0x29,0x2a,0x2b,0x34,0x35,0x36,0x37,0x38,0x39,0x3a,0x3b,0x45,0x46,0x47,0x48,0x49,0x4a,0x4b,0x56,0x57,0x58,0x59,0x5a,0x5b,0x67,0x68,0x69,0x6a,0x6b,0x78,0x79,0x7a,0x7b,0x89,0x8a,0x8b,0x9a,0x9b,0xab]
private theorem full : Complete 12 pairs := by decide +kernel

private theorem d1877 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355a353925599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x355a353925599b055a1aab13398937576745132301 4 [] [] [(0x58,8,8,true,[10]),(0x59,16,16,false,[]),(0x9a,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1876 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x26033a37676bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x26033a37676bab577b177a69798947465614132301 3 [] [] [(0x36,0,0,false,[3]),(0x3a,0,0,false,[]),(0x6a,0,18,true,[10])]
    (by decide +kernel) trivial

private theorem d1875 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585a3925599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x585a3925599b055a1aab13398937576745132301 3 [] [] [(0x38,8,8,false,[3]),(0x3a,8,8,true,[10]),(0x89,16,16,false,[]),(0x8a,8,8,false,[]),(0x9a,16,4,false,[4])]
    (by decide +kernel) trivial

private theorem d1874 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a353925599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x5a353925599b055a1aab13398937576745132301 3 [(0x35,0,0x355a353925599b055a1aab13398937576745132301)] [] [(0x34,16,4,true,[9]),(0x36,16,6,true,[9]),(0x38,8,8,true,[10]),(0x58,8,8,true,[10]),(0x59,16,16,false,[]),(0x9a,8,8,false,[8])]
    (by decide +kernel) ⟨d1877 lb,trivial⟩

private theorem d1873 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x38353925599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x38353925599b055a1aab13398937576745132301 4 [] [] [(0x58,8,8,false,[]),(0x59,16,16,false,[]),(0x5a,8,8,true,[10]),(0x89,16,16,false,[]),(0x8a,8,8,false,[8]),(0x9a,16,4,false,[4])]
    (by decide +kernel) trivial

private theorem d1872 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a9a3525599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x5a9a3525599b055a1aab13398937576745132301 3 [(0x39,0x9a4535,0x26033a37676bab577b177a69798947465614132301)] [(0x59,0x9a3525,0x63a37676bab577b177a69798947465614132301)] [(0x35,2,2,false,[])]
    (by decide +kernel) ⟨d1876 lb,trivial⟩

private theorem d1871 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x399a3525599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x399a3525599b055a1aab13398937576745132301 4 [(0x5a,0x9a4535,0x26033a37676bab577b177a69798947465614132301)] [(0x59,0x35,0x585a3925599b055a1aab13398937576745132301)] [(0x9a,2,2,false,[])]
    (by decide +kernel) ⟨d1876 lb,trivial⟩

private theorem d1870 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a593525599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x5a593525599b055a1aab13398937576745132301 3 [] [(0x35,0x35,0x585a3925599b055a1aab13398937576745132301),(0x58,0,0x585a3925599b055a1aab13398937576745132301)] [(0x3a,2,2,false,[]),(0x45,16,4,true,[9]),(0x56,16,6,true,[9]),(0x9a,16,4,false,[4])]
    (by decide +kernel) trivial

private theorem d1869 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x63a37676bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x63a37676bab577b177a69798947465614132301 2 [(0x23,0,0x26033a37676bab577b177a69798947465614132301),(0x34,0x23,0x26033a37676bab577b177a69798947465614132301),(0x36,0x23,0x26033a37676bab577b177a69798947465614132301),(0x38,0x23,0x26033a37676bab577b177a69798947465614132301)] [] [(0x6a,0,18,false,[])]
    (by decide +kernel) ⟨d1876 lb,d1876 lb,d1876 lb,d1876 lb,trivial⟩

private theorem d1868 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x33a37676bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x33a37676bab577b177a69798947465614132301 2 [(0x26,0,0x26033a37676bab577b177a69798947465614132301),(0x36,0x23,0x26033a37676bab577b177a69798947465614132301)] [] [(0x3a,0,0,false,[]),(0x6a,16,16,false,[])]
    (by decide +kernel) ⟨d1876 lb,d1876 lb,trivial⟩

private theorem d1867 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7a6a06676bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x7a6a06676bab577b177a69798947465614132301 2 [] [] [(0x26,2,2,true,[10]),(0x27,2,2,true,[10]),(0x3a,2,2,false,[2]),(0x46,0,18,true,[3]),(0x67,0,0,false,[]),(0x68,0,18,true,[3])]
    (by decide +kernel) trivial

private theorem d1866 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a399a599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9a399a599b055a1aab13398937576745132301 2 [(0x23,0x896959,0x5a9a3525599b055a1aab13398937576745132301),(0x25,0x9a4525,0x63a37676bab577b177a69798947465614132301),(0x34,0x89695923,0x5a9a3525599b055a1aab13398937576745132301),(0x35,0x89695923,0x5a9a3525599b055a1aab13398937576745132301),(0x36,0x89695923,0x5a9a3525599b055a1aab13398937576745132301),(0x38,0x89695923,0x5a9a3525599b055a1aab13398937576745132301)] [] [(0x59,0,0,false,[])]
    (by decide +kernel) ⟨d1872 lb,d1869 lb,d1872 lb,d1872 lb,d1872 lb,d1872 lb,trivial⟩

private theorem d1865 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x23399a599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x23399a599b055a1aab13398937576745132301 3 [(0x35,0x8958,0x399a3525599b055a1aab13398937576745132301),(0x9a,0x896959,0x5a9a3525599b055a1aab13398937576745132301)] [] [(0x39,16,16,false,[]),(0x3a,2,2,false,[]),(0x59,0,0,false,[])]
    (by decide +kernel) ⟨d1871 lb,d1872 lb,trivial⟩

private theorem d1864 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x233a39599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x233a39599b055a1aab13398937576745132301 3 [(0x35,0,0x38353925599b055a1aab13398937576745132301)] [] [(0x39,16,16,false,[]),(0x3a,2,2,false,[]),(0x5a,0,0,false,[]),(0x9a,16,4,false,[4])]
    (by decide +kernel) ⟨d1873 lb,trivial⟩

private theorem d1863 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x399a25599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x399a25599b055a1aab13398937576745132301 3 [(0x34,0x8958,0x399a3525599b055a1aab13398937576745132301),(0x35,0x8958,0x399a3525599b055a1aab13398937576745132301),(0x36,0x8958,0x399a3525599b055a1aab13398937576745132301),(0x38,0x8958,0x399a3525599b055a1aab13398937576745132301),(0x59,0x35,0x5a593525599b055a1aab13398937576745132301),(0x9a,0x9a4525,0x63a37676bab577b177a69798947465614132301)] [] [(0x5a,2,2,false,[])]
    (by decide +kernel) ⟨d1871 lb,d1871 lb,d1871 lb,d1871 lb,d1870 lb,d1869 lb,trivial⟩

private theorem d1862 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a5a25599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9a5a25599b055a1aab13398937576745132301 3 [(0x39,0,0x5a353925599b055a1aab13398937576745132301)] [] [(0x35,2,2,false,[3]),(0x3a,8,8,false,[8]),(0x58,8,8,true,[10]),(0x59,2,2,false,[])]
    (by decide +kernel) ⟨d1874 lb,trivial⟩

private theorem d1861 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585a25599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x585a25599b055a1aab13398937576745132301 3 [(0x38,0x89,0x585a3925599b055a1aab13398937576745132301),(0x39,0,0x585a3925599b055a1aab13398937576745132301),(0x89,0x38,0x585a3925599b055a1aab13398937576745132301)] [] [(0x3a,16,16,true,[10]),(0x8a,8,8,false,[]),(0x9a,8,8,true,[10])]
    (by decide +kernel) ⟨d1875 lb,d1875 lb,d1875 lb,trivial⟩

private theorem d1860 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a3925599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x5a3925599b055a1aab13398937576745132301 3 [(0x35,0,0x38353925599b055a1aab13398937576745132301),(0x3a,0,0x5a353925599b055a1aab13398937576745132301),(0x58,0,0x585a3925599b055a1aab13398937576745132301)] [] [(0x59,16,16,false,[]),(0x9a,16,4,false,[4])]
    (by decide +kernel) ⟨d1873 lb,d1874 lb,d1875 lb,trivial⟩

private theorem d1859 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a3925599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x3a3925599b055a1aab13398937576745132301 3 [(0x35,0,0x38353925599b055a1aab13398937576745132301),(0x38,0,0x38353925599b055a1aab13398937576745132301),(0x5a,0,0x5a353925599b055a1aab13398937576745132301)] [] [(0x34,16,4,true,[9]),(0x36,16,6,true,[9]),(0x59,16,16,false,[]),(0x9a,16,4,false,[4])]
    (by decide +kernel) ⟨d1873 lb,d1873 lb,d1874 lb,trivial⟩

private theorem d1858 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x353925599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x353925599b055a1aab13398937576745132301 3 [(0x38,0,0x38353925599b055a1aab13398937576745132301),(0x3a,0,0x38353925599b055a1aab13398937576745132301),(0x5a,0,0x5a353925599b055a1aab13398937576745132301)] [] [(0x34,16,4,true,[9]),(0x36,16,6,true,[9]),(0x59,16,16,false,[]),(0x9a,16,4,false,[4])]
    (by decide +kernel) ⟨d1873 lb,d1873 lb,d1874 lb,trivial⟩

private theorem d1857 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a3525599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9a3525599b055a1aab13398937576745132301 3 [(0x39,0,0x399a3525599b055a1aab13398937576745132301),(0x59,0,0x5a593525599b055a1aab13398937576745132301),(0x5a,0,0x5a9a3525599b055a1aab13398937576745132301)] [] [(0x3a,2,2,false,[])]
    (by decide +kernel) ⟨d1871 lb,d1870 lb,d1872 lb,trivial⟩

private theorem d1856 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x593525599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x593525599b055a1aab13398937576745132301 3 [(0x5a,0,0x5a593525599b055a1aab13398937576745132301)] [] [(0x35,2,2,false,[]),(0x3a,2,2,false,[3]),(0x9a,16,4,false,[4])]
    (by decide +kernel) ⟨d1870 lb,trivial⟩

private theorem d1855 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x2339599b3a055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x2339599b3a055a1aab13398937576745132301 3 [] [] [(0x35,10,11,true,[10]),(0x39,2,2,false,[]),(0x3a,16,16,false,[]),(0x5a,16,16,true,[10]),(0x9a,10,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1854 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4546044b34463a394916693868785614132301 :=
  GapBounds.node lb full 0x4546044b34463a394916693868785614132301 2 [] [] [(0x56,5,5,false,[]),(0x5a,0,26,true,[10]),(0x5b,4,27,true,[11]),(0x6a,16,16,true,[10]),(0x6b,4,27,true,[11]),(0xab,0,18,true,[11])]
    (by decide +kernel) trivial

private theorem d1853 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a37676bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x3a37676bab577b177a69798947465614132301 0 [(3,0,0x33a37676bab577b177a69798947465614132301),(6,0,0x63a37676bab577b177a69798947465614132301),(0x23,0x1202,0x33a37676bab577b177a69798947465614132301),(0x26,0x1202,0x63a37676bab577b177a69798947465614132301),(0x34,0x231202,0x33a37676bab577b177a69798947465614132301),(0x36,0x231202,0x33a37676bab577b177a69798947465614132301),(0x38,0x231202,0x33a37676bab577b177a69798947465614132301)] [] [(0x6a,16,16,false,[])]
    (by decide +kernel) ⟨d1868 lb,d1869 lb,d1868 lb,d1869 lb,d1868 lb,d1868 lb,d1868 lb,trivial⟩

private theorem d1852 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6a06676bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x6a06676bab577b177a69798947465614132301 2 [(0x7a,0,0x7a6a06676bab577b177a69798947465614132301)] [] [(0x26,0,18,true,[3]),(0x37,0,18,false,[6]),(0x46,0,18,true,[3]),(0x67,0,0,false,[]),(0x68,0,18,true,[3])]
    (by decide +kernel) ⟨d1867 lb,trivial⟩

private theorem d1851 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x399a599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x399a599b055a1aab13398937576745132301 2 [(0x23,0,0x23399a599b055a1aab13398937576745132301),(0x25,0,0x399a25599b055a1aab13398937576745132301),(0x34,0x23,0x23399a599b055a1aab13398937576745132301),(0x35,0x23,0x23399a599b055a1aab13398937576745132301),(0x36,0x23,0x23399a599b055a1aab13398937576745132301),(0x38,0x23,0x23399a599b055a1aab13398937576745132301),(0x9a,0,0x9a399a599b055a1aab13398937576745132301)] [] [(0x59,0,0,false,[])]
    (by decide +kernel) ⟨d1865 lb,d1863 lb,d1865 lb,d1865 lb,d1865 lb,d1865 lb,d1866 lb,trivial⟩

private theorem d1850 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a39599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x3a39599b055a1aab13398937576745132301 2 [(0x23,0,0x233a39599b055a1aab13398937576745132301),(0x25,0,0x3a3925599b055a1aab13398937576745132301),(0x35,0x23,0x233a39599b055a1aab13398937576745132301),(0x38,0x23,0x233a39599b055a1aab13398937576745132301)] [] [(0x34,16,4,true,[9]),(0x36,16,6,true,[9]),(0x5a,0,0,false,[]),(0x9a,16,4,false,[4])]
    (by decide +kernel) ⟨d1864 lb,d1859 lb,d1864 lb,d1864 lb,trivial⟩

private theorem d1849 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a25599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9a25599b055a1aab13398937576745132301 3 [(0x35,0,0x9a3525599b055a1aab13398937576745132301),(0x39,0,0x399a25599b055a1aab13398937576745132301)] [(0x3a,0x23,0x8898b355b5a199a38353715576745132301)] [(0x59,24,10,false,[5]),(0x5a,2,2,false,[])]
    (by decide +kernel) ⟨d1857 lb,d1863 lb,trivial⟩

private theorem d1848 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a25599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x5a25599b055a1aab13398937576745132301 3 [(0x39,0,0x5a3925599b055a1aab13398937576745132301),(0x58,0,0x585a25599b055a1aab13398937576745132301),(0x9a,0,0x9a5a25599b055a1aab13398937576745132301)] [] [(0x35,2,2,false,[3]),(0x3a,16,16,true,[10]),(0x59,2,2,false,[])]
    (by decide +kernel) ⟨d1860 lb,d1861 lb,d1862 lb,trivial⟩

private theorem d1847 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3925599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x3925599b055a1aab13398937576745132301 3 [(0x35,0,0x353925599b055a1aab13398937576745132301),(0x3a,0,0x3a3925599b055a1aab13398937576745132301),(0x5a,0,0x5a3925599b055a1aab13398937576745132301)] [] [(0x59,16,16,false,[]),(0x9a,16,4,false,[4])]
    (by decide +kernel) ⟨d1858 lb,d1859 lb,d1860 lb,trivial⟩

private theorem d1846 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3525599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x3525599b055a1aab13398937576745132301 3 [(0x59,0,0x593525599b055a1aab13398937576745132301),(0x9a,0,0x9a3525599b055a1aab13398937576745132301)] [] [(0x39,2,2,false,[]),(0x3a,2,2,false,[3]),(0x5a,16,16,true,[10])]
    (by decide +kernel) ⟨d1856 lb,d1857 lb,trivial⟩

private theorem d1845 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x39599b3a055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x39599b3a055a1aab13398937576745132301 2 [(0x23,0,0x2339599b3a055a1aab13398937576745132301),(0x34,0x23,0x2339599b3a055a1aab13398937576745132301),(0x36,0x23,0x2339599b3a055a1aab13398937576745132301),(0x38,0x23,0x2339599b3a055a1aab13398937576745132301)] [] [(0x25,10,11,true,[10]),(0x35,10,11,true,[10]),(0x5a,16,16,true,[10]),(0x9a,10,11,false,[5])]
    (by decide +kernel) ⟨d1855 lb,d1855 lb,d1855 lb,d1855 lb,trivial⟩

private theorem d1844 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x58055b355a59383918893715576745132301 :=
  GapBounds.node lb full 0x58055b355a59383918893715576745132301 2 [(0x25,0x78673423,0x4546044b34463a394916693868785614132301)] [] [(0x5a,0,0,false,[5]),(0x5b,0,0,false,[]),(0x8a,16,16,true,[10]),(0x8b,8,27,true,[11]),(0xab,8,9,true,[11])]
    (by decide +kernel) ⟨d1854 lb,trivial⟩

private theorem d1843 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x593508898b3b3a199a583715576745132301 :=
  GapBounds.node lb full 0x593508898b3b3a199a583715576745132301 2 [] [] [(0x58,0,0,false,[5]),(0x89,0,0,false,[]),(0x9a,8,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1842 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x593508898b5b5a199a383715576745132301 :=
  GapBounds.node lb full 0x593508898b5b5a199a383715576745132301 2 [] [] [(0x58,0,0,false,[5]),(0x89,0,0,false,[]),(0x9a,8,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1841 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8898b355b5a199a38353715576745132301 :=
  GapBounds.node lb full 0x8898b355b5a199a38353715576745132301 2 [] [] [(0x58,0,0,false,[5]),(0x59,8,11,false,[5]),(0x89,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1840 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab46494b363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0xab46494b363b3a6a16693868785614132301 0 [] [(0x9a,0x7834241202,0x8898b355b5a199a38353715576745132301)] [(0x6a,16,9,false,[])]
    (by decide +kernel) trivial

private theorem d1839 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a46494b363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x9a46494b363b3a6a16693868785614132301 0 [] [(0x9b,0x7834241202,0x8898b355b5a199a38353715576745132301)] [(0x69,21,11,false,[])]
    (by decide +kernel) trivial

private theorem d1838 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab466b03363a4a4916693868785614132301 :=
  GapBounds.node lb full 0xab466b03363a4a4916693868785614132301 2 [] [(0x9a,0x7834,0x8898b355b5a199a38353715576745132301)] [(0x36,0,0,false,[3]),(0x3a,0,0,false,[]),(0x6a,4,9,false,[])]
    (by decide +kernel) trivial

private theorem d1837 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b466b03363a4a4916693868785614132301 :=
  GapBounds.node lb full 0x9b466b03363a4a4916693868785614132301 2 [] [(0x9a,0x7834,0x8898b355b5a199a38353715576745132301)] [(0x36,0,0,false,[3]),(0x39,0,0,false,[]),(0x69,10,10,false,[])]
    (by decide +kernel) trivial

private theorem d1836 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x33aab466b4a394916693868785614132301 :=
  GapBounds.node lb full 0x33aab466b4a394916693868785614132301 2 [] [(0xab,0x9a7834,0x8898b355b5a199a38353715576745132301)] [(0x36,0,0,false,[3]),(0x3a,0,0,false,[]),(0x6a,4,9,false,[])]
    (by decide +kernel) trivial

private theorem d1835 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46036b363a4a394916693868785614132301 :=
  GapBounds.node lb full 0x46036b363a4a394916693868785614132301 2 [] [(0xab,0x9a7834,0x8898b355b5a199a38353715576745132301)] [(0x36,0,0,false,[3]),(0x3b,0,0,false,[]),(0x6b,10,10,false,[])]
    (by decide +kernel) trivial

private theorem d1834 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46044b34463a394916693868785614132301 :=
  GapBounds.node lb full 0x46044b34463a394916693868785614132301 2 [(0x45,0,0x4546044b34463a394916693868785614132301),(0x47,0x6757,0x4546044b34463a394916693868785614132301)] [] [(0x4a,0,0,false,[4]),(0x4b,0,0,false,[]),(0x6a,16,16,true,[10]),(0x6b,4,27,true,[11]),(0xab,0,18,true,[11])]
    (by decide +kernel) ⟨d1854 lb,d1854 lb,trivial⟩

private theorem d1833 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46699b9a344b4a166a393868785614132301 :=
  GapBounds.node lb full 0x46699b9a344b4a166a393868785614132301 0 [] [] [(0x69,9,11,false,[])]
    (by decide +kernel) trivial

private theorem d1832 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x37676bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x37676bab577b177a69798947465614132301 0 [(0x3a,0,0x3a37676bab577b177a69798947465614132301)] [(6,0x9a4534,0x8898b355b5a199a38353715576745132301),(0x26,0x9a45341202,0x8898b355b5a199a38353715576745132301)] [(0x36,16,16,false,[]),(0x6a,16,16,false,[6])]
    (by decide +kernel) ⟨d1853 lb,trivial⟩

private theorem d1831 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6676bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x6676bab577b177a69798947465614132301 2 [(0x6a,0,0x6a06676bab577b177a69798947465614132301)] [(0x37,0x9a4534,0x8898b355b5a199a38353715576745132301)] [(0x67,0,0,false,[]),(0x7a,20,10,false,[])]
    (by decide +kernel) ⟨d1852 lb,trivial⟩

private theorem d1830 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9a599b055a1aab13398937576745132301 2 [(0x25,0,0x9a25599b055a1aab13398937576745132301),(0x39,0,0x399a599b055a1aab13398937576745132301)] [(0x3a,0x23,0x8898b5b5a199a38353715576745132301)] [(0x35,0,0,false,[3]),(0x59,0,0,false,[])]
    (by decide +kernel) ⟨d1849 lb,d1851 lb,trivial⟩

private theorem d1829 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x39599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x39599b055a1aab13398937576745132301 2 [(0x25,0,0x3925599b055a1aab13398937576745132301),(0x3a,0,0x3a39599b055a1aab13398937576745132301)] [] [(0x35,0,0,false,[3]),(0x5a,0,0,false,[]),(0x9a,16,4,false,[4])]
    (by decide +kernel) ⟨d1847 lb,d1850 lb,trivial⟩

private theorem d1828 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x25599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x25599b055a1aab13398937576745132301 3 [(0x35,0,0x3525599b055a1aab13398937576745132301),(0x39,0,0x3925599b055a1aab13398937576745132301),(0x5a,0,0x5a25599b055a1aab13398937576745132301),(0x9a,0,0x9a25599b055a1aab13398937576745132301)] [] [(0x3a,10,11,true,[10]),(0x59,2,2,false,[])]
    (by decide +kernel) ⟨d1846 lb,d1847 lb,d1848 lb,d1849 lb,trivial⟩

private theorem d1827 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x599b3a055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x599b3a055a1aab13398937576745132301 2 [(0x39,0,0x39599b3a055a1aab13398937576745132301)] [] [(0x25,10,11,true,[10]),(0x35,10,11,true,[10]),(0x5a,16,16,true,[10]),(0x9a,10,11,false,[5])]
    (by decide +kernel) ⟨d1845 lb,trivial⟩

private theorem d1826 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x399b3a055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x399b3a055a1aab13398937576745132301 2 [] [] [(0x23,10,11,true,[10]),(0x34,10,11,true,[10]),(0x35,10,11,true,[10]),(0x36,10,11,true,[10]),(0x38,10,11,true,[10]),(0x59,0,17,true,[10]),(0x5a,16,16,true,[10]),(0x9a,10,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1825 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b9a3a055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x3b9a3a055a1aab13398937576745132301 2 [] [] [(0x34,10,11,true,[9]),(0x35,0,0,false,[3]),(0x36,10,11,true,[9]),(0x38,10,11,true,[9]),(0x39,20,20,false,[]),(0x59,0,17,false,[]),(0x9b,10,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1824 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x557797b3b3a5a8a188915576745132301 :=
  GapBounds.node lb full 0x557797b3b3a5a8a188915576745132301 2 [] [] [(0x57,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1823 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7b5b3435393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x7b5b3435393a5a8a188915576745132301 0 [] [] [(0x47,4,22,false,[]),(0x79,16,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1822 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b4b3435393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x5b4b3435393a5a8a188915576745132301 0 [] [] [(0x48,4,22,true,[7]),(0x79,4,22,false,[4]),(0x7b,4,22,false,[4]),(0x9b,6,26,false,[6])]
    (by decide +kernel) trivial

private theorem d1821 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x35599b3b3a5a8a18893715576745132301 :=
  GapBounds.node lb full 0x35599b3b3a5a8a18893715576745132301 0 [] [] [(0x58,10,10,true,[11]),(0x59,24,24,true,[11]),(0x9b,10,10,false,[8])]
    (by decide +kernel) trivial

private theorem d1820 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x455b355a59383918893715576745132301 :=
  GapBounds.node lb full 0x455b355a59383918893715576745132301 0 [(0x58,0x34261404,0x58055b355a59383918893715576745132301)] [] [(0x5a,8,26,true,[10]),(0x5b,4,4,false,[]),(0x8a,24,24,true,[10]),(0x8b,8,27,true,[11]),(0xab,8,9,true,[11])]
    (by decide +kernel) ⟨d1844 lb,trivial⟩

private theorem d1819 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x55b355a59383918893715576745132301 :=
  GapBounds.node lb full 0x55b355a59383918893715576745132301 2 [(0x58,0,0x58055b355a59383918893715576745132301)] [] [(0x5a,8,26,true,[10]),(0x5b,0,0,false,[]),(0x8a,24,24,true,[10]),(0x8b,8,27,true,[11]),(0xab,8,9,true,[11])]
    (by decide +kernel) ⟨d1844 lb,trivial⟩

private theorem d1818 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9b3aab8a353918893715576745132301 :=
  GapBounds.node lb full 0x9a9b3aab8a353918893715576745132301 0 [] [] [(0x59,11,11,false,[]),(0x5a,10,11,false,[8])]
    (by decide +kernel) trivial

private theorem d1817 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9bab39599b199a583715576745132301 :=
  GapBounds.node lb full 0x9a9bab39599b199a583715576745132301 0 [] [(0x8a,0x4534,0x8b355b5a199a38353715576745132301)] [(0x38,9,9,false,[]),(0x39,9,9,false,[3]),(0x3a,8,8,false,[]),(0x89,24,9,true,[9])]
    (by decide +kernel) trivial

private theorem d1816 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x59388b9b8a3a199a583715576745132301 :=
  GapBounds.node lb full 0x59388b9b8a3a199a583715576745132301 0 [(3,0x786745231301,0x46699b9a344b4a166a393868785614132301),(0x23,0x78674523,0x46699b9a344b4a166a393868785614132301),(0x34,0x786745,0x46699b9a344b4a166a393868785614132301),(0x36,0x786745,0x46699b9a344b4a166a393868785614132301),(0x39,0x786745,0x46699b9a344b4a166a393868785614132301)] [] [(0x89,8,11,false,[8])]
    (by decide +kernel) ⟨d1833 lb,d1833 lb,d1833 lb,d1833 lb,d1833 lb,trivial⟩

private theorem d1815 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3388b9b8a3a199a583715576745132301 :=
  GapBounds.node lb full 0x3388b9b8a3a199a583715576745132301 2 [(0x59,0x786745231301,0x46699b9a344b4a166a393868785614132301)] [] [(0x38,0,0,false,[])]
    (by decide +kernel) ⟨d1833 lb,trivial⟩

private theorem d1814 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5838898b3b3a199a583715576745132301 :=
  GapBounds.node lb full 0x5838898b3b3a199a583715576745132301 0 [] [] [(0x89,8,11,true,[10])]
    (by decide +kernel) trivial

private theorem d1813 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3508898b3b3a199a583715576745132301 :=
  GapBounds.node lb full 0x3508898b3b3a199a583715576745132301 2 [(0x59,0,0x593508898b3b3a199a583715576745132301)] [] [(0x58,0,0,false,[5]),(0x89,0,0,false,[])]
    (by decide +kernel) ⟨d1843 lb,trivial⟩

private theorem d1812 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x898b59353b3a199a583715576745132301 :=
  GapBounds.node lb full 0x898b59353b3a199a583715576745132301 0 [] [] [(5,8,11,true,[10]),(0x25,8,11,true,[10]),(0x45,8,11,true,[10]),(0x56,8,11,true,[10]),(0x58,8,11,true,[10]),(0x9a,8,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1811 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9bab59399b199a383715576745132301 :=
  GapBounds.node lb full 0x9a9bab59399b199a383715576745132301 0 [] [(0x8a,0,0x8b355b5a199a38353715576745132301)] [(0x58,9,9,false,[]),(0x59,9,9,false,[5]),(0x5a,8,8,false,[]),(0x89,24,9,true,[9])]
    (by decide +kernel) trivial

private theorem d1810 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5838898b5b5a199a383715576745132301 :=
  GapBounds.node lb full 0x5838898b5b5a199a383715576745132301 0 [] [] [(0x89,8,11,true,[10])]
    (by decide +kernel) trivial

private theorem d1809 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3508898b5b5a199a383715576745132301 :=
  GapBounds.node lb full 0x3508898b5b5a199a383715576745132301 2 [(0x59,0,0x593508898b5b5a199a383715576745132301)] [] [(0x58,0,0,false,[5]),(0x89,0,0,false,[])]
    (by decide +kernel) ⟨d1842 lb,trivial⟩

private theorem d1808 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x898b59355b5a199a383715576745132301 :=
  GapBounds.node lb full 0x898b59355b5a199a383715576745132301 0 [] [] [(5,8,11,true,[10]),(0x25,8,11,true,[10]),(0x45,8,11,true,[10]),(0x56,8,11,true,[10]),(0x58,8,11,true,[10]),(0x9a,8,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1807 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9b8a3aab391889353715576745132301 :=
  GapBounds.node lb full 0x9a9b8a3aab391889353715576745132301 0 [] [] [(8,8,9,true,[5]),(0x28,8,9,true,[5]),(0x48,8,9,true,[5]),(0x58,8,8,false,[]),(0x59,8,9,false,[8]),(0x5a,8,9,false,[8]),(0x68,8,9,true,[5]),(0x89,8,8,false,[8])]
    (by decide +kernel) trivial

private theorem d1806 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8898b5b5a199a38353715576745132301 :=
  GapBounds.node lb full 0x8898b5b5a199a38353715576745132301 2 [(0x35,0,0x8898b355b5a199a38353715576745132301)] [] [(0x89,0,0,false,[])]
    (by decide +kernel) ⟨d1841 lb,trivial⟩

private theorem d1805 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x898b355b5a199a38353715576745132301 :=
  GapBounds.node lb full 0x898b355b5a199a38353715576745132301 0 [(8,0,0x8898b355b5a199a38353715576745132301),(0x28,0x1202,0x8898b355b5a199a38353715576745132301),(0x48,0x34241202,0x8898b355b5a199a38353715576745132301),(0x58,0x4534241202,0x8898b355b5a199a38353715576745132301),(0x68,0x564534241202,0x8898b355b5a199a38353715576745132301)] [] [(0x59,8,11,false,[5])]
    (by decide +kernel) ⟨d1841 lb,d1841 lb,d1841 lb,d1841 lb,d1841 lb,trivial⟩

private theorem d1804 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b49464b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x6b49464b3b13363a9a3868785614132301 0 [] [] [(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x69,9,9,false,[]),(0x6a,4,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1803 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b04464b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x6b04464b3b13363a9a3868785614132301 2 [] [] [(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x46,0,0,false,[]),(0x6a,4,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1802 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab044b463b13363a9a3868785614132301 :=
  GapBounds.node lb full 0xab044b463b13363a9a3868785614132301 2 [] [] [(0x35,11,11,true,[6]),(0x37,11,11,true,[6]),(0x39,11,11,true,[6]),(0x4a,0,17,true,[6]),(0x6a,11,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1801 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab46494b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0xab46494b3b3a6a16693868785614132301 0 [(0x36,0,0xab46494b363b3a6a16693868785614132301)] [(0x9a,0x7856241202,0x8898b5b5a199a38353715576745132301)] [(0x6a,16,9,false,[])]
    (by decide +kernel) ⟨d1840 lb,trivial⟩

private theorem d1800 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab34494b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0xab34494b3b3a6a16693868785614132301 0 [(0x46,0,0xab46494b363b3a6a16693868785614132301)] [(0x9a,0x785634241202,0x8898b5b5a199a38353715576745132301)] [(0x4a,26,26,false,[])]
    (by decide +kernel) ⟨d1840 lb,trivial⟩

private theorem d1799 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a34494b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x9a34494b3b3a6a16693868785614132301 0 [(0x46,0,0x9a46494b363b3a6a16693868785614132301)] [(0x9b,0x785634241202,0x8898b5b5a199a38353715576745132301)] [(0x49,11,11,false,[])]
    (by decide +kernel) ⟨d1839 lb,trivial⟩

private theorem d1798 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab494b363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0xab494b363b3a6a16693868785614132301 0 [(0x46,0,0xab46494b363b3a6a16693868785614132301)] [(0x9a,0x785634241202,0x8898b5b5a199a38353715576745132301)] [(0x4a,26,26,false,[]),(0x6a,16,16,false,[])]
    (by decide +kernel) ⟨d1840 lb,trivial⟩

private theorem d1797 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a494b363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x9a494b363b3a6a16693868785614132301 0 [(0x46,0,0x9a46494b363b3a6a16693868785614132301)] [(0x9b,0x785634241202,0x8898b5b5a199a38353715576745132301)] [(0x49,26,26,false,[]),(0x69,25,25,false,[])]
    (by decide +kernel) ⟨d1839 lb,trivial⟩

private theorem d1796 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46494b363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x46494b363b3a6a16693868785614132301 0 [(0x9a,0,0x9a46494b363b3a6a16693868785614132301),(0x9b,0x231202,0x9b466b03363a4a4916693868785614132301),(0xab,0,0xab46494b363b3a6a16693868785614132301)] [] []
    (by decide +kernel) ⟨d1839 lb,d1837 lb,d1840 lb,trivial⟩

private theorem d1795 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b4546363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x5b4546363b3a6a16693868785614132301 0 [] [] [(0x59,5,5,false,[5])]
    (by decide +kernel) trivial

private theorem d1794 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a3aab6b4a4916693868785614132301 :=
  GapBounds.node lb full 0x9b9a3aab6b4a4916693868785614132301 0 [] [(0x34,0x785634241202,0x8898b5b5a199a38353715576745132301),(0x36,0x785634241202,0x8898b5b5a199a38353715576745132301),(0x46,0x7856241202,0x8898b5b5a199a38353715576745132301)] [(0x39,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1793 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b343aab6b4a4916693868785614132301 :=
  GapBounds.node lb full 0x9b343aab6b4a4916693868785614132301 0 [(0x46,0x231202,0x9b466b03363a4a4916693868785614132301)] [(0x9a,0x785634241202,0x8898b5b5a199a38353715576745132301)] [(0x49,20,20,false,[]),(0x4a,10,10,false,[])]
    (by decide +kernel) ⟨d1837 lb,trivial⟩

private theorem d1792 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x363aab466b4a4916693868785614132301 :=
  GapBounds.node lb full 0x363aab466b4a4916693868785614132301 0 [(0x9a,0x9a231202,0x33aab466b4a394916693868785614132301),(0x9b,0x231202,0x9b466b03363a4a4916693868785614132301),(0xab,0x231202,0xab466b03363a4a4916693868785614132301)] [] [(0x6a,4,9,false,[])]
    (by decide +kernel) ⟨d1836 lb,d1837 lb,d1838 lb,trivial⟩

private theorem d1791 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x466b03363a4a4916693868785614132301 :=
  GapBounds.node lb full 0x466b03363a4a4916693868785614132301 2 [(0x9a,0x9a,0x46036b363a4a394916693868785614132301),(0x9b,0,0x9b466b03363a4a4916693868785614132301),(0xab,0,0xab466b03363a4a4916693868785614132301)] [] [(0x36,0,0,false,[3]),(0x3b,0,0,false,[]),(0x6b,10,10,false,[])]
    (by decide +kernel) ⟨d1835 lb,d1837 lb,d1838 lb,trivial⟩

private theorem d1790 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x33aab6b4a394916693868785614132301 :=
  GapBounds.node lb full 0x33aab6b4a394916693868785614132301 2 [(0x46,0,0x33aab466b4a394916693868785614132301)] [(0xab,0x9a785634,0x8898b5b5a199a38353715576745132301)] [(0x3a,0,0,false,[])]
    (by decide +kernel) ⟨d1836 lb,trivial⟩

private theorem d1789 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab466b4a394916693868785614132301 :=
  GapBounds.node lb full 0x3aab466b4a394916693868785614132301 0 [(3,0,0x33aab466b4a394916693868785614132301),(0x23,0x1202,0x33aab466b4a394916693868785614132301),(0x35,0x231202,0x33aab466b4a394916693868785614132301),(0x36,0x231202,0x33aab466b4a394916693868785614132301),(0x37,0x231202,0x33aab466b4a394916693868785614132301)] [(0xab,0x9a7868584838,0x898b355b5a199a38353715576745132301)] [(0x6a,4,9,false,[])]
    (by decide +kernel) ⟨d1836 lb,d1836 lb,d1836 lb,d1836 lb,d1836 lb,trivial⟩

private theorem d1788 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x36b363a4a394916693868785614132301 :=
  GapBounds.node lb full 0x36b363a4a394916693868785614132301 2 [(0x46,0,0x46036b363a4a394916693868785614132301)] [(0xab,0x9a785634,0x8898b5b5a199a38353715576745132301)] [(0x3b,0,0,false,[])]
    (by decide +kernel) ⟨d1835 lb,trivial⟩

private theorem d1787 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x44b34463a394916693868785614132301 :=
  GapBounds.node lb full 0x44b34463a394916693868785614132301 2 [(0x46,0,0x46044b34463a394916693868785614132301)] [] [(0x4a,4,26,true,[10]),(0x4b,0,0,false,[]),(0x6a,20,20,true,[10]),(0x6b,4,27,true,[11]),(0xab,0,18,true,[11])]
    (by decide +kernel) ⟨d1834 lb,trivial⟩

private theorem d1786 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4499a9b4b6b166a393868785614132301 :=
  GapBounds.node lb full 0x4499a9b4b6b166a393868785614132301 2 [] [] [(0x36,21,9,true,[10]),(0x49,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1785 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x36699b9a4b4a166a393868785614132301 :=
  GapBounds.node lb full 0x36699b9a4b4a166a393868785614132301 0 [(0x46,0,0x46699b9a344b4a166a393868785614132301)] [] [(0x69,9,9,false,[])]
    (by decide +kernel) ⟨d1833 lb,trivial⟩

private theorem d1784 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x699b9a344b4a166a393868785614132301 :=
  GapBounds.node lb full 0x699b9a344b4a166a393868785614132301 0 [(0x46,0,0x46699b9a344b4a166a393868785614132301)] [] [(6,0,20,true,[11]),(0x26,2,20,true,[11]),(0x49,9,11,false,[4]),(0x56,5,26,true,[11]),(0x67,7,26,true,[11])]
    (by decide +kernel) ⟨d1833 lb,trivial⟩

private theorem d1783 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x676bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x676bab577b177a69798947465614132301 0 [(6,0,0x6676bab577b177a69798947465614132301),(0x26,0x1202,0x6676bab577b177a69798947465614132301),(0x37,0,0x37676bab577b177a69798947465614132301)] [] [(0x6a,5,26,false,[]),(0x7a,20,10,false,[])]
    (by decide +kernel) ⟨d1831 lb,d1831 lb,d1832 lb,trivial⟩

private theorem d1782 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7bab37577b177a39798947465614132301 :=
  GapBounds.node lb full 0x7bab37577b177a39798947465614132301 0 [] [(0x67,0x9a4534,0x8b355b5a199a38353715576745132301)] [(0x37,5,5,false,[]),(0x3a,7,7,false,[3,4]),(0x7a,16,10,false,[])]
    (by decide +kernel) trivial

private theorem d1781 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab37577b177a39798947465614132301 :=
  GapBounds.node lb full 0x6bab37577b177a39798947465614132301 0 [] [(0x67,0x9a4534,0x8b355b5a199a38353715576745132301)] [(0x36,20,5,false,[]),(0x3a,20,20,false,[3]),(0x6a,20,20,false,[]),(0x7a,4,21,true,[10])]
    (by decide +kernel) trivial

private theorem d1780 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab6737577b177a39798947465614132301 :=
  GapBounds.node lb full 0xab6737577b177a39798947465614132301 0 [] [(0x6b,0x9a4534,0x8b355b5a199a38353715576745132301)] [(0x36,20,20,false,[]),(0x3a,20,20,false,[3]),(0x6a,4,21,true,[10])]
    (by decide +kernel) trivial

private theorem d1779 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x455b343a3b7b177a397989674514132301 :=
  GapBounds.node lb full 0x455b343a3b7b177a397989674514132301 0 [] [] [(0x5a,20,6,false,[6])]
    (by decide +kernel) trivial

private theorem d1778 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x262b166b686a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x262b166b686a4b04488a9a784656341201 2 [] [] [(0x28,0,0,true,[8]),(0x68,0,11,false,[4])]
    (by decide +kernel) trivial

private theorem d1777 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x399b3a5a1aab13398937576745132301 :=
  GapBounds.node lb full 0x399b3a5a1aab13398937576745132301 0 [(5,0,0x399b3a055a1aab13398937576745132301),(0x25,0x1202,0x399b3a055a1aab13398937576745132301)] [(0x58,0x9a8a35,0x585b3aab355918893715576745132301)] [(3,10,11,true,[10]),(0x23,10,11,true,[10]),(0x34,10,11,true,[10]),(0x35,10,11,true,[10]),(0x36,10,11,true,[10]),(0x38,10,11,true,[10]),(0x59,16,16,false,[]),(0x9a,10,11,false,[3])]
    (by decide +kernel) ⟨d1826 lb,d1826 lb,trivial⟩

private theorem d1776 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a3a5a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9b9a3a5a1aab13398937576745132301 0 [] [(5,0x231301,0x8b355b5a199a38353715576745132301),(0x25,0x23,0x8b355b5a199a38353715576745132301),(0x58,0x4534,0x8b355b5a199a38353715576745132301)] [(0x35,10,10,false,[]),(0x39,10,11,false,[3]),(0x59,10,10,false,[5])]
    (by decide +kernel) trivial

private theorem d1775 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b9a3a5a1aab13398937576745132301 :=
  GapBounds.node lb full 0x3b9a3a5a1aab13398937576745132301 0 [(5,0,0x3b9a3a055a1aab13398937576745132301),(0x25,0x1202,0x3b9a3a055a1aab13398937576745132301),(0x58,0x251202,0x3b9a3a055a1aab13398937576745132301)] [] [(0x34,10,11,true,[9]),(0x35,10,11,true,[9]),(0x36,10,11,true,[9]),(0x38,10,11,true,[9]),(0x39,20,20,false,[]),(0x59,16,16,false,[]),(0x9b,10,11,false,[3])]
    (by decide +kernel) ⟨d1825 lb,d1825 lb,d1825 lb,trivial⟩

private theorem d1774 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9a9b055a1aab13398937576745132301 2 [] [(0x3a,0x231301,0x8b355b5a199a38353715576745132301)] [(0x35,0,1,false,[3]),(0x39,10,11,false,[3]),(0x59,18,10,false,[5]),(0x5a,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1773 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x599b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x599b055a1aab13398937576745132301 2 [(0x25,0,0x25599b055a1aab13398937576745132301),(0x39,0,0x39599b055a1aab13398937576745132301),(0x3a,0,0x599b3a055a1aab13398937576745132301),(0x9a,0,0x9a599b055a1aab13398937576745132301)] [] [(0x35,0,0,false,[3]),(0x5a,0,0,false,[])]
    (by decide +kernel) ⟨d1828 lb,d1829 lb,d1827 lb,d1830 lb,trivial⟩

private theorem d1772 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x399b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x399b055a1aab13398937576745132301 2 [] [] [(0x35,0,0,false,[3]),(0x3a,10,11,false,[3]),(0x59,18,18,false,[]),(0x5a,0,0,false,[]),(0x9a,4,5,false,[4])]
    (by decide +kernel) trivial

private theorem d1771 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3a055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9b3a055a1aab13398937576745132301 2 [(0x39,0,0x399b3a055a1aab13398937576745132301),(0x59,0,0x599b3a055a1aab13398937576745132301)] [(0x9a,0x231301,0x8b355b5a199a38353715576745132301)] [(0x35,0,1,false,[3]),(0x5a,16,16,true,[10])]
    (by decide +kernel) ⟨d1826 lb,d1827 lb,trivial⟩

private theorem d1770 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a3a055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9a3a055a1aab13398937576745132301 2 [(0x3b,0,0x3b9a3a055a1aab13398937576745132301)] [(0x9b,0x231301,0x8b355b5a199a38353715576745132301)] [(0x35,0,1,false,[3]),(0x39,20,20,false,[]),(0x59,0,17,false,[]),(0x5b,0,1,false,[])]
    (by decide +kernel) ⟨d1825 lb,trivial⟩

private theorem d1769 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x573435393b199bab8915576745132301 :=
  GapBounds.node lb full 0x573435393b199bab8915576745132301 0 [] [(0x59,0x9a,0x8b355b5a199a38353715576745132301)] [(0x45,22,22,false,[]),(0x49,4,4,false,[])]
    (by decide +kernel) trivial

private theorem d1768 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x57797b3b3a5a8a188915576745132301 :=
  GapBounds.node lb full 0x57797b3b3a5a8a188915576745132301 0 [(5,0,0x557797b3b3a5a8a188915576745132301),(0x25,0x1202,0x557797b3b3a5a8a188915576745132301),(0x35,0x231202,0x557797b3b3a5a8a188915576745132301)] [] [(0x45,4,22,true,[9]),(0x56,20,6,true,[9]),(0x58,20,10,true,[9])]
    (by decide +kernel) ⟨d1824 lb,d1824 lb,d1824 lb,trivial⟩

private theorem d1767 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x343b5b393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x343b5b393a5a8a188915576745132301 0 [] [] [(0x58,16,11,true,[9]),(0x79,16,11,false,[5]),(0x7b,8,27,false,[8]),(0x9b,16,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1766 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7b5b35393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x7b5b35393a5a8a188915576745132301 0 [(0x34,0,0x7b5b3435393a5a8a188915576745132301),(0x36,0x46,0x7b5b3435393a5a8a188915576745132301)] [] [(0x37,20,20,false,[]),(0x79,16,11,false,[5])]
    (by decide +kernel) ⟨d1823 lb,d1823 lb,trivial⟩

private theorem d1765 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x793435393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x793435393a5a8a188915576745132301 0 [] [] [(0x45,4,4,false,[]),(0x47,4,22,false,[]),(0x4b,4,22,false,[4]),(0x57,24,24,true,[7]),(0x5b,16,11,false,[5]),(0x7b,4,22,true,[11])]
    (by decide +kernel) trivial

private theorem d1764 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3435393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x5b3435393a5a8a188915576745132301 0 [(0x7b,0,0x7b5b3435393a5a8a188915576745132301)] [] [(0x4b,4,4,false,[]),(0x79,16,11,false,[5]),(0x9b,16,11,false,[5])]
    (by decide +kernel) ⟨d1823 lb,trivial⟩

private theorem d1763 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b3435393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x4b3435393a5a8a188915576745132301 0 [(0x5b,0,0x5b4b3435393a5a8a188915576745132301)] [] [(0x48,4,22,true,[7]),(0x79,4,22,false,[4]),(0x9b,16,11,false,[4])]
    (by decide +kernel) ⟨d1822 lb,trivial⟩

private theorem d1762 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab3b5b155a59893715576745132301 :=
  GapBounds.node lb full 0x3aab3b5b155a59893715576745132301 0 [] [(0x38,0x8a,0x585b3aab355918893715576745132301)] [(5,24,10,true,[9]),(0x25,24,10,true,[9]),(0x35,24,10,true,[9]),(0x45,24,10,true,[9]),(0x56,24,10,true,[9]),(0x58,24,10,true,[9]),(0x9a,24,10,false,[5])]
    (by decide +kernel) trivial

private theorem d1761 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x599b3b3a5a8a18893715576745132301 :=
  GapBounds.node lb full 0x599b3b3a5a8a18893715576745132301 0 [(0x35,0,0x35599b3b3a5a8a18893715576745132301)] [] [(5,0,18,true,[11]),(0x25,16,2,true,[11]),(0x38,10,10,true,[11]),(0x45,4,22,true,[11]),(0x56,20,6,true,[11]),(0x58,10,10,true,[11]),(0x9b,10,10,false,[8])]
    (by decide +kernel) ⟨d1821 lb,trivial⟩

private theorem d1760 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x35585bab355918893715576745132301 :=
  GapBounds.node lb full 0x35585bab355918893715576745132301 0 [] [] [(0x58,8,9,false,[]),(0x5a,10,11,true,[9]),(0x89,10,11,false,[10])]
    (by decide +kernel) trivial

private theorem d1759 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5585bab355918893715576745132301 :=
  GapBounds.node lb full 0x5585bab355918893715576745132301 2 [] [] [(0x35,0,0,false,[3]),(0x38,8,9,false,[3]),(0x3a,10,11,true,[9]),(0x58,0,0,false,[]),(0x89,10,11,false,[10])]
    (by decide +kernel) trivial

private theorem d1758 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585b3aab355918893715576745132301 :=
  GapBounds.node lb full 0x585b3aab355918893715576745132301 0 [(0x8a,0x9a,0x898b59355b5a199a383715576745132301)] [] [(5,10,11,true,[9]),(0x25,10,11,true,[9]),(0x45,10,11,true,[9]),(0x56,10,11,true,[9]),(0x5a,10,11,true,[9]),(0x89,10,11,false,[5])]
    (by decide +kernel) ⟨d1808 lb,trivial⟩

private theorem d1757 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x55b5a8a593918893715576745132301 :=
  GapBounds.node lb full 0x55b5a8a593918893715576745132301 2 [] [(0x3b,0x9a4535231301,0x5b5a388a391889353715576745132301)] [(0x35,0,0,false,[3]),(0x5b,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1756 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b355a8a593918893715576745132301 :=
  GapBounds.node lb full 0x5b355a8a593918893715576745132301 0 [] [(3,0x9a231301,0x5b5a388a391889353715576745132301),(0x23,0x9a23,0x5b5a388a391889353715576745132301),(0x34,0x9a,0x5b5a388a391889353715576745132301),(0x35,0x9a,0x5b5a388a391889353715576745132301),(0x36,0x9a,0x5b5a388a391889353715576745132301),(0x38,0x9a,0x5b5a388a391889353715576745132301),(0x58,0x9b8a35,0x585b3aab391889353715576745132301)] [(0xab,8,27,false,[3,8])]
    (by decide +kernel) trivial

private theorem d1755 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab8b5a593918893715576745132301 :=
  GapBounds.node lb full 0x3aab8b5a593918893715576745132301 0 [] [] [(3,8,9,true,[11]),(0x23,8,9,true,[11]),(0x34,8,9,true,[11]),(0x35,8,9,true,[11]),(0x36,8,9,true,[11]),(0x38,8,9,true,[11]),(0x58,8,26,true,[11]),(0xab,8,9,false,[3])]
    (by decide +kernel) trivial

private theorem d1754 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355aab8b3a3918893715576745132301 :=
  GapBounds.node lb full 0x355aab8b3a3918893715576745132301 0 [(0x9a,0x9a786745231202,0x33aab6b4a394916693868785614132301)] [] [(0x58,8,26,true,[11]),(0x5a,10,10,false,[]),(0x9b,8,26,false,[8]),(0xab,8,26,false,[8])]
    (by decide +kernel) ⟨d1790 lb,trivial⟩

private theorem d1753 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5585bab383918893715576745132301 :=
  GapBounds.node lb full 0x5585bab383918893715576745132301 2 [] [] [(0x35,0,0,false,[3]),(0x3a,8,9,true,[11]),(0x58,0,0,false,[]),(0x89,10,11,false,[10]),(0x8b,8,9,false,[3]),(0x9b,8,9,false,[3])]
    (by decide +kernel) trivial

private theorem d1752 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a5a3aab383918893715576745132301 :=
  GapBounds.node lb full 0x9a5a3aab383918893715576745132301 0 [] [] [(0x58,10,10,false,[]),(0x59,24,24,false,[]),(0x5b,10,10,false,[5]),(0x89,24,24,true,[9]),(0x8b,8,26,true,[11]),(0x9b,8,9,true,[11])]
    (by decide +kernel) trivial

private theorem d1751 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b355a59383918893715576745132301 :=
  GapBounds.node lb full 0x5b355a59383918893715576745132301 0 [(5,0,0x55b355a59383918893715576745132301),(0x25,0x1202,0x55b355a59383918893715576745132301),(0x45,0,0x455b355a59383918893715576745132301),(0x56,0x45,0x455b355a59383918893715576745132301)] [] [(0x8a,24,24,true,[10]),(0x8b,8,27,true,[11]),(0xab,8,9,true,[11])]
    (by decide +kernel) ⟨d1819 lb,d1819 lb,d1820 lb,d1820 lb,trivial⟩

private theorem d1750 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x35585bab353918893715576745132301 :=
  GapBounds.node lb full 0x35585bab353918893715576745132301 0 [] [] [(0x58,8,9,false,[]),(0x5a,10,11,true,[9]),(0x89,10,11,false,[10])]
    (by decide +kernel) trivial

private theorem d1749 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5585bab353918893715576745132301 :=
  GapBounds.node lb full 0x5585bab353918893715576745132301 2 [] [] [(0x35,0,0,false,[3]),(0x38,8,9,false,[3]),(0x3a,10,11,true,[9]),(0x58,0,0,false,[]),(0x89,10,11,false,[10])]
    (by decide +kernel) trivial

private theorem d1748 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585b3aab353918893715576745132301 :=
  GapBounds.node lb full 0x585b3aab353918893715576745132301 0 [(0x8a,0x9a,0x898b59353b3a199a583715576745132301)] [] [(5,10,11,true,[9]),(0x25,10,11,true,[9]),(0x45,10,11,true,[9]),(0x56,10,11,true,[9]),(0x5a,10,11,true,[9]),(0x89,10,11,false,[5])]
    (by decide +kernel) ⟨d1812 lb,trivial⟩

private theorem d1747 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3aab8a353918893715576745132301 :=
  GapBounds.node lb full 0x9b3aab8a353918893715576745132301 0 [(0x9a,0,0x9a9b3aab8a353918893715576745132301)] [] [(0x59,10,11,false,[8]),(0x5a,11,11,false,[])]
    (by decide +kernel) ⟨d1818 lb,trivial⟩

private theorem d1746 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab388a353918893715576745132301 :=
  GapBounds.node lb full 0x9bab388a353918893715576745132301 0 [] [] [(0x58,8,8,false,[]),(0x59,10,11,false,[10]),(0x89,26,26,false,[])]
    (by decide +kernel) trivial

private theorem d1745 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab3b9a599b199a583715576745132301 :=
  GapBounds.node lb full 0xab3b9a599b199a583715576745132301 0 [] [] [(0x38,24,9,true,[8]),(0x39,9,9,false,[3]),(0x3a,25,25,false,[]),(0x89,9,9,false,[]),(0x8a,25,25,true,[10]),(0x9a,8,8,false,[])]
    (by decide +kernel) trivial

private theorem d1744 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab39599b199a583715576745132301 :=
  GapBounds.node lb full 0x9bab39599b199a583715576745132301 0 [(0x9a,0,0x9a9bab39599b199a583715576745132301)] [(0x89,0x9a4534,0x8b355b5a199a38353715576745132301)] [(0x38,9,9,false,[]),(0x39,8,8,false,[]),(0x3a,9,9,false,[3]),(0x8a,24,9,true,[10])]
    (by decide +kernel) ⟨d1817 lb,trivial⟩

private theorem d1743 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x388b9b8a3a199a583715576745132301 :=
  GapBounds.node lb full 0x388b9b8a3a199a583715576745132301 0 [(3,0,0x3388b9b8a3a199a583715576745132301),(0x23,0x1202,0x3388b9b8a3a199a583715576745132301),(0x34,0x231202,0x3388b9b8a3a199a583715576745132301),(0x35,0x231202,0x3388b9b8a3a199a583715576745132301),(0x36,0x231202,0x3388b9b8a3a199a583715576745132301),(0x39,0x231202,0x3388b9b8a3a199a583715576745132301),(0x59,0,0x59388b9b8a3a199a583715576745132301)] [] []
    (by decide +kernel) ⟨d1815 lb,d1815 lb,d1815 lb,d1815 lb,d1815 lb,d1815 lb,d1816 lb,trivial⟩

private theorem d1742 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x38898b3b3a199a583715576745132301 :=
  GapBounds.node lb full 0x38898b3b3a199a583715576745132301 0 [(0x58,0,0x5838898b3b3a199a583715576745132301)] [] [(0x89,11,11,false,[])]
    (by decide +kernel) ⟨d1814 lb,trivial⟩

private theorem d1741 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8898b3b3a199a583715576745132301 :=
  GapBounds.node lb full 0x8898b3b3a199a583715576745132301 2 [(0x35,0,0x3508898b3b3a199a583715576745132301)] [] [(0x89,0,0,false,[])]
    (by decide +kernel) ⟨d1813 lb,trivial⟩

private theorem d1740 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x588b353b3a199a583715576745132301 :=
  GapBounds.node lb full 0x588b353b3a199a583715576745132301 0 [(0x89,0x58,0x898b59353b3a199a583715576745132301)] [] [(0x59,8,11,true,[10]),(0x8a,8,11,false,[5])]
    (by decide +kernel) ⟨d1812 lb,trivial⟩

private theorem d1739 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b59353b3a199a583715576745132301 :=
  GapBounds.node lb full 0x9b59353b3a199a583715576745132301 0 [] [] [(5,8,11,true,[10]),(0x25,8,11,true,[10]),(0x45,8,11,true,[10]),(0x56,8,11,true,[10]),(0x58,8,8,false,[5]),(0x59,8,8,false,[]),(0x89,24,9,true,[9]),(0x8a,8,11,false,[5]),(0x8b,9,27,false,[5]),(0xab,8,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1738 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b59353b3a199a583715576745132301 :=
  GapBounds.node lb full 0x8b59353b3a199a583715576745132301 0 [(0x89,0,0x898b59353b3a199a583715576745132301)] [] [(5,8,11,true,[10]),(0x25,8,11,true,[10]),(0x45,8,11,true,[10]),(0x56,8,11,true,[10]),(0x58,8,11,true,[10])]
    (by decide +kernel) ⟨d1812 lb,trivial⟩

private theorem d1737 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x388b8a393a199a583715576745132301 :=
  GapBounds.node lb full 0x388b8a393a199a583715576745132301 0 [] [] [(0x89,11,11,false,[]),(0x8b,9,9,false,[]),(0x9b,25,25,true,[11])]
    (by decide +kernel) trivial

private theorem d1736 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab5b35393a199a583715576745132301 :=
  GapBounds.node lb full 0xab5b35393a199a583715576745132301 0 [] [] [(0x89,25,25,true,[9]),(0x8a,24,9,true,[10]),(0x9a,8,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1735 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab5b9a399b199a383715576745132301 :=
  GapBounds.node lb full 0xab5b9a399b199a383715576745132301 0 [] [] [(0x58,24,9,true,[8]),(0x59,9,9,false,[5]),(0x5a,25,25,false,[]),(0x89,9,9,false,[]),(0x8a,25,25,true,[10]),(0x9a,8,8,false,[])]
    (by decide +kernel) trivial

private theorem d1734 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab59399b199a383715576745132301 :=
  GapBounds.node lb full 0x9bab59399b199a383715576745132301 0 [(0x9a,0,0x9a9bab59399b199a383715576745132301)] [(0x89,0x9a,0x8b355b5a199a38353715576745132301)] [(0x58,9,9,false,[]),(0x59,8,8,false,[]),(0x5a,9,9,false,[5]),(0x8a,24,9,true,[10])]
    (by decide +kernel) ⟨d1811 lb,trivial⟩

private theorem d1733 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab8959399b199a383715576745132301 :=
  GapBounds.node lb full 0xab8959399b199a383715576745132301 0 [] [(0x8b,0x9a,0x8b355b5a199a38353715576745132301)] [(0x58,9,9,false,[]),(0x5a,9,9,false,[5]),(0x8a,24,9,true,[10])]
    (by decide +kernel) trivial

private theorem d1732 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x35585b9b8a199a383715576745132301 :=
  GapBounds.node lb full 0x35585b9b8a199a383715576745132301 0 [] [] [(0x58,8,8,false,[]),(0x59,11,11,true,[10]),(0x8a,11,11,false,[9]),(0xab,11,11,false,[9])]
    (by decide +kernel) trivial

private theorem d1731 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x38898b5b5a199a383715576745132301 :=
  GapBounds.node lb full 0x38898b5b5a199a383715576745132301 0 [(0x58,0,0x5838898b5b5a199a383715576745132301)] [] [(0x89,8,8,false,[])]
    (by decide +kernel) ⟨d1810 lb,trivial⟩

private theorem d1730 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8898b5b5a199a383715576745132301 :=
  GapBounds.node lb full 0x8898b5b5a199a383715576745132301 2 [(0x35,0,0x3508898b5b5a199a383715576745132301)] [] [(0x89,0,0,false,[])]
    (by decide +kernel) ⟨d1809 lb,trivial⟩

private theorem d1729 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x588b355b5a199a383715576745132301 :=
  GapBounds.node lb full 0x588b355b5a199a383715576745132301 0 [(0x89,0x58,0x898b59355b5a199a383715576745132301)] [] [(0x59,8,11,true,[10]),(0x8a,8,11,false,[5])]
    (by decide +kernel) ⟨d1808 lb,trivial⟩

private theorem d1728 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b59355b5a199a383715576745132301 :=
  GapBounds.node lb full 0x8b59355b5a199a383715576745132301 0 [(0x89,0,0x898b59355b5a199a383715576745132301)] [] [(5,8,11,true,[10]),(0x25,8,11,true,[10]),(0x45,8,11,true,[10]),(0x56,8,11,true,[10]),(0x58,8,11,true,[10])]
    (by decide +kernel) ⟨d1808 lb,trivial⟩

private theorem d1727 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x88a8b1aab8959383715576745132301 :=
  GapBounds.node lb full 0x88a8b1aab8959383715576745132301 2 [] [] [(0x8a,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1726 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab8a3aab391889353715576745132301 :=
  GapBounds.node lb full 0xab8a3aab391889353715576745132301 0 [] [] [(8,8,9,true,[5]),(0x28,8,9,true,[5]),(0x48,8,9,true,[5]),(0x58,8,8,false,[]),(0x59,8,9,false,[8]),(0x5a,8,9,false,[8]),(0x5b,8,9,false,[8]),(0x68,8,9,true,[5]),(0x8a,8,8,false,[8]),(0x9b,8,26,false,[8])]
    (by decide +kernel) trivial

private theorem d1725 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b8a3aab391889353715576745132301 :=
  GapBounds.node lb full 0x9b8a3aab391889353715576745132301 0 [(0x9a,0,0x9a9b8a3aab391889353715576745132301)] [] [(8,8,9,true,[5]),(0x28,8,9,true,[5]),(0x48,8,9,true,[5]),(0x58,8,8,false,[]),(0x59,8,9,false,[8]),(0x5a,8,9,false,[8]),(0x68,8,9,true,[5]),(0x89,8,8,false,[8])]
    (by decide +kernel) ⟨d1807 lb,trivial⟩

private theorem d1724 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585b3aab391889353715576745132301 :=
  GapBounds.node lb full 0x585b3aab391889353715576745132301 0 [] [] [(5,10,11,true,[9]),(0x25,10,11,true,[9]),(0x45,10,11,true,[9]),(0x56,10,11,true,[9]),(0x5a,10,11,true,[9]),(0x89,10,11,false,[5]),(0x8a,8,9,false,[])]
    (by decide +kernel) trivial

private theorem d1723 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355b5a8a391889353715576745132301 :=
  GapBounds.node lb full 0x355b5a8a391889353715576745132301 0 [] [] [(0x58,10,11,true,[9]),(0x5b,8,9,false,[]),(0x9b,10,11,false,[8])]
    (by decide +kernel) trivial

private theorem d1722 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b5a388a391889353715576745132301 :=
  GapBounds.node lb full 0x5b5a388a391889353715576745132301 0 [] [] [(0x58,10,11,true,[9]),(0x8b,8,9,false,[]),(0x9b,10,11,false,[5])]
    (by decide +kernel) trivial

private theorem d1721 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3aab9b199a38353715576745132301 :=
  GapBounds.node lb full 0x5b3aab9b199a38353715576745132301 0 [] [] [(0x58,9,9,true,[8]),(0x5a,25,25,true,[10]),(0x8a,9,10,false,[])]
    (by decide +kernel) trivial

private theorem d1720 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab399b199a38353715576745132301 :=
  GapBounds.node lb full 0x5bab399b199a38353715576745132301 0 [] [] [(0x58,9,9,true,[8]),(0x59,8,25,true,[9]),(0x5a,25,25,true,[10]),(0x89,9,9,false,[]),(0x8a,24,9,true,[10]),(0x9a,9,9,false,[9])]
    (by decide +kernel) trivial

private theorem d1719 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x898b5b5a199a38353715576745132301 :=
  GapBounds.node lb full 0x898b5b5a199a38353715576745132301 0 [(8,0,0x8898b5b5a199a38353715576745132301),(0x28,0x1202,0x8898b5b5a199a38353715576745132301),(0x35,0,0x898b355b5a199a38353715576745132301),(0x38,0x68564634241202,0x8898b5b5a199a38353715576745132301),(0x48,0x241202,0x8898b5b5a199a38353715576745132301),(0x58,0x685646241202,0x8898b5b5a199a38353715576745132301),(0x68,0x46241202,0x8898b5b5a199a38353715576745132301)] [] []
    (by decide +kernel) ⟨d1806 lb,d1806 lb,d1805 lb,d1806 lb,d1806 lb,d1806 lb,d1806 lb,trivial⟩

private theorem d1718 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b355b5a199a38353715576745132301 :=
  GapBounds.node lb full 0x8b355b5a199a38353715576745132301 0 [(0x89,0,0x898b355b5a199a38353715576745132301)] [] [(0x58,8,11,false,[5]),(0x59,8,9,false,[5])]
    (by decide +kernel) ⟨d1805 lb,trivial⟩

private theorem d1717 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x335373b177bab597989671545132301 :=
  GapBounds.node lb full 0x335373b177bab597989671545132301 2 [] [(0x57,0x9a231301,0x8b355b5a199a38353715576745132301)] [(0x35,0,0,false,[]),(0x37,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1716 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x337355b177bab397989671545132301 :=
  GapBounds.node lb full 0x337355b177bab397989671545132301 2 [] [(0x57,0x9a231301,0x8b355b5a199a38353715576745132301)] [(0x35,0,0,false,[]),(0x37,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1715 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3355b37177bab397989671545132301 :=
  GapBounds.node lb full 0x3355b37177bab397989671545132301 2 [] [(0x57,0x9a231301,0x8b355b5a199a38353715576745132301)] [(0x35,0,0,false,[]),(0x37,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1714 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b355713373bab397989671545132301 :=
  GapBounds.node lb full 0x5b355713373bab397989671545132301 0 [] [(3,0x9a231301,0x8b355b5a199a38353715576745132301),(0x23,0x9a23,0x8b355b5a199a38353715576745132301),(0x34,0x9a,0x8b355b5a199a38353715576745132301),(0x36,0x9a,0x8b355b5a199a38353715576745132301),(0x38,0x9a,0x8b355b5a199a38353715576745132301),(0x3a,0x9a,0x8b355b5a199a38353715576745132301)] []
    (by decide +kernel) trivial

private theorem d1713 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8bab466b4a3949166968785614132301 :=
  GapBounds.node lb full 0x8bab466b4a3949166968785614132301 0 [] [(0x38,0x9a7834,0x8b355b5a199a38353715576745132301)] [(0x36,16,16,false,[]),(0x3a,16,10,false,[]),(0x68,21,21,false,[]),(0x6a,4,9,false,[6]),(0x8a,21,21,false,[])]
    (by decide +kernel) trivial

private theorem d1712 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab466b4a3949166968785614132301 :=
  GapBounds.node lb full 0x3bab466b4a3949166968785614132301 0 [] [(0x38,0x9a7834,0x8b355b5a199a38353715576745132301)] [(0x36,16,16,false,[]),(0x3a,16,10,false,[]),(0x6a,4,9,false,[6])]
    (by decide +kernel) trivial

private theorem d1711 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4946344b133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x4946344b133b3a9a3868785614132301 0 [] [] [(0x35,5,6,true,[11]),(0x37,7,8,true,[11]),(0x39,4,11,true,[10]),(0x69,9,9,false,[]),(0x6a,4,11,false,[3]),(0x6b,5,6,false,[5]),(0xab,5,6,false,[5])]
    (by decide +kernel) trivial

private theorem d1710 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x446344b133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x446344b133b3a9a3868785614132301 2 [] [] [(0x34,0,0,false,[3]),(0x35,5,6,true,[11]),(0x37,7,8,true,[11]),(0x39,4,11,true,[10]),(0x46,0,0,false,[]),(0x6a,4,11,false,[3]),(0x6b,5,6,false,[5]),(0xab,5,6,false,[5])]
    (by decide +kernel) trivial

private theorem d1709 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x49464b36133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x49464b36133b3a9a3868785614132301 0 [] [] [(3,4,11,true,[10]),(0x23,4,11,true,[10]),(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x69,9,9,false,[]),(0x6a,4,11,false,[3]),(0x6b,5,6,false,[3,5]),(0xab,5,6,false,[3,5])]
    (by decide +kernel) trivial

private theorem d1708 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x49466b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x49466b3b13363a9a3868785614132301 0 [(0x6b,0,0x6b49464b3b13363a9a3868785614132301)] [] [(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x6a,4,11,false,[3]),(0xab,4,11,false,[3])]
    (by decide +kernel) ⟨d1804 lb,trivial⟩

private theorem d1707 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b464b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x6b464b3b13363a9a3868785614132301 0 [(4,0,0x6b04464b3b13363a9a3868785614132301),(0x24,0x1202,0x6b04464b3b13363a9a3868785614132301),(0x49,0,0x6b49464b3b13363a9a3868785614132301)] [] [(0x34,4,11,true,[10]),(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x6a,4,11,false,[3])]
    (by decide +kernel) ⟨d1803 lb,d1803 lb,d1804 lb,trivial⟩

private theorem d1706 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x49464b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x49464b3b13363a9a3868785614132301 0 [(0x6b,0,0x6b49464b3b13363a9a3868785614132301)] [] [(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x69,9,9,false,[]),(0x6a,4,11,false,[3]),(0xab,4,11,false,[3])]
    (by decide +kernel) ⟨d1804 lb,trivial⟩

private theorem d1705 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4464b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x4464b3b13363a9a3868785614132301 2 [(0x6b,0,0x6b04464b3b13363a9a3868785614132301)] [] [(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x46,0,0,false,[]),(0x6a,4,11,false,[3]),(0xab,4,11,false,[3])]
    (by decide +kernel) ⟨d1803 lb,trivial⟩

private theorem d1704 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab4b463b13363a9a3868785614132301 :=
  GapBounds.node lb full 0xab4b463b13363a9a3868785614132301 0 [(4,0,0xab044b463b13363a9a3868785614132301),(0x24,0x1202,0xab044b463b13363a9a3868785614132301),(0x49,0x241202,0xab044b463b13363a9a3868785614132301)] [] [(0x34,11,11,true,[6]),(0x35,11,11,true,[6]),(0x37,11,11,true,[6]),(0x39,11,11,true,[6]),(0x4a,16,16,false,[]),(0x6a,11,11,false,[3])]
    (by decide +kernel) ⟨d1802 lb,d1802 lb,d1802 lb,trivial⟩

private theorem d1703 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x494b463b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x494b463b13363a9a3868785614132301 0 [(0xab,0x241202,0xab044b463b13363a9a3868785614132301)] [] [(0x35,11,11,true,[6]),(0x37,11,11,true,[6]),(0x39,11,11,true,[6]),(0x6a,11,11,false,[3]),(0x6b,11,11,false,[3])]
    (by decide +kernel) ⟨d1802 lb,trivial⟩

private theorem d1702 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x44b463b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x44b463b13363a9a3868785614132301 2 [(0xab,0,0xab044b463b13363a9a3868785614132301)] [] [(0x35,11,11,true,[6]),(0x37,11,11,true,[6]),(0x39,11,11,true,[6]),(0x6a,11,11,false,[3]),(0x6b,11,11,false,[3])]
    (by decide +kernel) ⟨d1802 lb,trivial⟩

private theorem d1701 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab4b393b13363a9a3868785614132301 :=
  GapBounds.node lb full 0xab4b393b13363a9a3868785614132301 0 [] [] [(0x46,4,11,false,[]),(0x49,4,21,false,[4]),(0x4a,25,25,false,[]),(0x69,20,9,false,[6]),(0x6a,21,21,true,[10]),(0x9a,21,9,false,[])]
    (by decide +kernel) trivial

private theorem d1700 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b4b393b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x6b4b393b13363a9a3868785614132301 0 [] [] [(0x46,4,11,true,[10]),(0x49,4,21,false,[4]),(0x69,20,9,false,[6])]
    (by decide +kernel) trivial

private theorem d1699 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab4b353b13363a9a3868785614132301 :=
  GapBounds.node lb full 0xab4b353b13363a9a3868785614132301 0 [] [] [(0x45,20,5,false,[]),(0x46,4,11,false,[]),(0x4a,25,25,false,[]),(0x56,20,5,false,[5]),(0x5a,5,23,false,[]),(0x6a,21,21,true,[10])]
    (by decide +kernel) trivial

private theorem d1698 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b4b353b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x6b4b353b13363a9a3868785614132301 0 [] [] [(0x45,20,5,false,[]),(0x46,4,11,true,[10]),(0x56,20,5,false,[5])]
    (by decide +kernel) trivial

private theorem d1697 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x694946363bab16693868785614132301 :=
  GapBounds.node lb full 0x694946363bab16693868785614132301 0 [] [(0x4a,0x9b78684535,0x585b3aab353918893715576745132301)] [(3,4,9,true,[11]),(0x23,4,9,true,[11]),(0x34,4,9,true,[11]),(0x35,4,9,true,[11]),(0x37,4,9,true,[11]),(0x3a,4,9,true,[11]),(0x6b,4,9,false,[3])]
    (by decide +kernel) trivial

private theorem d1696 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4a4946363bab16693868785614132301 :=
  GapBounds.node lb full 0x4a4946363bab16693868785614132301 0 [] [(0x69,0x9b78684535,0x585b3aab353918893715576745132301)] [(3,4,9,true,[11]),(0x23,4,9,true,[11]),(0x35,4,9,true,[11]),(0x37,4,9,true,[11]),(0x3a,4,9,true,[11]),(0x6b,4,9,false,[3]),(0x9b,4,9,false,[3])]
    (by decide +kernel) trivial

private theorem d1695 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab494b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0xab494b3b3a6a16693868785614132301 0 [(0x34,0,0xab34494b3b3a6a16693868785614132301),(0x36,0,0xab494b363b3a6a16693868785614132301),(0x46,0,0xab46494b3b3a6a16693868785614132301),(0x9a,0,0x9b9a3aab6b4a4916693868785614132301)] [] [(0x4a,26,26,false,[])]
    (by decide +kernel) ⟨d1800 lb,d1798 lb,d1801 lb,d1794 lb,trivial⟩

private theorem d1694 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a494b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x9a494b3b3a6a16693868785614132301 0 [(0x34,0,0x9a34494b3b3a6a16693868785614132301),(0x36,0,0x9a494b363b3a6a16693868785614132301),(0x46,0x34,0x9a494b363b3a6a16693868785614132301),(0x9b,0,0x9b9a3aab6b4a4916693868785614132301)] [] [(0x49,26,26,false,[])]
    (by decide +kernel) ⟨d1799 lb,d1797 lb,d1797 lb,d1794 lb,trivial⟩

private theorem d1693 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46494b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x46494b3b3a6a16693868785614132301 0 [(0x36,0,0x46494b363b3a6a16693868785614132301),(0x9a,0x34,0x9a494b363b3a6a16693868785614132301),(0xab,0,0xab46494b3b3a6a16693868785614132301)] [(0x9b,0x9a8a7a6a4535,0x35585bab353918893715576745132301)] []
    (by decide +kernel) ⟨d1796 lb,d1797 lb,d1801 lb,trivial⟩

private theorem d1692 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x34494b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x34494b3b3a6a16693868785614132301 0 [(0x46,0,0x46494b363b3a6a16693868785614132301),(0x9a,0,0x9a34494b3b3a6a16693868785614132301),(0xab,0,0xab34494b3b3a6a16693868785614132301)] [(0x9b,0x9a8a7a6a5a4a,0x35585bab353918893715576745132301)] []
    (by decide +kernel) ⟨d1796 lb,d1799 lb,d1800 lb,trivial⟩

private theorem d1691 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab4b363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0xab4b363b3a6a16693868785614132301 0 [(0x49,0,0xab494b363b3a6a16693868785614132301)] [] [(0x46,20,10,false,[]),(0x4a,26,26,false,[]),(0x69,20,9,false,[6]),(0x6a,16,16,false,[]),(0x9a,20,20,true,[10])]
    (by decide +kernel) ⟨d1798 lb,trivial⟩

private theorem d1690 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x494b363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x494b363b3a6a16693868785614132301 0 [(0x46,0,0x46494b363b3a6a16693868785614132301),(0x9a,0,0x9a494b363b3a6a16693868785614132301),(0xab,0,0xab494b363b3a6a16693868785614132301)] [(0x9b,0x89796945,0x588b353b3a199a583715576745132301)] []
    (by decide +kernel) ⟨d1796 lb,d1797 lb,d1798 lb,trivial⟩

private theorem d1689 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b46363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x9b46363b3a6a16693868785614132301 0 [] [] [(0x45,4,25,true,[11]),(0x47,4,25,true,[11]),(0x49,4,25,true,[11]),(0x6b,4,25,false,[4]),(0xab,4,25,false,[4])]
    (by decide +kernel) trivial

private theorem d1688 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4546363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x4546363b3a6a16693868785614132301 0 [(0x5b,0,0x5b4546363b3a6a16693868785614132301)] [] [(0x59,4,25,true,[9]),(0x9b,4,25,true,[11])]
    (by decide +kernel) ⟨d1795 lb,trivial⟩

private theorem d1687 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3aab6b4a4916693868785614132301 :=
  GapBounds.node lb full 0x9b3aab6b4a4916693868785614132301 0 [(0x34,0,0x9b343aab6b4a4916693868785614132301),(0x36,0x46,0x9b343aab6b4a4916693868785614132301),(0x9a,0,0x9b9a3aab6b4a4916693868785614132301)] [(0x46,0x897969594939,0x588b353b3a199a583715576745132301)] [(0x39,20,20,false,[])]
    (by decide +kernel) ⟨d1793 lb,d1793 lb,d1794 lb,trivial⟩

private theorem d1686 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a3aab6b4a4916693868785614132301 :=
  GapBounds.node lb full 0x9a3aab6b4a4916693868785614132301 0 [(0x34,0x9a231202,0x33aab6b4a394916693868785614132301),(0x36,0x9a231202,0x33aab6b4a394916693868785614132301),(0x46,0x9a34231202,0x33aab6b4a394916693868785614132301),(0x9b,0,0x9b9a3aab6b4a4916693868785614132301)] [] [(0x39,20,20,false,[])]
    (by decide +kernel) ⟨d1790 lb,d1790 lb,d1790 lb,d1794 lb,trivial⟩

private theorem d1685 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x343aab6b4a4916693868785614132301 :=
  GapBounds.node lb full 0x343aab6b4a4916693868785614132301 0 [(0x46,0,0x363aab466b4a4916693868785614132301),(0x9a,0x9a231202,0x33aab6b4a394916693868785614132301),(0x9b,0,0x9b343aab6b4a4916693868785614132301)] [(0xab,0x8a7a6a5a4a,0x35585bab355918893715576745132301)] [(0x4a,10,10,false,[])]
    (by decide +kernel) ⟨d1792 lb,d1790 lb,d1793 lb,trivial⟩

private theorem d1684 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab466b4a4916693868785614132301 :=
  GapBounds.node lb full 0x9bab466b4a4916693868785614132301 0 [] [(0x39,0x9a7834,0x8b355b5a199a38353715576745132301),(0x3a,0x897969594939,0x588b353b3a199a583715576745132301)] [(0x36,4,9,false,[]),(0x6a,4,9,false,[6]),(0x9a,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1683 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab466b4a4916693868785614132301 :=
  GapBounds.node lb full 0x3aab466b4a4916693868785614132301 0 [(0x36,0,0x363aab466b4a4916693868785614132301),(0x9a,0x9a34231202,0x33aab6b4a394916693868785614132301)] [(0x9b,0x897969594939,0x588b353b3a199a583715576745132301),(0xab,0x9a8979694535,0x588b355b5a199a383715576745132301)] [(0x6a,4,9,false,[])]
    (by decide +kernel) ⟨d1792 lb,d1790 lb,trivial⟩

private theorem d1682 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a466b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x9a466b3a4a4916693868785614132301 0 [] [(0x3b,0x9b7868584838,0x355b5a8a391889353715576745132301)] [(0x36,10,10,false,[3]),(0x39,20,20,false,[]),(0x69,26,26,false,[]),(0x6b,10,10,false,[]),(0x9b,20,20,true,[11])]
    (by decide +kernel) trivial

private theorem d1681 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x466b3b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x466b3b3a4a4916693868785614132301 0 [(0x36,0x231202,0x466b03363a4a4916693868785614132301)] [(0x9a,0x9b7868584838,0x355b5a8a391889353715576745132301),(0x9b,0x9a8a7a6a4535,0x35585bab353918893715576745132301),(0xab,0x9a8979694535,0x588b355b5a199a383715576745132301)] []
    (by decide +kernel) ⟨d1791 lb,trivial⟩

private theorem d1680 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a343b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x9a343b3a4a4916693868785614132301 0 [] [(0x6b,0x9b786845,0x355b5a8a391889353715576745132301)] [(0x46,4,4,false,[4]),(0x49,20,20,false,[]),(0x4b,10,10,false,[]),(0x69,20,20,true,[9]),(0x9b,26,26,true,[11])]
    (by decide +kernel) trivial

private theorem d1679 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a363a4a4916693868785614132301 :=
  GapBounds.node lb full 0x9b9a363a4a4916693868785614132301 0 [] [(0x34,0x9a4634,0xab466b4a394916693868785614132301),(0x39,0x9a4634,0xab466b4a394916693868785614132301)] [(3,0,20,true,[11]),(0x23,2,20,true,[11]),(0x35,5,25,true,[11]),(0x37,7,25,true,[11]),(0x6b,0,20,false,[0])]
    (by decide +kernel) trivial

private theorem d1678 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x466b363a4a4916693868785614132301 :=
  GapBounds.node lb full 0x466b363a4a4916693868785614132301 0 [(3,0,0x466b03363a4a4916693868785614132301),(0x23,0x1202,0x466b03363a4a4916693868785614132301),(0x35,0x231202,0x466b03363a4a4916693868785614132301),(0x36,0x231202,0x466b03363a4a4916693868785614132301),(0x37,0x231202,0x466b03363a4a4916693868785614132301)] [(0x9a,0xab9a8a7a4535,0x585b3aab391889353715576745132301),(0x9b,0x9a8a7a6a4535,0x585b3aab353918893715576745132301),(0xab,0x8a7a6a4535,0x585b3aab355918893715576745132301)] [(0x6b,10,10,false,[])]
    (by decide +kernel) ⟨d1791 lb,d1791 lb,d1791 lb,d1791 lb,d1791 lb,trivial⟩

private theorem d1677 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b03363a4a4916693868785614132301 :=
  GapBounds.node lb full 0x6b03363a4a4916693868785614132301 2 [(0x46,0,0x466b03363a4a4916693868785614132301),(0x9a,0x9a,0x36b363a4a394916693868785614132301)] [(0x9b,0x9a8a7a6a45231301,0x35585bab353918893715576745132301),(0xab,0x8a7a6a45231301,0x35585bab355918893715576745132301)] [(0x3b,0,0,false,[])]
    (by decide +kernel) ⟨d1791 lb,d1788 lb,trivial⟩

private theorem d1676 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9b4aab464916693868785614132301 :=
  GapBounds.node lb full 0x9a9b4aab464916693868785614132301 0 [] [] [(0x36,4,9,false,[]),(0x39,10,10,false,[3]),(0x3a,4,9,true,[10]),(0x69,10,10,false,[]),(0x6a,4,26,false,[])]
    (by decide +kernel) trivial

private theorem d1675 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a3a4aab464916693868785614132301 :=
  GapBounds.node lb full 0x9a3a4aab464916693868785614132301 0 [] [] [(0x36,10,10,false,[]),(0x39,20,20,false,[]),(0x3b,10,10,false,[3]),(0x69,20,20,true,[9]),(0x6b,4,26,true,[11]),(0x9b,4,9,true,[11])]
    (by decide +kernel) trivial

private theorem d1674 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3363bab464916693868785614132301 :=
  GapBounds.node lb full 0x3363bab464916693868785614132301 2 [] [] [(0x34,0,0,false,[3]),(0x36,0,0,false,[]),(0x4a,4,9,true,[11]),(0x69,10,11,false,[10]),(0x6b,4,9,false,[4]),(0x9b,4,9,false,[4])]
    (by decide +kernel) trivial

private theorem d1673 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab6b4a394916693868785614132301 :=
  GapBounds.node lb full 0x3aab6b4a394916693868785614132301 0 [(3,0,0x33aab6b4a394916693868785614132301),(0x23,0x1202,0x33aab6b4a394916693868785614132301),(0x34,0x231202,0x33aab6b4a394916693868785614132301),(0x35,0x231202,0x33aab6b4a394916693868785614132301),(0x36,0x231202,0x33aab6b4a394916693868785614132301),(0x37,0x231202,0x33aab6b4a394916693868785614132301),(0x46,0,0x3aab466b4a394916693868785614132301)] [(0xab,0x9a7868584838,0x898b5b5a199a38353715576745132301)] []
    (by decide +kernel) ⟨d1790 lb,d1790 lb,d1790 lb,d1790 lb,d1790 lb,d1790 lb,d1789 lb,trivial⟩

private theorem d1672 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab466b4a394916693868785614132301 :=
  GapBounds.node lb full 0xab466b4a394916693868785614132301 0 [(0x3a,0,0x3aab466b4a394916693868785614132301)] [(0x3b,0x9a7834,0x8b355b5a199a38353715576745132301)] [(0x36,4,9,false,[]),(0x6a,4,9,false,[6])]
    (by decide +kernel) ⟨d1789 lb,trivial⟩

private theorem d1671 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b363a4a394916693868785614132301 :=
  GapBounds.node lb full 0x6b363a4a394916693868785614132301 0 [(3,0,0x36b363a4a394916693868785614132301),(0x23,0x1202,0x36b363a4a394916693868785614132301),(0x34,0x231202,0x36b363a4a394916693868785614132301),(0x35,0x231202,0x36b363a4a394916693868785614132301),(0x36,0x231202,0x36b363a4a394916693868785614132301),(0x37,0x231202,0x36b363a4a394916693868785614132301)] [(0x46,0x9b8a7a4535,0x585b3aab391889353715576745132301),(0xab,0x9a7868584838,0x898b5b5a199a38353715576745132301)] []
    (by decide +kernel) ⟨d1788 lb,d1788 lb,d1788 lb,d1788 lb,d1788 lb,d1788 lb,trivial⟩

private theorem d1670 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b34463a394916693868785614132301 :=
  GapBounds.node lb full 0x4b34463a394916693868785614132301 0 [(4,0,0x44b34463a394916693868785614132301),(0x24,0x1202,0x44b34463a394916693868785614132301),(0x45,0x34241202,0x44b34463a394916693868785614132301),(0x47,0x34241202,0x44b34463a394916693868785614132301)] [] [(0x6a,20,20,true,[10]),(0x6b,4,27,true,[11]),(0xab,4,9,true,[11])]
    (by decide +kernel) ⟨d1787 lb,d1787 lb,d1787 lb,d1787 lb,trivial⟩

private theorem d1669 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x499a9b4b6b166a393868785614132301 :=
  GapBounds.node lb full 0x499a9b4b6b166a393868785614132301 0 [(4,0,0x4499a9b4b6b166a393868785614132301),(0x24,0x1202,0x4499a9b4b6b166a393868785614132301),(0x45,0x241202,0x4499a9b4b6b166a393868785614132301),(0x46,0x241202,0x4499a9b4b6b166a393868785614132301),(0x47,0x241202,0x4499a9b4b6b166a393868785614132301)] [] [(0x34,21,9,true,[10]),(0x36,21,9,true,[10])]
    (by decide +kernel) ⟨d1786 lb,d1786 lb,d1786 lb,d1786 lb,d1786 lb,trivial⟩

private theorem d1668 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a4a4b366b166a393868785614132301 :=
  GapBounds.node lb full 0x9a4a4b366b166a393868785614132301 0 [] [] [(0x46,4,4,false,[4]),(0x49,4,21,false,[]),(0x69,26,11,false,[])]
    (by decide +kernel) trivial

private theorem d1667 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab46366b166a393868785614132301 :=
  GapBounds.node lb full 0x9bab46366b166a393868785614132301 0 [] [] [(0x49,4,9,false,[4]),(0x4a,4,4,false,[4]),(0x9a,16,10,false,[])]
    (by decide +kernel) trivial

private theorem d1666 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab46366b166a393868785614132301 :=
  GapBounds.node lb full 0x6bab46366b166a393868785614132301 0 [] [] [(0x46,9,9,false,[]),(0x49,4,4,false,[]),(0x4a,4,4,false,[4]),(0x69,16,16,true,[9]),(0x6a,20,20,false,[]),(0x9a,4,21,true,[10])]
    (by decide +kernel) trivial

private theorem d1665 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x699b9a4b4a166a393868785614132301 :=
  GapBounds.node lb full 0x699b9a4b4a166a393868785614132301 0 [(0x34,0,0x699b9a344b4a166a393868785614132301),(0x36,0,0x36699b9a4b4a166a393868785614132301),(0x46,0x4636,0x36699b9a4b4a166a393868785614132301)] [] [(6,0,20,true,[11]),(0x26,2,20,true,[11]),(0x56,5,26,true,[11]),(0x67,7,26,true,[11])]
    (by decide +kernel) ⟨d1784 lb,d1785 lb,d1785 lb,trivial⟩

private theorem d1664 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a344b4a166a393868785614132301 :=
  GapBounds.node lb full 0x9b9a344b4a166a393868785614132301 0 [(0x69,0,0x699b9a344b4a166a393868785614132301)] [] [(0x46,9,11,false,[4]),(0x49,9,11,false,[4])]
    (by decide +kernel) ⟨d1784 lb,trivial⟩

private theorem d1663 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b46344b4a166a393868785614132301 :=
  GapBounds.node lb full 0x6b46344b4a166a393868785614132301 0 [] [] [(4,4,27,true,[11]),(0x24,4,27,true,[11]),(0x45,4,27,true,[11]),(0x46,4,4,false,[4]),(0x47,4,27,true,[11]),(0x49,4,4,false,[]),(0x69,4,10,false,[4]),(0x9a,9,11,false,[4]),(0x9b,4,27,false,[4]),(0xab,4,27,false,[4])]
    (by decide +kernel) trivial

private theorem d1662 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x499b9a464a166a393868785614132301 :=
  GapBounds.node lb full 0x499b9a464a166a393868785614132301 0 [] [] [(0x69,11,11,false,[]),(0x6b,20,20,true,[11]),(0x9b,4,4,false,[])]
    (by decide +kernel) trivial

private theorem d1661 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a34464a166a393868785614132301 :=
  GapBounds.node lb full 0x9b9a34464a166a393868785614132301 0 [] [] [(0x46,9,9,false,[]),(0x4b,4,25,true,[11]),(0x6b,20,20,true,[11])]
    (by decide +kernel) trivial

private theorem d1660 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a6b34464a166a393868785614132301 :=
  GapBounds.node lb full 0x9a6b34464a166a393868785614132301 0 [] [] [(0x49,4,25,true,[9]),(0x4b,9,9,false,[]),(0x9b,20,20,true,[11])]
    (by decide +kernel) trivial

private theorem d1659 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab4b34464a166a393868785614132301 :=
  GapBounds.node lb full 0xab4b34464a166a393868785614132301 0 [] [] [(0x69,20,20,true,[9]),(0x6a,4,27,false,[]),(0x9a,4,25,true,[10])]
    (by decide +kernel) trivial

private theorem d1658 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a4b34464a166a393868785614132301 :=
  GapBounds.node lb full 0x9a4b34464a166a393868785614132301 0 [] [] [(0x69,20,20,true,[9]),(0x6b,4,27,true,[11]),(0x9b,4,25,true,[11])]
    (by decide +kernel) trivial

private theorem d1657 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x266b686a4b04488a9a78465614132301 :=
  GapBounds.node lb full 0x266b686a4b04488a9a78465614132301 1 [] [] [(0x38,0,18,false,[4]),(0x3b,0,18,false,[4]),(0x68,0,0,true,[8]),(0x8b,0,11,false,[4])]
    (by decide +kernel) trivial

private theorem d1656 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x6bab577b177a69798947465614132301 0 [(0x67,0,0x676bab577b177a69798947465614132301)] [] [(0x6a,20,10,false,[]),(0x7a,5,26,false,[])]
    (by decide +kernel) ⟨d1783 lb,trivial⟩

private theorem d1655 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab577b177a69798947465614132301 :=
  GapBounds.node lb full 0x3bab577b177a69798947465614132301 0 [] [] [(0x36,16,16,true,[6]),(0x37,16,5,false,[]),(0x3a,16,16,false,[]),(0x67,7,24,false,[4]),(0x6a,20,10,false,[]),(0x7a,16,10,false,[7])]
    (by decide +kernel) trivial

private theorem d1654 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a7a577b177a69798947465614132301 :=
  GapBounds.node lb full 0x3a7a577b177a69798947465614132301 0 [] [] [(0x36,21,21,true,[6]),(0x37,16,16,false,[]),(0x3b,5,26,true,[11]),(0x67,10,10,false,[]),(0x6b,20,20,true,[11]),(0x7b,5,5,false,[])]
    (by decide +kernel) trivial

private theorem d1653 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab477b177a69798947465614132301 :=
  GapBounds.node lb full 0x6bab477b177a69798947465614132301 0 [] [] [(0x67,4,7,false,[6]),(0x6a,20,10,false,[]),(0x7a,4,7,false,[7])]
    (by decide +kernel) trivial

private theorem d1652 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab477b177a69798947465614132301 :=
  GapBounds.node lb full 0x3bab477b177a69798947465614132301 0 [] [] [(0x36,16,16,true,[6]),(0x37,16,7,false,[]),(0x3a,16,16,false,[]),(0x67,21,21,false,[]),(0x6a,20,10,false,[]),(0x7a,4,7,false,[7])]
    (by decide +kernel) trivial

private theorem d1651 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab577b177a39798947465614132301 :=
  GapBounds.node lb full 0x6bab577b177a39798947465614132301 0 [(0x37,0,0x6bab37577b177a39798947465614132301)] [] [(0x36,16,16,true,[6]),(0x3a,16,10,false,[]),(0x67,20,5,false,[]),(0x6a,20,20,false,[]),(0x7a,16,10,false,[7])]
    (by decide +kernel) ⟨d1781 lb,trivial⟩

private theorem d1650 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab37577b177a39798947465614132301 :=
  GapBounds.node lb full 0xab37577b177a39798947465614132301 0 [(0x67,0,0xab6737577b177a39798947465614132301),(0x6b,0,0x6bab37577b177a39798947465614132301),(0x7b,0,0x7bab37577b177a39798947465614132301)] [] [(0x3a,7,7,false,[3,4]),(0x7a,4,21,true,[6,10])]
    (by decide +kernel) ⟨d1780 lb,d1781 lb,d1782 lb,trivial⟩

private theorem d1649 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6737577b177a39798947465614132301 :=
  GapBounds.node lb full 0x6737577b177a39798947465614132301 0 [(0xab,0,0xab6737577b177a39798947465614132301)] [] [(0x36,20,20,false,[]),(0x3a,20,5,false,[3]),(0x3b,5,5,false,[]),(0x6a,21,21,true,[10]),(0x6b,4,21,true,[11])]
    (by decide +kernel) ⟨d1780 lb,trivial⟩

private theorem d1648 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab477b177a39798947465614132301 :=
  GapBounds.node lb full 0x6bab477b177a39798947465614132301 0 [] [] [(0x36,16,16,true,[6]),(0x37,16,4,false,[]),(0x3a,16,10,false,[]),(0x67,7,7,false,[]),(0x6a,20,20,false,[]),(0x7a,4,7,false,[7])]
    (by decide +kernel) trivial

private theorem d1647 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab477b177a39798947465614132301 :=
  GapBounds.node lb full 0x3bab477b177a39798947465614132301 0 [] [] [(0x37,4,7,false,[3]),(0x3a,16,10,false,[]),(0x7a,4,7,false,[7])]
    (by decide +kernel) trivial

private theorem d1646 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x337355b177bab397989674514132301 :=
  GapBounds.node lb full 0x337355b177bab397989674514132301 2 [] [] [(0x35,0,0,false,[]),(0x37,0,0,false,[]),(0x57,0,0,true,[7])]
    (by decide +kernel) trivial

private theorem d1645 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x337355bab177a397989674514132301 :=
  GapBounds.node lb full 0x337355bab177a397989674514132301 2 [] [] [(0x35,0,0,false,[]),(0x37,0,0,false,[]),(0x57,20,20,true,[7])]
    (by decide +kernel) trivial

private theorem d1644 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b343a3b7b177a397989674514132301 :=
  GapBounds.node lb full 0x5b343a3b7b177a397989674514132301 0 [(0x45,0,0x455b343a3b7b177a397989674514132301)] [] []
    (by decide +kernel) ⟨d1779 lb,trivial⟩

private theorem d1643 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a343a3b7b177a397989674514132301 :=
  GapBounds.node lb full 0x5a343a3b7b177a397989674514132301 0 [] [(0x45,0xab79685845,0x588b353b3a199a583715576745132301)] []
    (by decide +kernel) trivial

private theorem d1642 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x48242b6b686a04488a9a784656341201 :=
  GapBounds.node lb full 0x48242b6b686a04488a9a784656341201 1 [] [(0x16,0x78231301,0x8b355b5a199a38353715576745132301),(0x26,0x782301,0x8b355b5a199a38353715576745132301)] [(0x24,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1641 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x26242b6b686a04488a9a784656341201 :=
  GapBounds.node lb full 0x26242b6b686a04488a9a784656341201 1 [] [(0x48,0x782301,0x8b355b5a199a38353715576745132301)] [(0x46,16,16,false,[]),(0x68,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1640 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x242b166b686a04488a9a784656341201 :=
  GapBounds.node lb full 0x242b166b686a04488a9a784656341201 2 [(0x46,0,0x262b166b686a4b04488a9a784656341201)] [(0x48,0x78231301,0x8b355b5a199a38353715576745132301)] [(0x26,0,0,false,[2]),(0x28,0,0,false,[]),(0x68,0,0,true,[8])]
    (by decide +kernel) ⟨d1778 lb,trivial⟩

private theorem d1639 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x2b166b686a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x2b166b686a4b04488a9a784656341201 2 [(0x26,0,0x262b166b686a4b04488a9a784656341201)] [] [(0x28,0,11,false,[4]),(0x68,0,0,true,[8])]
    (by decide +kernel) ⟨d1778 lb,trivial⟩

private theorem d1638 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a9a9b1aab13398937576745132301 :=
  GapBounds.node lb full 0x5a9a9b1aab13398937576745132301 0 [] [(0x3a,0x9a,0x5b5737177bab397989671545132301)] [(0x35,4,5,false,[3,4]),(0x39,10,10,false,[]),(0x59,10,10,false,[5])]
    (by decide +kernel) trivial

private theorem d1637 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9b5a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9a9b5a1aab13398937576745132301 0 [(5,0,0x9a9b055a1aab13398937576745132301),(0x25,0x1202,0x9a9b055a1aab13398937576745132301),(0x3a,0,0x9b9a3a5a1aab13398937576745132301),(0x58,0x251202,0x9a9b055a1aab13398937576745132301)] [] [(0x35,10,10,false,[]),(0x39,10,11,false,[3]),(0x59,10,10,false,[5])]
    (by decide +kernel) ⟨d1774 lb,d1774 lb,d1776 lb,d1774 lb,trivial⟩

private theorem d1636 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x399b5a1aab13398937576745132301 :=
  GapBounds.node lb full 0x399b5a1aab13398937576745132301 0 [(5,0,0x399b055a1aab13398937576745132301),(0x25,0x1202,0x399b055a1aab13398937576745132301),(0x35,0x897a574535251303,0x26242b6b686a04488a9a784656341201),(0x58,0x251202,0x399b055a1aab13398937576745132301)] [] [(0x3a,10,11,false,[3]),(0x59,16,16,false,[]),(0x9a,4,5,false,[4,5])]
    (by decide +kernel) ⟨d1772 lb,d1772 lb,d1641 lb,d1772 lb,trivial⟩

private theorem d1635 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab3a5a1aab13398937576745132301 :=
  GapBounds.node lb full 0xab3a5a1aab13398937576745132301 0 [(0x3a,0x9a89786745,0x6b464b3b13363a9a3868785614132301),(0x58,0x9a8a7968564634231202,0x337355b177bab397989671545132301),(0x9a,0,0x9b9a3a5a1aab13398937576745132301)] [(5,0x5a231301,0x5b3aab353918893715576745132301),(0x25,0x5a23,0x5b3aab353918893715576745132301)] [(0x35,10,10,false,[]),(0x5a,10,10,false,[5])]
    (by decide +kernel) ⟨d1707 lb,d1716 lb,d1776 lb,trivial⟩

private theorem d1634 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3a5a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9b3a5a1aab13398937576745132301 0 [(5,0,0x9b3a055a1aab13398937576745132301),(0x25,0x1202,0x9b3a055a1aab13398937576745132301),(0x39,0,0x399b3a5a1aab13398937576745132301),(0x9a,0,0x9b9a3a5a1aab13398937576745132301)] [(0x58,0x9a8a5838,0x5b3aab355918893715576745132301)] [(0x35,10,10,false,[]),(0x59,10,10,false,[5])]
    (by decide +kernel) ⟨d1771 lb,d1771 lb,d1777 lb,d1776 lb,trivial⟩

private theorem d1633 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a3a5a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9a3a5a1aab13398937576745132301 0 [(5,0,0x9a3a055a1aab13398937576745132301),(0x25,0x1202,0x9a3a055a1aab13398937576745132301),(0x3b,0,0x3b9a3a5a1aab13398937576745132301),(0x58,0x251202,0x9a3a055a1aab13398937576745132301),(0x9b,0,0x9b9a3a5a1aab13398937576745132301)] [] [(0x35,10,10,false,[]),(0x39,20,20,false,[]),(0x59,16,16,false,[]),(0x5b,10,10,false,[5])]
    (by decide +kernel) ⟨d1770 lb,d1770 lb,d1775 lb,d1770 lb,d1776 lb,trivial⟩

private theorem d1632 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x583a5a1aab13398937576745132301 :=
  GapBounds.node lb full 0x583a5a1aab13398937576745132301 0 [(0x3b,0x9a89786745,0x494b463b13363a9a3868785614132301),(0x9a,0x251202,0x9a3a055a1aab13398937576745132301),(0xab,0x9a8a7968564634231202,0x337355b177bab397989671545132301)] [(0x9b,0x9a8a5838,0x5b3aab355918893715576745132301)] [(0x38,8,9,false,[3]),(0x8a,24,24,true,[9,10]),(0x8b,8,9,false,[])]
    (by decide +kernel) ⟨d1703 lb,d1770 lb,d1716 lb,trivial⟩

private theorem d1631 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9b055a1aab13398937576745132301 2 [(0x39,0,0x399b055a1aab13398937576745132301),(0x3a,0,0x9b3a055a1aab13398937576745132301),(0x59,0,0x599b055a1aab13398937576745132301),(0x9a,0,0x9a9b055a1aab13398937576745132301)] [] [(0x35,0,1,false,[3]),(0x5a,0,0,false,[])]
    (by decide +kernel) ⟨d1772 lb,d1771 lb,d1773 lb,d1774 lb,trivial⟩

private theorem d1630 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a055a1aab13398937576745132301 :=
  GapBounds.node lb full 0x3a055a1aab13398937576745132301 2 [(0x3b,0x9a89786745,0x44b463b13363a9a3868785614132301),(0x9a,0,0x9a3a055a1aab13398937576745132301),(0x9b,0,0x9b3a055a1aab13398937576745132301)] [(0xab,0x5a231301,0x5b3aab353918893715576745132301)] [(0x35,0,1,false,[3]),(0x5a,16,16,true,[10]),(0x5b,0,1,false,[])]
    (by decide +kernel) ⟨d1702 lb,d1770 lb,d1771 lb,trivial⟩

private theorem d1629 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585a3b1aab13398937576745132301 :=
  GapBounds.node lb full 0x585a3b1aab13398937576745132301 0 [(0x3a,0x9a89786745,0x4946344b133b3a9a3868785614132301)] [] [(0x38,8,8,false,[3]),(0x8a,8,8,false,[]),(0x9b,4,5,false,[4]),(0xab,4,5,false,[4])]
    (by decide +kernel) ⟨d1711 lb,trivial⟩

private theorem d1628 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355a3b1aab13398937576745132301 :=
  GapBounds.node lb full 0x355a3b1aab13398937576745132301 0 [] [] [(0x5a,10,11,true,[9]),(0x9b,4,5,false,[4]),(0xab,4,5,false,[4])]
    (by decide +kernel) trivial

private theorem d1627 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x55a3b1aab13398937576745132301 :=
  GapBounds.node lb full 0x55a3b1aab13398937576745132301 2 [(0x3a,0x9a89786745,0x446344b133b3a9a3868785614132301)] [] [(0x35,0,0,false,[3]),(0x5a,0,0,false,[]),(0x9b,4,5,false,[4]),(0xab,4,5,false,[4])]
    (by decide +kernel) ⟨d1710 lb,trivial⟩

private theorem d1626 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9b1aab3513398937576745132301 :=
  GapBounds.node lb full 0x9a9b1aab3513398937576745132301 0 [] [] [(0x39,10,11,true,[5]),(0x3a,4,5,false,[3,4]),(0x59,10,10,false,[]),(0x5a,10,11,false,[9])]
    (by decide +kernel) trivial

private theorem d1625 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7935393b199bab8915576745132301 :=
  GapBounds.node lb full 0x7935393b199bab8915576745132301 0 [(0x57,0x9a784636241303,0x48242b6b686a04488a9a784656341201)] [(0x34,0x79,0x9b3aab353918893715576745132301),(0x36,0x79,0x9b3aab353918893715576745132301)] [(0x37,20,20,false,[])]
    (by decide +kernel) ⟨d1642 lb,trivial⟩

private theorem d1624 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5735393b199bab8915576745132301 :=
  GapBounds.node lb full 0x5735393b199bab8915576745132301 0 [(0x34,0,0x573435393b199bab8915576745132301),(0x36,0,0x573435393b199bab8915576745132301),(0x59,0x9a784636241303,0x48242b6b686a04488a9a784656341201)] [] [(0x35,20,20,false,[])]
    (by decide +kernel) ⟨d1769 lb,d1769 lb,d1642 lb,trivial⟩

private theorem d1623 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3435393b199bab8915576745132301 :=
  GapBounds.node lb full 0x3435393b199bab8915576745132301 0 [(0x57,0,0x573435393b199bab8915576745132301)] [(0x59,0x7968,0x5b3aab391889353715576745132301),(0x79,0x79,0x9b3aab353918893715576745132301)] [(0x45,4,4,false,[]),(0x49,4,4,false,[])]
    (by decide +kernel) ⟨d1769 lb,trivial⟩

private theorem d1622 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x797b3b3a5a8a188915576745132301 :=
  GapBounds.node lb full 0x797b3b3a5a8a188915576745132301 0 [(0x57,0,0x57797b3b3a5a8a188915576745132301)] [] []
    (by decide +kernel) ⟨d1768 lb,trivial⟩

private theorem d1621 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x597b3b3a5a8a188915576745132301 :=
  GapBounds.node lb full 0x597b3b3a5a8a188915576745132301 0 [] [] [(0x57,8,10,false,[8])]
    (by decide +kernel) trivial

private theorem d1620 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b5b393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x3b5b393a5a8a188915576745132301 0 [(0x34,0,0x343b5b393a5a8a188915576745132301),(0x36,0x46,0x343b5b393a5a8a188915576745132301)] [] [(0x58,16,11,true,[9]),(0x79,16,11,false,[5]),(0x7b,8,27,false,[8]),(0x9b,16,11,false,[5])]
    (by decide +kernel) ⟨d1767 lb,d1767 lb,trivial⟩

private theorem d1619 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7935393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x7935393a5a8a188915576745132301 0 [(0x34,0,0x793435393a5a8a188915576745132301),(0x36,0x46,0x793435393a5a8a188915576745132301)] [] [(0x37,20,20,false,[]),(0x3b,20,20,false,[3]),(0x57,24,24,true,[7]),(0x5b,16,11,false,[5]),(0x7b,16,11,false,[7])]
    (by decide +kernel) ⟨d1765 lb,d1765 lb,trivial⟩

private theorem d1618 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b35393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x5b35393a5a8a188915576745132301 0 [(0x34,0,0x5b3435393a5a8a188915576745132301),(0x36,0x46,0x5b3435393a5a8a188915576745132301),(0x7b,0,0x7b5b35393a5a8a188915576745132301)] [] [(0x79,16,11,false,[5]),(0x9b,16,11,false,[5])]
    (by decide +kernel) ⟨d1764 lb,d1764 lb,d1766 lb,trivial⟩

private theorem d1617 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3435393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x3435393a5a8a188915576745132301 0 [(0x4b,0,0x4b3435393a5a8a188915576745132301),(0x5b,0,0x5b3435393a5a8a188915576745132301),(0x79,0,0x793435393a5a8a188915576745132301)] [] [(0x45,4,4,false,[])]
    (by decide +kernel) ⟨d1763 lb,d1764 lb,d1765 lb,trivial⟩

private theorem d1616 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab5b155a59893715576745132301 :=
  GapBounds.node lb full 0x3bab5b155a59893715576745132301 0 [(0x3a,0,0x3aab3b5b155a59893715576745132301)] [] [(5,24,10,true,[9]),(0x25,24,10,true,[9]),(0x39,24,10,false,[5]),(0x45,24,10,true,[9]),(0x56,24,10,true,[9]),(0x58,24,10,true,[9])]
    (by decide +kernel) ⟨d1762 lb,trivial⟩

private theorem d1615 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab3b5b155a59893715576745132301 :=
  GapBounds.node lb full 0xab3b5b155a59893715576745132301 0 [(0x3a,0,0x3aab3b5b155a59893715576745132301)] [] [(5,24,10,true,[9]),(0x25,24,10,true,[9]),(0x45,24,10,true,[9]),(0x56,24,10,true,[9]),(0x58,24,10,true,[9])]
    (by decide +kernel) ⟨d1762 lb,trivial⟩

private theorem d1614 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab3b133a39893715576745132301 :=
  GapBounds.node lb full 0x5bab3b133a39893715576745132301 0 [(0x5a,0x9b8a786745,0x694946363bab16693868785614132301)] [] [(3,24,10,true,[9]),(0x23,24,10,true,[9]),(0x34,24,10,true,[9]),(0x36,24,10,true,[9]),(0x38,24,10,true,[9]),(0x59,24,10,false,[3])]
    (by decide +kernel) ⟨d1697 lb,trivial⟩

private theorem d1613 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3b3a5a8a18893715576745132301 :=
  GapBounds.node lb full 0x9b3b3a5a8a18893715576745132301 0 [(0x59,0,0x599b3b3a5a8a18893715576745132301)] [] [(0x38,10,10,true,[11]),(0x5b,10,10,false,[8])]
    (by decide +kernel) ⟨d1761 lb,trivial⟩

private theorem d1612 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585bab355918893715576745132301 :=
  GapBounds.node lb full 0x585bab355918893715576745132301 0 [(5,0,0x5585bab355918893715576745132301),(0x25,0x1202,0x5585bab355918893715576745132301),(0x35,0,0x35585bab355918893715576745132301),(0x3a,0,0x585b3aab355918893715576745132301),(0x45,0x4535,0x35585bab355918893715576745132301),(0x56,0x35,0x35585bab355918893715576745132301),(0x5a,0x35,0x35585bab355918893715576745132301)] [] [(0x38,8,9,false,[3]),(0x89,10,11,false,[5,10])]
    (by decide +kernel) ⟨d1759 lb,d1759 lb,d1760 lb,d1758 lb,d1760 lb,d1760 lb,d1760 lb,trivial⟩

private theorem d1611 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3aab355918893715576745132301 :=
  GapBounds.node lb full 0x9b3aab355918893715576745132301 0 [(0x59,0x9a,0x8b355b5a199a38353715576745132301),(0x89,0x78674534,0x9bab466b4a4916693868785614132301),(0x9a,0x9a8a78674534,0x9bab466b4a4916693868785614132301)] [] [(0x58,8,8,false,[]),(0x5a,10,10,false,[]),(0x8a,8,9,false,[8])]
    (by decide +kernel) ⟨d1718 lb,d1684 lb,d1684 lb,trivial⟩

private theorem d1610 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3aab355918893715576745132301 :=
  GapBounds.node lb full 0x5b3aab355918893715576745132301 0 [(0x58,0,0x585b3aab355918893715576745132301),(0x59,0x9a,0x8b355b5a199a38353715576745132301),(0x5a,0x9a89,0x588b355b5a199a383715576745132301)] [] [(0x8a,8,9,false,[8])]
    (by decide +kernel) ⟨d1758 lb,d1718 lb,d1729 lb,trivial⟩

private theorem d1609 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab8a355918893715576745132301 :=
  GapBounds.node lb full 0x9bab8a355918893715576745132301 0 [(0x38,0x79685746231202,0x3355b37177bab397989671545132301),(0x3a,0x78674534,0x9bab466b4a4916693868785614132301)] [] [(0x39,26,26,false,[]),(0x59,10,11,false,[8,10])]
    (by decide +kernel) ⟨d1715 lb,d1684 lb,trivial⟩

private theorem d1608 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab8a355918893715576745132301 :=
  GapBounds.node lb full 0x5bab8a355918893715576745132301 0 [] [(0x38,0,0x5b3aab355918893715576745132301),(0x3a,0,0x5b3aab355918893715576745132301)] [(0x35,26,26,false,[]),(0x59,10,11,false,[8,10])]
    (by decide +kernel) trivial

private theorem d1607 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab8a355918893715576745132301 :=
  GapBounds.node lb full 0x3aab8a355918893715576745132301 0 [(0x9b,0x78674534,0x9bab466b4a4916693868785614132301)] [(0x59,0x9b,0x5b3aab391889353715576745132301),(0x5b,0,0x5b3aab355918893715576745132301)] [(0x5a,11,11,false,[])]
    (by decide +kernel) ⟨d1684 lb,trivial⟩

private theorem d1606 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab388a355918893715576745132301 :=
  GapBounds.node lb full 0xab388a355918893715576745132301 0 [(0x9b,0x79685746231202,0x3355b37177bab397989671545132301)] [(0x59,0x9b8a,0x5b3aab391889353715576745132301),(0x5b,0,0x5b3aab355918893715576745132301)] [(0x58,8,8,false,[])]
    (by decide +kernel) ⟨d1715 lb,trivial⟩

private theorem d1605 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b5a8a593918893715576745132301 :=
  GapBounds.node lb full 0x5b5a8a593918893715576745132301 0 [(5,0,0x55b5a8a593918893715576745132301),(0x25,0x1202,0x55b5a8a593918893715576745132301),(0x35,0xab9a786745,0x9a6b34464a166a393868785614132301),(0x3b,0x35,0x5b355a8a593918893715576745132301),(0x45,0xab9a786734,0x9a6b34464a166a393868785614132301),(0x56,0xab9a78674534,0x9a6b34464a166a393868785614132301),(0x58,0xab9a78674534,0x9a6b34464a166a393868785614132301)] [] []
    (by decide +kernel) ⟨d1757 lb,d1757 lb,d1660 lb,d1756 lb,d1660 lb,d1660 lb,d1660 lb,trivial⟩

private theorem d1604 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355a8a593918893715576745132301 :=
  GapBounds.node lb full 0x355a8a593918893715576745132301 0 [(3,0xab9a786745231301,0x9a6b34464a166a393868785614132301),(0x23,0xab9a78674523,0x9a6b34464a166a393868785614132301),(0x34,0xab9a786745,0x9a6b34464a166a393868785614132301),(0x36,0xab9a786745,0x9a6b34464a166a393868785614132301),(0x38,0xab9a786745,0x9a6b34464a166a393868785614132301),(0x3b,0xab9a786745,0x9a6b34464a166a393868785614132301),(0x5b,0,0x5b355a8a593918893715576745132301)] [] []
    (by decide +kernel) ⟨d1660 lb,d1660 lb,d1660 lb,d1660 lb,d1660 lb,d1660 lb,d1756 lb,trivial⟩

private theorem d1603 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab8b5a593918893715576745132301 :=
  GapBounds.node lb full 0xab8b5a593918893715576745132301 0 [(0x3a,0,0x3aab8b5a593918893715576745132301)] [] [(0x3b,8,26,false,[8]),(0x58,8,26,true,[11])]
    (by decide +kernel) ⟨d1755 lb,trivial⟩

private theorem d1602 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5aab8b3a3918893715576745132301 :=
  GapBounds.node lb full 0x5aab8b3a3918893715576745132301 0 [(0x35,0,0x355aab8b3a3918893715576745132301),(0x9a,0x786745,0x9a3aab6b4a4916693868785614132301)] [] [(0x38,8,26,true,[11]),(0x58,8,26,true,[11]),(0x9b,8,26,false,[8]),(0xab,8,26,false,[8])]
    (by decide +kernel) ⟨d1754 lb,d1686 lb,trivial⟩

private theorem d1601 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585bab383918893715576745132301 :=
  GapBounds.node lb full 0x585bab383918893715576745132301 0 [(5,0,0x5585bab383918893715576745132301),(0x25,0x1202,0x5585bab383918893715576745132301),(0x45,0xab9a8b7867,0x466b3b3a4a4916693868785614132301),(0x56,0xab9a8b786745,0x466b3b3a4a4916693868785614132301),(0x5a,0xab9a8b786745,0x466b3b3a4a4916693868785614132301)] [] [(0x35,8,9,true,[11]),(0x3a,8,9,true,[11]),(0x89,10,11,false,[5,10]),(0x8b,8,9,false,[3]),(0x9b,8,9,false,[3])]
    (by decide +kernel) ⟨d1753 lb,d1753 lb,d1681 lb,d1681 lb,d1681 lb,trivial⟩

private theorem d1600 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a3aab383918893715576745132301 :=
  GapBounds.node lb full 0x5a3aab383918893715576745132301 0 [(0x9a,0,0x9a5a3aab383918893715576745132301)] [(0x9b,0x8959,0x8b355b5a199a383715576745132301)] [(0x58,10,10,false,[]),(0x5b,10,10,false,[5]),(0x8a,24,24,true,[9,10]),(0x8b,8,26,true,[11]),(0xab,8,9,true,[11])]
    (by decide +kernel) ⟨d1752 lb,trivial⟩

private theorem d1599 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab5a59383918893715576745132301 :=
  GapBounds.node lb full 0xab5a59383918893715576745132301 0 [] [] [(0x35,8,9,true,[11]),(0x3a,8,9,true,[11]),(0x8b,8,9,false,[3])]
    (by decide +kernel) trivial

private theorem d1598 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355a59383918893715576745132301 :=
  GapBounds.node lb full 0x355a59383918893715576745132301 0 [(0x5b,0,0x5b355a59383918893715576745132301)] [(0x8b,0x9b6a56,0x5b3aab391889353715576745132301)] [(0x58,10,10,false,[]),(0x5a,8,8,false,[]),(0x8a,24,24,true,[10]),(0xab,8,9,true,[11])]
    (by decide +kernel) ⟨d1751 lb,trivial⟩

private theorem d1597 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585bab353918893715576745132301 :=
  GapBounds.node lb full 0x585bab353918893715576745132301 0 [(5,0,0x5585bab353918893715576745132301),(0x25,0x1202,0x5585bab353918893715576745132301),(0x35,0,0x35585bab353918893715576745132301),(0x3a,0,0x585b3aab353918893715576745132301),(0x45,0x4535,0x35585bab353918893715576745132301),(0x56,0x35,0x35585bab353918893715576745132301),(0x5a,0x35,0x35585bab353918893715576745132301)] [] [(0x38,8,9,false,[3]),(0x89,10,11,false,[5,10])]
    (by decide +kernel) ⟨d1749 lb,d1749 lb,d1750 lb,d1748 lb,d1750 lb,d1750 lb,d1750 lb,trivial⟩

private theorem d1596 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3aab353918893715576745132301 :=
  GapBounds.node lb full 0x9b3aab353918893715576745132301 0 [(0x59,0x9a,0x8b355b5a199a38353715576745132301),(0x89,0,0x9b3aab8a353918893715576745132301),(0x9a,0x9a8a,0x9b3aab8a353918893715576745132301)] [] [(0x58,8,8,false,[]),(0x5a,10,10,false,[]),(0x8a,8,9,false,[8])]
    (by decide +kernel) ⟨d1718 lb,d1747 lb,d1747 lb,trivial⟩

private theorem d1595 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3aab353918893715576745132301 :=
  GapBounds.node lb full 0x5b3aab353918893715576745132301 0 [(0x58,0,0x585b3aab353918893715576745132301),(0x59,0x9a,0x8b355b5a199a38353715576745132301),(0x5a,0x9a89,0x588b353b3a199a583715576745132301)] [] [(0x8a,8,9,false,[8])]
    (by decide +kernel) ⟨d1748 lb,d1718 lb,d1740 lb,trivial⟩

private theorem d1594 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab8a353918893715576745132301 :=
  GapBounds.node lb full 0x9bab8a353918893715576745132301 0 [(0x38,0,0x9bab388a353918893715576745132301),(0x3a,0,0x9b3aab8a353918893715576745132301)] [] [(0x39,26,26,false,[]),(0x59,10,11,false,[8,10])]
    (by decide +kernel) ⟨d1746 lb,d1747 lb,trivial⟩

private theorem d1593 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab8a353918893715576745132301 :=
  GapBounds.node lb full 0x5bab8a353918893715576745132301 0 [] [(0x38,0,0x5b3aab353918893715576745132301),(0x3a,0,0x5b3aab353918893715576745132301)] [(0x35,26,26,false,[]),(0x59,10,11,false,[8,10])]
    (by decide +kernel) trivial

private theorem d1592 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab8a353918893715576745132301 :=
  GapBounds.node lb full 0x3aab8a353918893715576745132301 0 [(0x9b,0,0x9b3aab8a353918893715576745132301)] [(0x59,0x9b,0x5b3aab391889353715576745132301),(0x5b,0,0x5b3aab353918893715576745132301)] [(0x5a,11,11,false,[])]
    (by decide +kernel) ⟨d1747 lb,trivial⟩

private theorem d1591 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab388a353918893715576745132301 :=
  GapBounds.node lb full 0xab388a353918893715576745132301 0 [(0x9b,0,0x9bab388a353918893715576745132301)] [(0x59,0x9b8a,0x5b3aab391889353715576745132301),(0x5b,0,0x5b3aab353918893715576745132301)] [(0x58,8,8,false,[])]
    (by decide +kernel) ⟨d1746 lb,trivial⟩

private theorem d1590 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x588b353b3a9a583715576745132301 :=
  GapBounds.node lb full 0x588b353b3a9a583715576745132301 0 [(0x19,0,0x588b353b3a199a583715576745132301)] [] [(0x15,8,11,true,[10]),(0x18,25,25,true,[10]),(0x59,8,11,true,[10]),(0x8a,8,11,false,[5])]
    (by decide +kernel) ⟨d1740 lb,trivial⟩

private theorem d1589 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b9a599b199a583715576745132301 :=
  GapBounds.node lb full 0x3b9a599b199a583715576745132301 0 [(0x8b,0xab8978674534,0x9a6b34464a166a393868785614132301),(0xab,0,0xab3b9a599b199a583715576745132301)] [] [(0x38,24,9,true,[8]),(0x39,9,9,false,[3]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1660 lb,d1745 lb,trivial⟩

private theorem d1588 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab39599b199a583715576745132301 :=
  GapBounds.node lb full 0xab39599b199a583715576745132301 0 [(0x89,0x35,0xab8959399b199a383715576745132301),(0x9b,0,0x9bab39599b199a583715576745132301)] [(0x8b,0x5838,0x5b3aab353918893715576745132301)] [(0x38,9,9,false,[]),(0x3a,9,9,false,[3]),(0x8a,24,9,true,[10]),(0x9a,24,9,true,[8,10])]
    (by decide +kernel) ⟨d1733 lb,d1744 lb,trivial⟩

private theorem d1587 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x388b9b3a199a583715576745132301 :=
  GapBounds.node lb full 0x388b9b3a199a583715576745132301 0 [] [] [(3,9,10,true,[11]),(0x23,9,10,true,[11]),(0x34,9,10,true,[11]),(0x35,9,10,true,[11]),(0x36,9,10,true,[11]),(0x39,24,9,true,[11]),(0x59,24,9,true,[11]),(0x8b,24,9,false,[9]),(0xab,24,9,false,[9])]
    (by decide +kernel) trivial

private theorem d1586 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x39599b3a199a583715576745132301 :=
  GapBounds.node lb full 0x39599b3a199a583715576745132301 0 [(0x9b,0x35,0x9b59353b3a199a583715576745132301)] [] [(3,8,11,true,[10]),(0x23,8,11,true,[10]),(0x34,8,11,true,[10]),(0x36,8,11,true,[10]),(0x38,8,8,false,[3]),(0x3b,8,8,false,[]),(0x89,25,25,true,[9,10]),(0x8a,8,11,false,[3]),(0x8b,24,9,true,[11])]
    (by decide +kernel) ⟨d1739 lb,trivial⟩

private theorem d1585 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b9b8a3a199a583715576745132301 :=
  GapBounds.node lb full 0x8b9b8a3a199a583715576745132301 0 [(0x38,0,0x388b9b8a3a199a583715576745132301),(0x59,0x8978674534,0x9b9a344b4a166a393868785614132301)] [] []
    (by decide +kernel) ⟨d1743 lb,d1664 lb,trivial⟩

private theorem d1584 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x898b3b3a199a583715576745132301 :=
  GapBounds.node lb full 0x898b3b3a199a583715576745132301 0 [(8,0,0x8898b3b3a199a583715576745132301),(0x28,0x1202,0x8898b3b3a199a583715576745132301),(0x35,0x58,0x8b59353b3a199a583715576745132301),(0x38,0,0x38898b3b3a199a583715576745132301),(0x48,0x684838,0x38898b3b3a199a583715576745132301),(0x58,0x5838,0x38898b3b3a199a583715576745132301),(0x68,0x6838,0x38898b3b3a199a583715576745132301)] [] []
    (by decide +kernel) ⟨d1741 lb,d1741 lb,d1738 lb,d1742 lb,d1742 lb,d1742 lb,d1742 lb,trivial⟩

private theorem d1583 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b353b3a199a583715576745132301 :=
  GapBounds.node lb full 0x8b353b3a199a583715576745132301 0 [(0x58,0,0x588b353b3a199a583715576745132301),(0x59,0,0x8b59353b3a199a583715576745132301),(0x89,0x58,0x8b59353b3a199a583715576745132301)] [] []
    (by decide +kernel) ⟨d1740 lb,d1738 lb,d1738 lb,trivial⟩

private theorem d1582 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x59353b3a199a583715576745132301 :=
  GapBounds.node lb full 0x59353b3a199a583715576745132301 0 [(0x8b,0,0x8b59353b3a199a583715576745132301),(0x9b,0,0x9b59353b3a199a583715576745132301)] [] [(5,8,11,true,[10]),(0x25,8,11,true,[10]),(0x45,8,11,true,[10]),(0x56,8,11,true,[10]),(0x58,8,8,false,[5]),(0x5b,8,8,false,[]),(0x89,24,9,true,[9]),(0x8a,8,11,false,[5])]
    (by decide +kernel) ⟨d1738 lb,d1739 lb,trivial⟩

private theorem d1581 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b9b393a199a583715576745132301 :=
  GapBounds.node lb full 0x8b9b393a199a583715576745132301 0 [] [(0x35,0,0x8b353b3a199a583715576745132301),(0x59,0x895939,0x8b353b3a199a583715576745132301)] [(0x38,9,9,false,[])]
    (by decide +kernel) trivial

private theorem d1580 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b8a393a199a583715576745132301 :=
  GapBounds.node lb full 0x9b8a393a199a583715576745132301 0 [(0x35,0x8978675645,0x9a4b34464a166a393868785614132301),(0x59,0x8978674534,0x9a4b34464a166a393868785614132301)] [] [(0x38,9,9,false,[]),(0x8b,25,25,true,[11])]
    (by decide +kernel) ⟨d1658 lb,d1658 lb,trivial⟩

private theorem d1579 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b8a393a199a583715576745132301 :=
  GapBounds.node lb full 0x8b8a393a199a583715576745132301 0 [(0x35,0x8978675645,0x9b9a34464a166a393868785614132301),(0x38,0,0x388b8a393a199a583715576745132301)] [] [(0x3b,9,9,false,[]),(0x9b,25,25,true,[11])]
    (by decide +kernel) ⟨d1661 lb,d1737 lb,trivial⟩

private theorem d1578 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b35393a199a583715576745132301 :=
  GapBounds.node lb full 0x9b35393a199a583715576745132301 0 [(0x8a,0x8978675645,0x9a4b34464a166a393868785614132301)] [(0x8b,0,0x8b353b3a199a583715576745132301)] [(0x58,9,9,false,[]),(0x5b,8,8,false,[])]
    (by decide +kernel) ⟨d1658 lb,trivial⟩

private theorem d1577 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b35393a199a583715576745132301 :=
  GapBounds.node lb full 0x5b35393a199a583715576745132301 0 [(0x8a,0x8978675645,0x9a6b34464a166a393868785614132301),(0xab,0,0xab5b35393a199a583715576745132301)] [] [(0x89,25,25,true,[9,10]),(0x8b,24,9,true,[11]),(0x9b,9,27,true,[11])]
    (by decide +kernel) ⟨d1660 lb,d1736 lb,trivial⟩

private theorem d1576 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x588b355b5a9a383715576745132301 :=
  GapBounds.node lb full 0x588b355b5a9a383715576745132301 0 [(0x19,0,0x588b355b5a199a383715576745132301)] [] [(0x15,8,11,true,[10]),(0x18,25,25,true,[10]),(0x59,8,11,true,[10]),(0x8a,8,11,false,[5])]
    (by decide +kernel) ⟨d1729 lb,trivial⟩

private theorem d1575 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8bab399b199a383715576745132301 :=
  GapBounds.node lb full 0x8bab399b199a383715576745132301 0 [] [(0x59,0x58,0x5b3aab355918893715576745132301),(0x5a,0x8959,0x8b355b5a199a383715576745132301)] [(0x58,9,26,true,[8]),(0x89,9,26,false,[]),(0x8a,24,9,false,[]),(0x9a,8,25,false,[])]
    (by decide +kernel) trivial

private theorem d1574 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b9a399b199a383715576745132301 :=
  GapBounds.node lb full 0x5b9a399b199a383715576745132301 0 [(0x8b,0xab8978675645,0x9a4b34464a166a393868785614132301),(0xab,0,0xab5b9a399b199a383715576745132301)] [] [(0x58,24,9,true,[8]),(0x59,9,9,false,[5]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1658 lb,d1735 lb,trivial⟩

private theorem d1573 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab59399b199a383715576745132301 :=
  GapBounds.node lb full 0xab59399b199a383715576745132301 0 [(0x89,0,0xab8959399b199a383715576745132301),(0x9b,0,0x9bab59399b199a383715576745132301)] [(0x8b,0x58,0x5b3aab355918893715576745132301)] [(0x58,9,9,false,[]),(0x5a,9,9,false,[5]),(0x8a,24,9,true,[10]),(0x9a,24,9,true,[8,10])]
    (by decide +kernel) ⟨d1733 lb,d1734 lb,trivial⟩

private theorem d1572 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8959399b199a383715576745132301 :=
  GapBounds.node lb full 0x8959399b199a383715576745132301 0 [(0xab,0,0xab8959399b199a383715576745132301)] [] [(0x58,9,9,false,[]),(0x5a,8,9,false,[5]),(0x5b,8,8,false,[]),(0x8a,11,11,true,[10]),(0x8b,24,9,true,[11])]
    (by decide +kernel) ⟨d1733 lb,trivial⟩

private theorem d1571 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585b9b8a199a383715576745132301 :=
  GapBounds.node lb full 0x585b9b8a199a383715576745132301 0 [(0x35,0,0x35585b9b8a199a383715576745132301)] [] [(5,0,18,true,[10]),(0x25,16,2,true,[10]),(0x39,11,11,true,[10]),(0x45,4,22,true,[10]),(0x56,20,6,true,[10]),(0x59,11,11,true,[10]),(0x8a,11,11,false,[9]),(0xab,11,11,false,[9])]
    (by decide +kernel) ⟨d1732 lb,trivial⟩

private theorem d1570 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x898b5b5a199a383715576745132301 :=
  GapBounds.node lb full 0x898b5b5a199a383715576745132301 0 [(8,0,0x8898b5b5a199a383715576745132301),(0x28,0x1202,0x8898b5b5a199a383715576745132301),(0x35,0x58,0x8b59355b5a199a383715576745132301),(0x38,0,0x38898b5b5a199a383715576745132301),(0x48,0x684838,0x38898b5b5a199a383715576745132301),(0x58,0x5838,0x38898b5b5a199a383715576745132301),(0x68,0x6838,0x38898b5b5a199a383715576745132301)] [] []
    (by decide +kernel) ⟨d1730 lb,d1730 lb,d1728 lb,d1731 lb,d1731 lb,d1731 lb,d1731 lb,trivial⟩

private theorem d1569 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b355b5a199a383715576745132301 :=
  GapBounds.node lb full 0x8b355b5a199a383715576745132301 0 [(0x58,0,0x588b355b5a199a383715576745132301),(0x59,0,0x8b59355b5a199a383715576745132301),(0x89,0x58,0x8b59355b5a199a383715576745132301)] [] []
    (by decide +kernel) ⟨d1729 lb,d1728 lb,d1728 lb,trivial⟩

private theorem d1568 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a355b5a199a383715576745132301 :=
  GapBounds.node lb full 0x8a355b5a199a383715576745132301 0 [(0x9b,0x89786745,0x9a6b34464a166a393868785614132301)] [] [(0x58,8,11,false,[5]),(0x59,8,11,false,[5]),(0x5b,8,8,false,[]),(0x89,9,9,false,[]),(0x8b,8,8,true,[11])]
    (by decide +kernel) ⟨d1660 lb,trivial⟩

private theorem d1567 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x59355b5a199a383715576745132301 :=
  GapBounds.node lb full 0x59355b5a199a383715576745132301 0 [(0x8b,0,0x8b59355b5a199a383715576745132301),(0x9b,0x89786745,0x6b46344b4a166a393868785614132301)] [] [(5,8,11,true,[10]),(0x25,8,11,true,[10]),(0x45,8,11,true,[10]),(0x56,8,11,true,[10]),(0x58,8,8,false,[5]),(0x5b,8,8,false,[]),(0x89,24,9,true,[9]),(0x8a,8,11,false,[5])]
    (by decide +kernel) ⟨d1728 lb,d1663 lb,trivial⟩

private theorem d1566 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a8b1aab8959383715576745132301 :=
  GapBounds.node lb full 0x8a8b1aab8959383715576745132301 0 [(8,0,0x88a8b1aab8959383715576745132301),(0x28,0x1202,0x88a8b1aab8959383715576745132301),(0x38,0x9a78675645,0x9b9a344b4a166a393868785614132301),(0x48,0x9a785634,0x9b9a344b4a166a393868785614132301),(0x58,0x9a78674534,0x9b9a344b4a166a393868785614132301),(0x68,0x9a78564534,0x9b9a344b4a166a393868785614132301)] [] []
    (by decide +kernel) ⟨d1727 lb,d1727 lb,d1664 lb,d1664 lb,d1664 lb,d1664 lb,trivial⟩

private theorem d1565 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x153b3a5a5989353715576745132301 :=
  GapBounds.node lb full 0x153b3a5a5989353715576745132301 0 [] [] [(3,11,11,true,[10]),(0x23,11,11,true,[10]),(0x34,11,11,true,[10]),(0x35,11,11,true,[10]),(0x36,11,11,true,[10]),(0x38,11,11,true,[10]),(0x5b,24,10,false,[]),(0xab,11,11,false,[3])]
    (by decide +kernel) trivial

private theorem d1564 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab5b155a5989353715576745132301 :=
  GapBounds.node lb full 0xab5b155a5989353715576745132301 0 [] [] [(5,24,10,true,[11]),(0x25,24,10,true,[11]),(0x3a,10,11,false,[5]),(0x3b,24,10,false,[5]),(0x45,24,10,true,[11]),(0x56,24,10,true,[11]),(0x58,24,10,true,[11])]
    (by decide +kernel) trivial

private theorem d1563 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab033a3989353715576745132301 :=
  GapBounds.node lb full 0x9bab033a3989353715576745132301 1 [] [] [(0x13,0,0,false,[1]),(0x18,8,9,true,[5]),(0x19,24,24,false,[]),(0x1a,10,11,true,[5]),(0x35,0,0,false,[]),(0x39,0,0,false,[]),(0x59,8,9,false,[8])]
    (by decide +kernel) trivial

private theorem d1562 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585b5a8a1889353715576745132301 :=
  GapBounds.node lb full 0x585b5a8a1889353715576745132301 0 [(0x39,0x5838,0x355b5a8a391889353715576745132301)] [] [(0x38,8,10,false,[]),(0x3b,8,26,true,[11]),(0x89,8,10,false,[8]),(0x8b,8,8,false,[]),(0x9b,8,26,true,[11])]
    (by decide +kernel) ⟨d1723 lb,trivial⟩

private theorem d1561 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585bab391889353715576745132301 :=
  GapBounds.node lb full 0x585bab391889353715576745132301 0 [(5,0xab8b584838231301,0x355b5a8a391889353715576745132301),(0x25,0xab8b58483823,0x355b5a8a391889353715576745132301),(0x35,0xab8b58,0x355b5a8a391889353715576745132301),(0x3a,0,0x585b3aab391889353715576745132301),(0x45,0xab8b584838,0x355b5a8a391889353715576745132301),(0x56,0xab8b5838,0x355b5a8a391889353715576745132301),(0x5a,0xab8b5838,0x355b5a8a391889353715576745132301)] [] [(0x38,8,9,false,[3]),(0x89,10,11,false,[5,10])]
    (by decide +kernel) ⟨d1723 lb,d1723 lb,d1723 lb,d1724 lb,d1723 lb,d1723 lb,d1723 lb,trivial⟩

private theorem d1560 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3aab391889353715576745132301 :=
  GapBounds.node lb full 0x9b3aab391889353715576745132301 0 [(0x59,0x9a,0x8b355b5a199a38353715576745132301),(0x89,0x9a7a695847251303,0x242b166b686a04488a9a784656341201),(0x8a,0,0x9b8a3aab391889353715576745132301),(0x9a,0x897a695847251303,0x242b166b686a04488a9a784656341201)] [] [(0x58,8,8,false,[]),(0x5a,8,8,true,[10])]
    (by decide +kernel) ⟨d1718 lb,d1640 lb,d1725 lb,d1640 lb,trivial⟩

private theorem d1559 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a3aab391889353715576745132301 :=
  GapBounds.node lb full 0x8a3aab391889353715576745132301 0 [(0x9b,0,0x9b8a3aab391889353715576745132301),(0xab,0,0xab8a3aab391889353715576745132301)] [] [(8,8,9,true,[5]),(0x28,8,9,true,[5]),(0x48,8,9,true,[5]),(0x58,8,8,false,[]),(0x59,8,9,false,[8]),(0x5a,8,9,false,[8]),(0x5b,8,9,false,[8]),(0x68,8,9,true,[5]),(0x8b,8,8,false,[8])]
    (by decide +kernel) ⟨d1725 lb,d1726 lb,trivial⟩

private theorem d1558 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3aab391889353715576745132301 :=
  GapBounds.node lb full 0x5b3aab391889353715576745132301 0 [(0x58,0,0x585b3aab391889353715576745132301),(0x59,0x9a,0x8b355b5a199a38353715576745132301)] [] [(0x5a,8,9,false,[]),(0x8a,8,9,false,[8])]
    (by decide +kernel) ⟨d1724 lb,d1718 lb,trivial⟩

private theorem d1557 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab8a391889353715576745132301 :=
  GapBounds.node lb full 0x5bab8a391889353715576745132301 0 [] [(0x38,0,0x5b3aab391889353715576745132301),(0x3a,0,0x5b3aab391889353715576745132301)] [(0x35,26,26,false,[]),(0x59,10,11,false,[8,10])]
    (by decide +kernel) trivial

private theorem d1556 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab8a391889353715576745132301 :=
  GapBounds.node lb full 0x3aab8a391889353715576745132301 0 [(0x9b,0x9a7a695847251303,0x242b166b686a04488a9a784656341201)] [(0x59,0x9b,0x5b3aab391889353715576745132301),(0x5b,0,0x5b3aab391889353715576745132301)] [(0x5a,8,8,true,[10])]
    (by decide +kernel) ⟨d1640 lb,trivial⟩

private theorem d1555 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b5a8a391889353715576745132301 :=
  GapBounds.node lb full 0x5b5a8a391889353715576745132301 0 [(0x35,0,0x355b5a8a391889353715576745132301),(0x38,0,0x5b5a388a391889353715576745132301),(0x58,0x5838,0x355b5a8a391889353715576745132301)] [] [(0x3b,8,9,false,[3]),(0x9b,10,11,false,[5,8])]
    (by decide +kernel) ⟨d1723 lb,d1722 lb,d1723 lb,trivial⟩

private theorem d1554 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab388a391889353715576745132301 :=
  GapBounds.node lb full 0xab388a391889353715576745132301 0 [(0x9b,0x9a7a69584735251303,0x26242b6b686a04488a9a784656341201)] [(0x59,0x9b8a,0x5b3aab391889353715576745132301),(0x5b,0,0x5b3aab391889353715576745132301)] [(0x58,8,8,false,[])]
    (by decide +kernel) ⟨d1641 lb,trivial⟩

private theorem d1553 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b388a391889353715576745132301 :=
  GapBounds.node lb full 0x8b388a391889353715576745132301 0 [] [] [(8,8,9,true,[5]),(0x28,8,9,true,[5]),(0x48,8,9,true,[5]),(0x59,8,9,false,[8]),(0x5a,8,9,false,[8]),(0x5b,8,9,false,[8]),(0x68,8,9,true,[5]),(0xab,8,27,true,[11])]
    (by decide +kernel) trivial

private theorem d1552 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a388a391889353715576745132301 :=
  GapBounds.node lb full 0x5a388a391889353715576745132301 0 [(0x5b,0,0x5b5a388a391889353715576745132301)] [] [(0x58,8,9,false,[]),(0x8b,8,9,false,[8])]
    (by decide +kernel) ⟨d1722 lb,trivial⟩

private theorem d1551 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab3a391889353715576745132301 :=
  GapBounds.node lb full 0x9bab3a391889353715576745132301 0 [] [] [(3,8,9,true,[5]),(0x23,8,9,true,[5]),(0x34,8,9,true,[5]),(0x36,8,9,true,[5]),(0x38,8,9,true,[5]),(0x3a,8,9,true,[5]),(0x58,8,8,false,[]),(0x59,8,9,false,[3]),(0x89,26,26,false,[])]
    (by decide +kernel) trivial

private theorem d1550 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab38391889353715576745132301 :=
  GapBounds.node lb full 0x9bab38391889353715576745132301 0 [] [] [(3,8,9,true,[5]),(0x23,8,9,true,[5]),(0x34,8,9,true,[5]),(0x36,8,9,true,[5]),(0x39,8,9,true,[5]),(0x3a,8,9,true,[5]),(0x58,8,8,false,[]),(0x59,8,9,false,[3]),(0x89,26,26,false,[3])]
    (by decide +kernel) trivial

private theorem d1549 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab8a38391889353715576745132301 :=
  GapBounds.node lb full 0xab8a38391889353715576745132301 0 [] [] [(3,26,26,true,[11]),(0x23,26,26,true,[11]),(0x34,26,26,true,[11]),(0x36,26,26,true,[11]),(0x38,26,26,true,[11]),(0x3a,26,26,true,[11]),(0x59,8,9,false,[3]),(0x5b,26,26,false,[3]),(0x9b,26,26,false,[3])]
    (by decide +kernel) trivial

private theorem d1548 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8bab9b199a38353715576745132301 :=
  GapBounds.node lb full 0x8bab9b199a38353715576745132301 0 [(0x3a,0x9a897a695847251303,0x2b166b686a4b04488a9a784656341201),(0x5a,0x897867564536241303,0x48242b6b686a04488a9a784656341201)] [(0x39,0x9a,0x9b3aab391889353715576745132301)] [(0x58,8,8,false,[3]),(0x8a,24,9,false,[9])]
    (by decide +kernel) ⟨d1639 lb,d1642 lb,trivial⟩

private theorem d1547 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab9b199a38353715576745132301 :=
  GapBounds.node lb full 0x5bab9b199a38353715576745132301 0 [(0x39,0,0x5bab399b199a38353715576745132301),(0x3a,0,0x5b3aab9b199a38353715576745132301)] [] [(0x58,9,9,true,[8]),(0x5a,25,25,true,[10]),(0x8a,9,10,false,[8])]
    (by decide +kernel) ⟨d1720 lb,d1721 lb,trivial⟩

private theorem d1546 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab9b199a38353715576745132301 :=
  GapBounds.node lb full 0x3aab9b199a38353715576745132301 0 [(0x5b,0,0x5b3aab9b199a38353715576745132301),(0x8b,0x9a897a695847251303,0x2b166b686a4b04488a9a784656341201)] [(0x5a,0xab9a8a6a56,0x5b3aab391889353715576745132301)] [(0x58,8,8,false,[]),(0x8a,9,10,true,[5])]
    (by decide +kernel) ⟨d1721 lb,d1639 lb,trivial⟩

private theorem d1545 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab399b199a38353715576745132301 :=
  GapBounds.node lb full 0xab399b199a38353715576745132301 0 [(0x5b,0,0x5bab399b199a38353715576745132301)] [(0x5a,0xab9a58,0x5b3aab391889353715576745132301),(0x8b,0x9a,0x9b3aab391889353715576745132301)] [(0x58,8,8,false,[]),(0x59,8,8,true,[9]),(0x89,9,9,false,[]),(0x8a,24,9,true,[10]),(0x9a,9,9,false,[9])]
    (by decide +kernel) ⟨d1720 lb,trivial⟩

private theorem d1544 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a399b199a38353715576745132301 :=
  GapBounds.node lb full 0x9a399b199a38353715576745132301 0 [] [] [(0x58,8,8,false,[]),(0x59,8,8,true,[9]),(0x5a,8,9,false,[9]),(0x5b,8,9,false,[9]),(0x89,8,8,false,[8]),(0x8b,24,9,true,[11]),(0x9b,8,8,false,[])]
    (by decide +kernel) trivial

private theorem d1543 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b898a199a38353715576745132301 :=
  GapBounds.node lb full 0x9b898a199a38353715576745132301 0 [] [] [(0x38,24,9,true,[10]),(0x39,11,11,true,[10]),(0x58,8,8,false,[3]),(0x5a,11,11,false,[9]),(0x5b,9,10,false,[8]),(0xab,11,11,false,[9])]
    (by decide +kernel) trivial

private theorem d1542 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b5b5a199a38353715576745132301 :=
  GapBounds.node lb full 0x8b5b5a199a38353715576745132301 0 [(0x35,0,0x8b355b5a199a38353715576745132301),(0x89,0,0x898b5b5a199a38353715576745132301)] [] []
    (by decide +kernel) ⟨d1718 lb,d1719 lb,trivial⟩

private theorem d1541 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355b5a199a38353715576745132301 :=
  GapBounds.node lb full 0x355b5a199a38353715576745132301 0 [(0x8b,0,0x8b355b5a199a38353715576745132301)] [] [(0x58,11,11,false,[]),(0x59,8,9,false,[5]),(0x5b,8,8,false,[]),(0x89,9,9,false,[]),(0x9b,8,25,true,[11])]
    (by decide +kernel) ⟨d1718 lb,trivial⟩

private theorem d1540 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x35373b177bab597989671545132301 :=
  GapBounds.node lb full 0x35373b177bab597989671545132301 0 [(3,0,0x335373b177bab597989671545132301),(0x23,0x1202,0x335373b177bab597989671545132301),(0x34,0x231202,0x335373b177bab597989671545132301),(0x36,0x231202,0x335373b177bab597989671545132301),(0x38,0x231202,0x335373b177bab597989671545132301),(0x3a,0x231202,0x335373b177bab597989671545132301),(0x57,0,0x5b355713373bab397989671545132301)] [] []
    (by decide +kernel) ⟨d1717 lb,d1717 lb,d1717 lb,d1717 lb,d1717 lb,d1717 lb,d1714 lb,trivial⟩

private theorem d1539 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3515573b5bab597989671545132301 :=
  GapBounds.node lb full 0x3515573b5bab597989671545132301 0 [] [(0x57,0,0x5b5737177bab397989671545132301)] [(0x37,0,1,false,[0])]
    (by decide +kernel) trivial

private theorem d1538 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x37355b177bab397989671545132301 :=
  GapBounds.node lb full 0x37355b177bab397989671545132301 0 [(3,0,0x337355b177bab397989671545132301),(0x23,0x1202,0x337355b177bab397989671545132301),(0x34,0x231202,0x337355b177bab397989671545132301),(0x36,0x231202,0x337355b177bab397989671545132301),(0x38,0x231202,0x337355b177bab397989671545132301),(0x3a,0x231202,0x337355b177bab397989671545132301),(0x57,0,0x5b355713373bab397989671545132301)] [] []
    (by decide +kernel) ⟨d1716 lb,d1716 lb,d1716 lb,d1716 lb,d1716 lb,d1716 lb,d1714 lb,trivial⟩

private theorem d1537 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355b37177bab397989671545132301 :=
  GapBounds.node lb full 0x355b37177bab397989671545132301 0 [(3,0,0x3355b37177bab397989671545132301),(0x23,0x1202,0x3355b37177bab397989671545132301),(0x34,0x231202,0x3355b37177bab397989671545132301),(0x36,0x231202,0x3355b37177bab397989671545132301),(0x38,0x231202,0x3355b37177bab397989671545132301),(0x3a,0x231202,0x3355b37177bab397989671545132301),(0x57,0,0x5b355713373bab397989671545132301)] [] []
    (by decide +kernel) ⟨d1715 lb,d1715 lb,d1715 lb,d1715 lb,d1715 lb,d1715 lb,d1714 lb,trivial⟩

private theorem d1536 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b5737177bab397989671545132301 :=
  GapBounds.node lb full 0x5b5737177bab397989671545132301 0 [(0x35,0,0x5b355713373bab397989671545132301)] [] []
    (by decide +kernel) ⟨d1714 lb,trivial⟩

private theorem d1535 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355b13373bab397989671545132301 :=
  GapBounds.node lb full 0x355b13373bab397989671545132301 0 [] [(0x57,0,0x5b5737177bab397989671545132301)] [(0x37,0,1,false,[0])]
    (by decide +kernel) trivial

private theorem d1534 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355713373bab397989671545132301 :=
  GapBounds.node lb full 0x355713373bab397989671545132301 0 [(0x5b,0,0x5b355713373bab397989671545132301)] [(3,0x9b8a6a4a231301,0x5b3aab353918893715576745132301),(0x23,0x9b8a6a4a23,0x5b3aab353918893715576745132301),(0x34,0x9b8a6a4a,0x5b3aab353918893715576745132301),(0x36,0x9b8a6a4a,0x5b3aab353918893715576745132301),(0x38,0x9b8a6a4a,0x5b3aab353918893715576745132301),(0x3a,0x9b8a6a4a,0x5b3aab353918893715576745132301)] []
    (by decide +kernel) ⟨d1714 lb,trivial⟩

private theorem d1533 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b9b8a4b4a6a166968785614132301 :=
  GapBounds.node lb full 0x8b9b8a4b4a6a166968785614132301 0 [] [] [(0x89,20,9,false,[])]
    (by decide +kernel) trivial

private theorem d1532 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b9b8a4b4a6a166968785614132301 :=
  GapBounds.node lb full 0x3b9b8a4b4a6a166968785614132301 0 [] [] [(0x38,16,16,true,[8]),(0x39,16,16,false,[]),(0x89,20,9,false,[])]
    (by decide +kernel) trivial

private theorem d1531 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab3b39494a6a166968785614132301 :=
  GapBounds.node lb full 0xab3b39494a6a166968785614132301 0 [] [(0x8a,0x9a8a78,0x5b5737177bab397989671545132301)] [(0x4a,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1530 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b3b39494a6a166968785614132301 :=
  GapBounds.node lb full 0x8b3b39494a6a166968785614132301 0 [] [(0x8a,0x9a8a78,0x5b5737177bab397989671545132301)] [(0x48,4,21,false,[])]
    (by decide +kernel) trivial

private theorem d1529 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a3b39494a6a166968785614132301 :=
  GapBounds.node lb full 0x8a3b39494a6a166968785614132301 0 [] [(0x8b,0x9a8a78,0x5b5737177bab397989671545132301)] [(0x48,21,21,false,[]),(0x4b,16,16,false,[])]
    (by decide +kernel) trivial

private theorem d1528 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab466b4a49166968785614132301 :=
  GapBounds.node lb full 0x9bab466b4a49166968785614132301 0 [(0x38,0,0x9bab466b4a4916693868785614132301),(0x39,0,0x3bab466b4a3949166968785614132301),(0x89,0x382705,0x3bab466b4a3949166968785614132301)] [] [(0x6a,4,9,false,[6]),(0x9a,20,20,false,[])]
    (by decide +kernel) ⟨d1684 lb,d1712 lb,d1712 lb,trivial⟩

private theorem d1527 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab466b4a49166968785614132301 :=
  GapBounds.node lb full 0x3bab466b4a49166968785614132301 0 [(0x39,0,0x3bab466b4a3949166968785614132301),(0x89,0x382705,0x8bab466b4a3949166968785614132301)] [(0x38,0x78684535,0x5b3aab355918893715576745132301)] [(0x36,16,16,false,[]),(0x3a,16,16,false,[]),(0x6a,4,9,false,[6])]
    (by decide +kernel) ⟨d1712 lb,d1713 lb,trivial⟩

private theorem d1526 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9b4aab4649166968785614132301 :=
  GapBounds.node lb full 0x9a9b4aab4649166968785614132301 0 [(0x38,0,0x9a9b4aab464916693868785614132301)] [] [(0x69,10,10,false,[]),(0x6a,4,26,false,[])]
    (by decide +kernel) ⟨d1676 lb,trivial⟩

private theorem d1525 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8bab6b4a3949166968785614132301 :=
  GapBounds.node lb full 0x8bab6b4a3949166968785614132301 0 [(0x46,0,0x8bab466b4a3949166968785614132301)] [(0x38,0x9a785634,0x8b5b5a199a38353715576745132301)] [(0x3a,16,10,false,[4]),(0x8a,21,21,false,[])]
    (by decide +kernel) ⟨d1713 lb,trivial⟩

private theorem d1524 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab6b4a3949166968785614132301 :=
  GapBounds.node lb full 0x3bab6b4a3949166968785614132301 0 [(0x46,0,0x3bab466b4a3949166968785614132301)] [(0x38,0x9a785634,0x8b5b5a199a38353715576745132301)] [(0x3a,16,10,false,[4])]
    (by decide +kernel) ⟨d1712 lb,trivial⟩

private theorem d1523 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab466b4a3949166968785614132301 :=
  GapBounds.node lb full 0xab466b4a3949166968785614132301 0 [(0x38,0,0xab466b4a394916693868785614132301),(0x3b,0,0x3bab466b4a3949166968785614132301),(0x8b,0,0x8bab466b4a3949166968785614132301)] [] [(0x36,16,16,false,[]),(0x3a,16,10,false,[]),(0x6a,4,9,false,[6])]
    (by decide +kernel) ⟨d1672 lb,d1712 lb,d1713 lb,trivial⟩

private theorem d1522 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x49464b133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x49464b133b3a9a3868785614132301 0 [(0x36,0,0x4946344b133b3a9a3868785614132301)] [] [(0x39,9,9,false,[3]),(0x69,9,9,false,[]),(0x6b,5,6,false,[5]),(0xab,5,6,false,[5])]
    (by decide +kernel) ⟨d1711 lb,trivial⟩

private theorem d1521 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4464b133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x4464b133b3a9a3868785614132301 2 [(0x36,0,0x446344b133b3a9a3868785614132301)] [] [(0x34,0,0,false,[3]),(0x46,0,0,false,[]),(0x6b,5,6,false,[5]),(0xab,5,6,false,[5])]
    (by decide +kernel) ⟨d1710 lb,trivial⟩

private theorem d1520 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b344b133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x6b344b133b3a9a3868785614132301 0 [] [] [(0x35,4,11,true,[10]),(0x36,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x46,5,6,false,[4,5])]
    (by decide +kernel) trivial

private theorem d1519 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46344b133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x46344b133b3a9a3868785614132301 0 [(4,0,0x446344b133b3a9a3868785614132301),(0x24,0x1202,0x446344b133b3a9a3868785614132301),(0x49,0,0x4946344b133b3a9a3868785614132301)] [] [(0x34,4,11,true,[10]),(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x6a,4,11,false,[3]),(0x6b,5,6,false,[4,5]),(0xab,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1710 lb,d1710 lb,d1711 lb,trivial⟩

private theorem d1518 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x464b36133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x464b36133b3a9a3868785614132301 0 [(0x49,0,0x49464b36133b3a9a3868785614132301)] [] [(3,4,11,true,[10]),(0x23,4,11,true,[10]),(0x34,4,11,true,[10]),(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x6a,4,11,false,[3]),(0x6b,5,6,false,[3,5]),(0xab,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1709 lb,trivial⟩

private theorem d1517 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b4636133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x6b4636133b3a9a3868785614132301 0 [] [] [(3,4,11,true,[10]),(0x23,4,11,true,[10]),(0x34,20,20,false,[]),(0x35,4,11,true,[10]),(0x36,20,20,false,[3]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x46,4,25,true,[10])]
    (by decide +kernel) trivial

private theorem d1516 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b344613363a9a3868785614132301 :=
  GapBounds.node lb full 0x6b344613363a9a3868785614132301 0 [] [(3,0x786845231301,0x8b353b3a199a583715576745132301),(0x23,0x78684523,0x8b353b3a199a583715576745132301),(0x35,0x786845,0x8b353b3a199a583715576745132301),(0x36,0x786845,0x8b353b3a199a583715576745132301),(0x37,0x786845,0x8b353b3a199a583715576745132301),(0x39,0x786845,0x8b353b3a199a583715576745132301)] []
    (by decide +kernel) trivial

private theorem d1515 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6a344613363a9a3868785614132301 :=
  GapBounds.node lb full 0x6a344613363a9a3868785614132301 0 [(3,0x6946231301,0x9a343b3a4a4916693868785614132301),(0x23,0x694623,0x9a343b3a4a4916693868785614132301),(0x35,0x6946,0x9a343b3a4a4916693868785614132301),(0x37,0x6946,0x9a343b3a4a4916693868785614132301),(0x39,0x6946,0x9a343b3a4a4916693868785614132301),(0x3b,0x6946,0x9a343b3a4a4916693868785614132301)] [] [(0x46,20,20,true,[6]),(0x4b,11,11,false,[4]),(0x6b,4,4,true,[11])]
    (by decide +kernel) ⟨d1680 lb,d1680 lb,d1680 lb,d1680 lb,d1680 lb,d1680 lb,trivial⟩

private theorem d1514 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b6b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x4b6b3b13363a9a3868785614132301 0 [(0x46,0,0x6b464b3b13363a9a3868785614132301)] [] [(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10])]
    (by decide +kernel) ⟨d1707 lb,trivial⟩

private theorem d1513 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x466b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x466b3b13363a9a3868785614132301 0 [(4,0x6b,0x4464b3b13363a9a3868785614132301),(0x24,0x6b1202,0x4464b3b13363a9a3868785614132301),(0x49,0,0x49466b3b13363a9a3868785614132301),(0x6b,0,0x6b464b3b13363a9a3868785614132301)] [] [(0x34,4,11,true,[10]),(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x6a,4,11,false,[3]),(0xab,4,11,false,[3])]
    (by decide +kernel) ⟨d1705 lb,d1705 lb,d1708 lb,d1707 lb,trivial⟩

private theorem d1512 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab4b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0xab4b3b13363a9a3868785614132301 0 [(0x35,0,0xab4b353b13363a9a3868785614132301),(0x37,0x57,0xab4b353b13363a9a3868785614132301),(0x39,0,0xab4b393b13363a9a3868785614132301)] [] [(0x46,4,11,false,[3]),(0x4a,25,25,false,[]),(0x6a,21,21,true,[10])]
    (by decide +kernel) ⟨d1699 lb,d1699 lb,d1701 lb,trivial⟩

private theorem d1511 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b4b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x6b4b3b13363a9a3868785614132301 0 [(0x35,0,0x6b4b353b13363a9a3868785614132301),(0x37,0x57,0x6b4b353b13363a9a3868785614132301),(0x39,0,0x6b4b393b13363a9a3868785614132301),(0x46,0,0x6b464b3b13363a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d1698 lb,d1698 lb,d1700 lb,d1707 lb,trivial⟩

private theorem d1510 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x464b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x464b3b13363a9a3868785614132301 0 [(4,0,0x4464b3b13363a9a3868785614132301),(0x24,0x1202,0x4464b3b13363a9a3868785614132301),(0x49,0,0x49464b3b13363a9a3868785614132301),(0x6b,0,0x6b464b3b13363a9a3868785614132301)] [] [(0x34,4,11,true,[10]),(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x6a,4,11,false,[3]),(0xab,4,11,false,[3])]
    (by decide +kernel) ⟨d1705 lb,d1705 lb,d1706 lb,d1707 lb,trivial⟩

private theorem d1509 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b463b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x4b463b13363a9a3868785614132301 0 [(4,0,0x44b463b13363a9a3868785614132301),(0x24,0x1202,0x44b463b13363a9a3868785614132301),(0x49,0,0x494b463b13363a9a3868785614132301),(0xab,0,0xab4b463b13363a9a3868785614132301)] [] [(0x34,11,11,true,[6]),(0x35,11,11,true,[6]),(0x37,11,11,true,[6]),(0x39,11,11,true,[6]),(0x6a,11,11,false,[3]),(0x6b,11,11,false,[3])]
    (by decide +kernel) ⟨d1702 lb,d1702 lb,d1703 lb,d1704 lb,trivial⟩

private theorem d1508 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b393b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x4b393b13363a9a3868785614132301 0 [(0x6b,0,0x6b4b393b13363a9a3868785614132301),(0xab,0,0xab4b393b13363a9a3868785614132301)] [] [(0x46,4,11,true,[10]),(0x49,4,21,false,[4]),(0x69,9,10,false,[6])]
    (by decide +kernel) ⟨d1700 lb,d1701 lb,trivial⟩

private theorem d1507 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b353b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x4b353b13363a9a3868785614132301 0 [(0x6b,0,0x6b4b353b13363a9a3868785614132301),(0xab,0,0xab4b353b13363a9a3868785614132301)] [] [(0x45,20,5,true,[11]),(0x46,4,11,true,[10]),(0x56,5,6,false,[5])]
    (by decide +kernel) ⟨d1698 lb,d1699 lb,trivial⟩

private theorem d1506 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a343b3a4a49693868785614132301 :=
  GapBounds.node lb full 0x9a343b3a4a49693868785614132301 0 [(0x16,0,0x9a343b3a4a4916693868785614132301)] [] [(0x49,20,20,false,[]),(0x4b,10,10,false,[]),(0x9b,26,26,true,[11])]
    (by decide +kernel) ⟨d1680 lb,trivial⟩

private theorem d1505 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b133b3a4a49693868785614132301 :=
  GapBounds.node lb full 0x9b133b3a4a49693868785614132301 0 [] [(0x36,0x8979695949,0x8b353b3a199a583715576745132301)] [(0x39,4,25,false,[])]
    (by decide +kernel) trivial

private theorem d1504 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a133b3a4a49693868785614132301 :=
  GapBounds.node lb full 0x9a133b3a4a49693868785614132301 0 [(0x36,0x9b,0x9a4b34464a166a393868785614132301)] [] [(0x39,20,20,true,[9]),(0x3b,4,4,false,[]),(0x9b,26,26,true,[11])]
    (by decide +kernel) ⟨d1658 lb,trivial⟩

private theorem d1503 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x33b3a4a3949693868785614132301 :=
  GapBounds.node lb full 0x33b3a4a3949693868785614132301 1 [(0x16,0xab9a231301,0x9a4b34464a166a393868785614132301)] [] [(0x3b,0,0,false,[])]
    (by decide +kernel) ⟨d1658 lb,trivial⟩

private theorem d1502 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab344b3a3949693868785614132301 :=
  GapBounds.node lb full 0xab344b3a3949693868785614132301 0 [] [] [(0x16,16,4,true,[11]),(0x4a,10,11,false,[4])]
    (by decide +kernel) trivial

private theorem d1501 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6946363bab16693868785614132301 :=
  GapBounds.node lb full 0x6946363bab16693868785614132301 0 [(0x46,0,0x694946363bab16693868785614132301)] [] [(3,4,9,true,[11]),(0x23,4,9,true,[11]),(0x34,20,20,false,[]),(0x35,4,9,true,[11]),(0x36,20,20,false,[3]),(0x37,4,9,true,[11]),(0x3a,4,9,true,[11])]
    (by decide +kernel) ⟨d1697 lb,trivial⟩

private theorem d1500 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4946363bab16693868785614132301 :=
  GapBounds.node lb full 0x4946363bab16693868785614132301 0 [(0x4a,0,0x4a4946363bab16693868785614132301),(0x69,0,0x694946363bab16693868785614132301)] [] [(3,4,9,true,[11]),(0x23,4,9,true,[11]),(0x34,4,9,true,[11]),(0x35,4,9,true,[11]),(0x37,4,9,true,[11]),(0x3a,4,9,true,[11]),(0x6b,4,9,false,[3]),(0x9b,4,9,false,[3])]
    (by decide +kernel) ⟨d1696 lb,d1697 lb,trivial⟩

private theorem d1499 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab9b4b4a6a16693868785614132301 :=
  GapBounds.node lb full 0xab9b4b4a6a16693868785614132301 0 [] [] [(0x39,16,9,false,[]),(0x3a,16,16,true,[10]),(0x9a,20,20,false,[])]
    (by decide +kernel) trivial

private theorem d1498 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b9b4b4a6a16693868785614132301 :=
  GapBounds.node lb full 0x3b9b4b4a6a16693868785614132301 0 [] [] [(0x39,16,9,false,[])]
    (by decide +kernel) trivial

private theorem d1497 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab4b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0xab4b3b3a6a16693868785614132301 0 [(0x36,0,0xab4b363b3a6a16693868785614132301),(0x49,0,0xab494b3b3a6a16693868785614132301)] [] [(0x4a,26,26,false,[]),(0x9a,20,20,true,[10])]
    (by decide +kernel) ⟨d1691 lb,d1695 lb,trivial⟩

private theorem d1496 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b4b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x9b4b3b3a6a16693868785614132301 0 [(0x36,0xab89786756,0x5a343a3b7b177a397989674514132301)] [(0x49,0x8979694513,0x588b353b3a9a583715576745132301)] []
    (by decide +kernel) ⟨d1643 lb,trivial⟩

private theorem d1495 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x494b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x494b3b3a6a16693868785614132301 0 [(0x34,0,0x34494b3b3a6a16693868785614132301),(0x36,0,0x494b363b3a6a16693868785614132301),(0x46,0,0x46494b3b3a6a16693868785614132301),(0x9a,0,0x9a494b3b3a6a16693868785614132301),(0xab,0,0xab494b3b3a6a16693868785614132301)] [(0x9b,0x8979694513,0x588b353b3a9a583715576745132301)] []
    (by decide +kernel) ⟨d1692 lb,d1690 lb,d1693 lb,d1694 lb,d1695 lb,trivial⟩

private theorem d1494 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x4b363b3a6a16693868785614132301 0 [(0x49,0,0x494b363b3a6a16693868785614132301),(0x69,0x69492705,0x9b46363b3a6a16693868785614132301),(0x9b,0xab89786756,0x5a343a3b7b177a397989674514132301),(0xab,0,0xab4b363b3a6a16693868785614132301)] [] [(0x46,20,10,true,[11])]
    (by decide +kernel) ⟨d1690 lb,d1689 lb,d1643 lb,d1691 lb,trivial⟩

private theorem d1493 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x46363b3a6a16693868785614132301 0 [(0x45,0,0x4546363b3a6a16693868785614132301),(0x47,0,0x4546363b3a6a16693868785614132301),(0x9b,0,0x9b46363b3a6a16693868785614132301)] [] [(0x49,4,4,false,[4]),(0x4b,4,4,false,[])]
    (by decide +kernel) ⟨d1688 lb,d1688 lb,d1689 lb,trivial⟩

private theorem d1492 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3b343a6a16693868785614132301 :=
  GapBounds.node lb full 0x9b3b343a6a16693868785614132301 0 [] [] [(3,25,25,true,[11]),(0x23,25,25,true,[11]),(0x35,25,25,true,[11]),(0x36,25,25,true,[11]),(0x37,25,25,true,[11]),(0x39,25,25,true,[11]),(0x4b,25,25,false,[3]),(0xab,25,25,false,[3])]
    (by decide +kernel) trivial

private theorem d1491 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x339343a6a16693868785614132301 :=
  GapBounds.node lb full 0x339343a6a16693868785614132301 2 [] [] [(0x3b,0,0,false,[3])]
    (by decide +kernel) trivial

private theorem d1490 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab6b4a4916693868785614132301 :=
  GapBounds.node lb full 0x9bab6b4a4916693868785614132301 0 [(0x3a,0,0x9b3aab6b4a4916693868785614132301),(0x46,0,0x9bab466b4a4916693868785614132301)] [(0x39,0x9a785634,0x8b5b5a199a38353715576745132301)] [(0x9a,20,20,false,[])]
    (by decide +kernel) ⟨d1687 lb,d1684 lb,trivial⟩

private theorem d1489 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab6b4a4916693868785614132301 :=
  GapBounds.node lb full 0x3aab6b4a4916693868785614132301 0 [(0x34,0,0x343aab6b4a4916693868785614132301),(0x36,0x46,0x343aab6b4a4916693868785614132301),(0x46,0,0x3aab466b4a4916693868785614132301),(0x9a,0,0x9a3aab6b4a4916693868785614132301),(0x9b,0,0x9b3aab6b4a4916693868785614132301)] [(0xab,0x9a897969453513,0x588b355b5a9a383715576745132301)] []
    (by decide +kernel) ⟨d1685 lb,d1685 lb,d1683 lb,d1686 lb,d1687 lb,trivial⟩

private theorem d1488 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab466b4a4916693868785614132301 :=
  GapBounds.node lb full 0xab466b4a4916693868785614132301 0 [(0x39,0,0xab466b4a394916693868785614132301),(0x3a,0,0x3aab466b4a4916693868785614132301),(0x9b,0,0x9bab466b4a4916693868785614132301)] [(0x3b,0x78684535,0x5b3aab355918893715576745132301)] [(0x36,4,9,false,[]),(0x6a,4,9,false,[6])]
    (by decide +kernel) ⟨d1672 lb,d1683 lb,d1684 lb,trivial⟩

private theorem d1487 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab6b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0xab6b3a4a4916693868785614132301 0 [] [(0x36,0x9a8979695949,0x8b355b5a199a383715576745132301),(0x3a,0x9a897969453513,0x588b355b5a9a383715576745132301),(0x46,0x9a8979694535,0x8b355b5a199a383715576745132301)] []
    (by decide +kernel) trivial

private theorem d1486 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a6b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x9a6b3a4a4916693868785614132301 0 [(0x36,0x9b46,0x9a6b34464a166a393868785614132301),(0x46,0,0x9a466b3a4a4916693868785614132301)] [(0x3b,0x9b786845,0x5b5a8a391889353715576745132301)] [(0x39,20,20,false,[]),(0x9b,20,20,true,[11])]
    (by decide +kernel) ⟨d1660 lb,d1682 lb,trivial⟩

private theorem d1485 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x466b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x466b3a4a4916693868785614132301 0 [(0x3b,0,0x466b3b3a4a4916693868785614132301),(0x9a,0,0x9a466b3a4a4916693868785614132301)] [(0xab,0x9a8979694535,0x8b355b5a199a383715576745132301)] [(0x36,10,10,false,[3]),(0x6b,10,10,false,[])]
    (by decide +kernel) ⟨d1681 lb,d1682 lb,trivial⟩

private theorem d1484 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x366b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x366b3a4a4916693868785614132301 0 [(0x6b,0x231202,0x6b03363a4a4916693868785614132301),(0x9a,0x9b46,0x9a6b34464a166a393868785614132301)] [(0xab,0x9a8979695949,0x8b355b5a199a383715576745132301)] []
    (by decide +kernel) ⟨d1677 lb,d1660 lb,trivial⟩

private theorem d1483 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x9b3b3a4a4916693868785614132301 0 [] [(0x34,0x8979695949,0x8b353b3a199a583715576745132301),(0x36,0x8979695949,0x8b353b3a199a583715576745132301),(0x69,0x897969594913,0x588b353b3a9a583715576745132301)] []
    (by decide +kernel) trivial

private theorem d1482 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a3b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x9a3b3a4a4916693868785614132301 0 [(0x34,0,0x9a343b3a4a4916693868785614132301),(0x36,0x9b,0x9a4b34464a166a393868785614132301)] [(0x6b,0x9b786845,0x5b5a8a391889353715576745132301)] [(0x69,20,20,true,[9]),(0x9b,26,26,true,[11])]
    (by decide +kernel) ⟨d1680 lb,d1658 lb,trivial⟩

private theorem d1481 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b3b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x6b3b3a4a4916693868785614132301 0 [(0x34,0xab6a4a231202,0x3363bab464916693868785614132301),(0x36,0x231202,0x6b03363a4a4916693868785614132301),(0x46,0,0x466b3b3a4a4916693868785614132301)] [(0x9a,0x9b786845,0x5b5a8a391889353715576745132301),(0x9b,0x897969594913,0x588b353b3a9a583715576745132301),(0xab,0x9a897969453513,0x588b355b5a9a383715576745132301)] []
    (by decide +kernel) ⟨d1674 lb,d1677 lb,d1681 lb,trivial⟩

private theorem d1480 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x363b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x363b3a4a4916693868785614132301 0 [(0x6b,0x231202,0x6b03363a4a4916693868785614132301),(0x9a,0x9b,0x9a4b34464a166a393868785614132301)] [(0x9b,0x8979695949,0x8b353b3a199a583715576745132301)] []
    (by decide +kernel) ⟨d1677 lb,d1658 lb,trivial⟩

private theorem d1479 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x343b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x343b3a4a4916693868785614132301 0 [(0x6b,0xab6a4a231202,0x3363bab464916693868785614132301),(0x9a,0,0x9a343b3a4a4916693868785614132301)] [(0x9b,0x8979695949,0x8b353b3a199a583715576745132301)] [(0x46,4,4,false,[4]),(0x4b,10,10,false,[])]
    (by decide +kernel) ⟨d1674 lb,d1680 lb,trivial⟩

private theorem d1478 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a363a4a4916693868785614132301 :=
  GapBounds.node lb full 0x9a363a4a4916693868785614132301 0 [(0x6b,0x9a,0x6b363a4a394916693868785614132301),(0x9b,0,0x9b9a363a4a4916693868785614132301)] [(3,0x78685848231301,0x5a388a391889353715576745132301),(0x23,0x7868584823,0x5a388a391889353715576745132301),(0x34,0x78685848,0x5a388a391889353715576745132301),(0x35,0x78685848,0x5a388a391889353715576745132301),(0x37,0x78685848,0x5a388a391889353715576745132301),(0x3b,0x78685848,0x5a388a391889353715576745132301)] [(0x69,20,20,true,[9])]
    (by decide +kernel) ⟨d1671 lb,d1679 lb,trivial⟩

private theorem d1477 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b363a4a4916693868785614132301 :=
  GapBounds.node lb full 0x6b363a4a4916693868785614132301 0 [(3,0,0x6b03363a4a4916693868785614132301),(0x23,0x1202,0x6b03363a4a4916693868785614132301),(0x34,0x231202,0x6b03363a4a4916693868785614132301),(0x35,0x231202,0x6b03363a4a4916693868785614132301),(0x36,0x231202,0x6b03363a4a4916693868785614132301),(0x37,0x231202,0x6b03363a4a4916693868785614132301),(0x46,0,0x466b363a4a4916693868785614132301),(0x9a,0x9a,0x6b363a4a394916693868785614132301)] [(0x9b,0x9a8a7a6a4535,0x585bab353918893715576745132301),(0xab,0x8a7a6a4535,0x585bab355918893715576745132301)] []
    (by decide +kernel) ⟨d1677 lb,d1677 lb,d1677 lb,d1677 lb,d1677 lb,d1677 lb,d1678 lb,d1671 lb,trivial⟩

private theorem d1476 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3363a4a4916693868785614132301 :=
  GapBounds.node lb full 0x3363a4a4916693868785614132301 2 [(0x6b,0,0x6b03363a4a4916693868785614132301)] [(0x9a,0x78685848231301,0x5a388a391889353715576745132301)] [(0x36,0,0,false,[]),(0x3b,0,0,false,[3])]
    (by decide +kernel) ⟨d1677 lb,trivial⟩

private theorem d1475 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b4aab464916693868785614132301 :=
  GapBounds.node lb full 0x9b4aab464916693868785614132301 0 [(0x9a,0,0x9a9b4aab464916693868785614132301)] [(0x3a,0x897969594939,0x8b353b3a199a583715576745132301)] [(0x36,4,9,false,[]),(0x39,4,9,true,[9]),(0x69,4,26,false,[]),(0x6a,10,10,false,[])]
    (by decide +kernel) ⟨d1676 lb,trivial⟩

private theorem d1474 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a4aab464916693868785614132301 :=
  GapBounds.node lb full 0x3a4aab464916693868785614132301 0 [(0x9a,0,0x9a3a4aab464916693868785614132301)] [(0x9b,0x897969594939,0x8b353b3a199a583715576745132301)] [(0x36,10,10,false,[]),(0x3b,10,10,false,[3]),(0x6a,20,20,true,[9,10]),(0x6b,4,26,true,[11]),(0xab,4,9,true,[11])]
    (by decide +kernel) ⟨d1675 lb,trivial⟩

private theorem d1473 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x363bab464916693868785614132301 :=
  GapBounds.node lb full 0x363bab464916693868785614132301 0 [(3,0,0x3363bab464916693868785614132301),(0x23,0x1202,0x3363bab464916693868785614132301),(0x35,0x231202,0x3363bab464916693868785614132301),(0x37,0x231202,0x3363bab464916693868785614132301),(0x3a,0x231202,0x3363bab464916693868785614132301)] [] [(0x34,4,9,true,[11]),(0x4a,4,9,true,[11]),(0x69,10,11,false,[3,10]),(0x6b,4,9,false,[4]),(0x9b,4,9,false,[4])]
    (by decide +kernel) ⟨d1674 lb,d1674 lb,d1674 lb,d1674 lb,d1674 lb,trivial⟩

private theorem d1472 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab6b4a394916693868785614132301 :=
  GapBounds.node lb full 0xab6b4a394916693868785614132301 0 [(0x3a,0,0x3aab6b4a394916693868785614132301),(0x46,0,0xab466b4a394916693868785614132301)] [(0x3b,0x9a785634,0x8b5b5a199a38353715576745132301)] []
    (by decide +kernel) ⟨d1673 lb,d1672 lb,trivial⟩

private theorem d1471 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x466b4a394916693868785614132301 :=
  GapBounds.node lb full 0x466b4a394916693868785614132301 0 [(0xab,0,0xab466b4a394916693868785614132301)] [(0x3a,0xab9b8a7a584838,0x5b3aab391889353715576745132301),(0x3b,0x9b8a7a584838,0x5b3aab391889353715576745132301)] [(0x36,4,9,false,[]),(0x6a,11,11,false,[]),(0x6b,10,10,false,[])]
    (by decide +kernel) ⟨d1672 lb,trivial⟩

private theorem d1470 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b3a4a394916693868785614132301 :=
  GapBounds.node lb full 0x3b3a4a394916693868785614132301 0 [(3,0xab9a231301,0x9a4b34464a166a393868785614132301),(0x23,0xab9a23,0x9a4b34464a166a393868785614132301),(0x34,0xab9a,0x9a4b34464a166a393868785614132301),(0x35,0xab9a,0x9a4b34464a166a393868785614132301),(0x36,0xab9a,0x9a4b34464a166a393868785614132301),(0x37,0xab9a,0x9a4b34464a166a393868785614132301),(0x6b,0,0x6b363a4a394916693868785614132301)] [] []
    (by decide +kernel) ⟨d1658 lb,d1658 lb,d1658 lb,d1658 lb,d1658 lb,d1658 lb,d1671 lb,trivial⟩

private theorem d1469 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x363a4a394916693868785614132301 :=
  GapBounds.node lb full 0x363a4a394916693868785614132301 0 [(3,0xab9a231301,0x9a4b34464a166a393868785614132301),(0x23,0xab9a23,0x9a4b34464a166a393868785614132301),(0x34,0xab9a,0x9a4b34464a166a393868785614132301),(0x35,0xab9a,0x9a4b34464a166a393868785614132301),(0x37,0xab9a,0x9a4b34464a166a393868785614132301),(0x3b,0xab9a,0x9a4b34464a166a393868785614132301),(0x6b,0,0x6b363a4a394916693868785614132301)] [] []
    (by decide +kernel) ⟨d1658 lb,d1658 lb,d1658 lb,d1658 lb,d1658 lb,d1658 lb,d1671 lb,trivial⟩

private theorem d1468 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab6a46394916693868785614132301 :=
  GapBounds.node lb full 0xab6a46394916693868785614132301 0 [] [] [(0x34,4,4,false,[]),(0x3b,4,26,false,[4])]
    (by decide +kernel) trivial

private theorem d1467 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x344b3a394916693868785614132301 :=
  GapBounds.node lb full 0x344b3a394916693868785614132301 0 [] [(0x6b,0x9b8a7a6856,0x5b3aab391889353715576745132301)] [(0x46,10,11,false,[4]),(0x4a,11,11,false,[]),(0x4b,10,10,false,[]),(0x6a,16,4,false,[]),(0xab,16,4,true,[11])]
    (by decide +kernel) trivial

private theorem d1466 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab463a394916693868785614132301 :=
  GapBounds.node lb full 0xab463a394916693868785614132301 0 [] [] [(0x34,4,9,true,[11]),(0x4a,4,9,true,[11]),(0x6b,4,9,false,[4])]
    (by decide +kernel) trivial

private theorem d1465 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b463a394916693868785614132301 :=
  GapBounds.node lb full 0x6b463a394916693868785614132301 0 [(0xab,0x9a4636241303,0x48242b6b686a04488a9a784656341201)] [(0x34,0x9b8a7a6856,0x5b3aab391889353715576745132301),(0x36,0x9b8a7a5848,0x5b3aab391889353715576745132301)] [(0x4a,4,4,false,[])]
    (by decide +kernel) ⟨d1642 lb,trivial⟩

private theorem d1464 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x34463a394916693868785614132301 :=
  GapBounds.node lb full 0x34463a394916693868785614132301 0 [(0x4b,0,0x4b34463a394916693868785614132301)] [(0x6b,0x9b8a7a6856,0x5b3aab391889353715576745132301)] [(0x46,10,10,false,[]),(0x4a,4,4,false,[]),(0x6a,20,20,true,[10]),(0xab,4,9,true,[11])]
    (by decide +kernel) ⟨d1670 lb,trivial⟩

private theorem d1463 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x499b344b4a6a393868785614132301 :=
  GapBounds.node lb full 0x499b344b4a6a393868785614132301 0 [] [] [(0x14,16,4,true,[11]),(0x16,16,4,true,[11]),(0x46,21,10,true,[11]),(0x9a,9,11,false,[4]),(0xab,0,18,false,[0])]
    (by decide +kernel) trivial

private theorem d1462 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a344b4a6a393868785614132301 :=
  GapBounds.node lb full 0x9b9a344b4a6a393868785614132301 0 [(0x16,0,0x9b9a344b4a166a393868785614132301)] [] [(0x49,9,11,false,[4])]
    (by decide +kernel) ⟨d1664 lb,trivial⟩

private theorem d1461 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9b4b6b166a393868785614132301 :=
  GapBounds.node lb full 0x9a9b4b6b166a393868785614132301 0 [(0x49,0,0x499a9b4b6b166a393868785614132301)] [] [(0x36,21,9,true,[10])]
    (by decide +kernel) ⟨d1669 lb,trivial⟩

private theorem d1460 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a4a4b6b166a393868785614132301 :=
  GapBounds.node lb full 0x9a4a4b6b166a393868785614132301 0 [(0x34,0x46,0x9a4a4b366b166a393868785614132301),(0x36,0,0x9a4a4b366b166a393868785614132301)] [] [(0x49,4,21,false,[])]
    (by decide +kernel) ⟨d1668 lb,d1668 lb,trivial⟩

private theorem d1459 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b4b366b166a393868785614132301 :=
  GapBounds.node lb full 0x9b4b366b166a393868785614132301 0 [(0x4a,0xab2705,0x9a4a4b366b166a393868785614132301),(0x6a,0x6a4a2705,0x9bab46366b166a393868785614132301)] [] [(0x46,20,9,false,[]),(0x49,4,21,false,[]),(0x69,20,11,false,[]),(0x9a,21,9,true,[10])]
    (by decide +kernel) ⟨d1668 lb,d1667 lb,trivial⟩

private theorem d1458 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4a4b366b166a393868785614132301 :=
  GapBounds.node lb full 0x4a4b366b166a393868785614132301 0 [(0x9a,0,0x9a4a4b366b166a393868785614132301),(0x9b,0xab2705,0x9a4a4b366b166a393868785614132301)] [] [(0x46,4,4,false,[4]),(0x49,4,21,false,[]),(0x69,11,11,false,[])]
    (by decide +kernel) ⟨d1668 lb,d1668 lb,trivial⟩

private theorem d1457 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab46366b166a393868785614132301 :=
  GapBounds.node lb full 0xab46366b166a393868785614132301 0 [(0x6b,0,0x6bab46366b166a393868785614132301),(0x9b,0,0x9bab46366b166a393868785614132301)] [] [(0x49,4,4,false,[]),(0x4a,4,4,false,[4]),(0x9a,4,21,true,[10])]
    (by decide +kernel) ⟨d1666 lb,d1667 lb,trivial⟩

private theorem d1456 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a4b4a166a393868785614132301 :=
  GapBounds.node lb full 0x9b9a4b4a166a393868785614132301 0 [(0x34,0,0x9b9a344b4a166a393868785614132301),(0x69,0,0x699b9a4b4a166a393868785614132301)] [] []
    (by decide +kernel) ⟨d1664 lb,d1665 lb,trivial⟩

private theorem d1455 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a344b4a166a393868785614132301 :=
  GapBounds.node lb full 0x9a344b4a166a393868785614132301 0 [(0x6b,0,0x9a6b34464a166a393868785614132301),(0x9b,0,0x9b9a344b4a166a393868785614132301)] [] [(0x46,9,11,false,[4]),(0x49,20,11,false,[]),(0x4b,9,9,false,[]),(0x69,16,4,false,[])]
    (by decide +kernel) ⟨d1660 lb,d1664 lb,trivial⟩

private theorem d1454 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46344b4a166a393868785614132301 :=
  GapBounds.node lb full 0x46344b4a166a393868785614132301 0 [(0x6b,0,0x6b46344b4a166a393868785614132301)] [] [(4,9,11,true,[10]),(0x24,9,11,true,[10]),(0x45,9,11,true,[10]),(0x47,9,11,true,[10]),(0x49,4,4,false,[]),(0x4b,4,4,false,[4]),(0x69,4,10,false,[4]),(0x9a,9,11,false,[4]),(0x9b,16,4,true,[11])]
    (by decide +kernel) ⟨d1663 lb,trivial⟩

private theorem d1453 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a464a166a393868785614132301 :=
  GapBounds.node lb full 0x9b9a464a166a393868785614132301 0 [(0x34,0,0x9b9a34464a166a393868785614132301),(0x49,0,0x499b9a464a166a393868785614132301)] [] [(0x4b,4,4,false,[]),(0x6b,20,20,true,[11])]
    (by decide +kernel) ⟨d1661 lb,d1662 lb,trivial⟩

private theorem d1452 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b6b464a166a393868785614132301 :=
  GapBounds.node lb full 0x9b6b464a166a393868785614132301 0 [] [(0x34,0x89796945,0x8b355b5a199a383715576745132301),(0x36,0x8979695949,0x8b355b5a199a383715576745132301)] [(0x49,4,4,false,[])]
    (by decide +kernel) trivial

private theorem d1451 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a6b464a166a393868785614132301 :=
  GapBounds.node lb full 0x9a6b464a166a393868785614132301 0 [(0x34,0,0x9a6b34464a166a393868785614132301),(0x36,0x46,0x9a6b34464a166a393868785614132301)] [] [(0x49,4,4,false,[]),(0x9b,20,20,true,[11])]
    (by decide +kernel) ⟨d1660 lb,d1660 lb,trivial⟩

private theorem d1450 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a34464a166a393868785614132301 :=
  GapBounds.node lb full 0x9a34464a166a393868785614132301 0 [(0x4b,0,0x9a4b34464a166a393868785614132301),(0x6b,0,0x9a6b34464a166a393868785614132301),(0x9b,0,0x9b9a34464a166a393868785614132301)] [] [(0x46,9,9,false,[]),(0x49,4,25,true,[9]),(0x69,20,20,true,[9])]
    (by decide +kernel) ⟨d1658 lb,d1660 lb,d1661 lb,trivial⟩

private theorem d1449 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b34464a166a393868785614132301 :=
  GapBounds.node lb full 0x6b34464a166a393868785614132301 0 [(0x9a,0,0x9a6b34464a166a393868785614132301)] [(0x9b,0x89796945,0x8b355b5a199a383715576745132301)] [(0x49,4,4,false,[]),(0x4b,9,9,false,[])]
    (by decide +kernel) ⟨d1660 lb,trivial⟩

private theorem d1448 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b34464a166a393868785614132301 :=
  GapBounds.node lb full 0x4b34464a166a393868785614132301 0 [(0x9a,0,0x9a4b34464a166a393868785614132301),(0xab,0,0xab4b34464a166a393868785614132301)] [] [(0x69,20,20,true,[9,10]),(0x6b,4,27,true,[11]),(0x9b,4,25,true,[11])]
    (by decide +kernel) ⟨d1658 lb,d1659 lb,trivial⟩

private theorem d1447 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b6b686a14488a9a78465614132301 :=
  GapBounds.node lb full 0x3b6b686a14488a9a78465614132301 0 [] [] [(6,21,11,true,[8]),(0x26,21,11,true,[8]),(0x34,4,4,false,[]),(0x38,4,4,true,[8]),(0x48,20,20,true,[8])]
    (by decide +kernel) trivial

private theorem d1446 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b6b686a04488a9a78465614132301 :=
  GapBounds.node lb full 0x3b6b686a04488a9a78465614132301 1 [] [] [(0x16,21,11,true,[8]),(0x26,21,11,true,[8]),(0x34,0,18,false,[]),(0x38,0,0,true,[8]),(0x48,0,0,false,[])]
    (by decide +kernel) trivial

private theorem d1445 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b686a4b04488a9a78465614132301 :=
  GapBounds.node lb full 0x6b686a4b04488a9a78465614132301 1 [(0x26,0,0x266b686a4b04488a9a78465614132301)] [] [(0x16,4,27,true,[11]),(0x38,0,18,false,[4]),(0x3b,0,18,false,[4]),(0x8b,0,11,false,[4])]
    (by decide +kernel) ⟨d1657 lb,trivial⟩

private theorem d1444 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b3b3804483a8a9a78465614132301 :=
  GapBounds.node lb full 0x6b3b3804483a8a9a78465614132301 1 [] [] [(0x13,21,11,true,[8]),(0x35,5,23,true,[8]),(0x46,0,18,false,[]),(0x48,0,0,false,[]),(0x68,0,0,true,[8])]
    (by decide +kernel) trivial

private theorem d1443 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab577b177a798947465614132301 :=
  GapBounds.node lb full 0x9bab577b177a798947465614132301 0 [(0x39,0x45,0x3bab477b177a39798947465614132301),(0x69,0,0x6bab577b177a69798947465614132301)] [] [(0x79,5,23,false,[]),(0x7a,5,26,false,[]),(0x9a,23,23,false,[])]
    (by decide +kernel) ⟨d1647 lb,d1656 lb,trivial⟩

private theorem d1442 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab577b177a798947465614132301 :=
  GapBounds.node lb full 0x6bab577b177a798947465614132301 0 [(0x39,0,0x6bab577b177a39798947465614132301),(0x69,0,0x6bab577b177a69798947465614132301)] [] [(0x67,20,5,false,[]),(0x6a,20,20,false,[]),(0x7a,5,26,false,[])]
    (by decide +kernel) ⟨d1651 lb,d1656 lb,trivial⟩

private theorem d1441 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab577b177a798947465614132301 :=
  GapBounds.node lb full 0x3bab577b177a798947465614132301 0 [(0x39,0x45,0x3bab477b177a39798947465614132301),(0x69,0,0x3bab577b177a69798947465614132301)] [] [(0x37,16,5,false,[]),(0x3a,16,16,false,[]),(0x7a,16,10,false,[7])]
    (by decide +kernel) ⟨d1647 lb,d1655 lb,trivial⟩

private theorem d1440 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a7a577b177a798947465614132301 :=
  GapBounds.node lb full 0x3a7a577b177a798947465614132301 0 [(0x69,0,0x3a7a577b177a69798947465614132301)] [] [(0x37,16,16,false,[]),(0x3b,5,26,true,[11]),(0x7b,5,5,false,[])]
    (by decide +kernel) ⟨d1654 lb,trivial⟩

private theorem d1439 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab477b177a798947465614132301 :=
  GapBounds.node lb full 0x9bab477b177a798947465614132301 0 [(0x39,0,0x3bab477b177a39798947465614132301),(0x69,0,0x6bab477b177a69798947465614132301)] [] [(0x79,24,24,false,[]),(0x7a,4,7,false,[7]),(0x9a,23,23,false,[])]
    (by decide +kernel) ⟨d1647 lb,d1653 lb,trivial⟩

private theorem d1438 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab477b177a798947465614132301 :=
  GapBounds.node lb full 0x6bab477b177a798947465614132301 0 [(0x39,0,0x6bab477b177a39798947465614132301),(0x69,0,0x6bab477b177a69798947465614132301)] [] [(0x67,7,7,false,[]),(0x6a,20,20,false,[]),(0x7a,4,7,false,[7])]
    (by decide +kernel) ⟨d1648 lb,d1653 lb,trivial⟩

private theorem d1437 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab477b177a798947465614132301 :=
  GapBounds.node lb full 0x3bab477b177a798947465614132301 0 [(0x39,0,0x3bab477b177a39798947465614132301),(0x69,0,0x3bab477b177a69798947465614132301)] [] [(0x37,16,7,false,[]),(0x3a,16,16,false,[]),(0x7a,4,7,false,[7])]
    (by decide +kernel) ⟨d1647 lb,d1652 lb,trivial⟩

private theorem d1436 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab7b177a69798947465614132301 :=
  GapBounds.node lb full 0x6bab7b177a69798947465614132301 0 [(0x47,0,0x6bab477b177a69798947465614132301),(0x57,0,0x6bab577b177a69798947465614132301)] [] [(0x6a,20,10,false,[])]
    (by decide +kernel) ⟨d1653 lb,d1656 lb,trivial⟩

private theorem d1435 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab7b177a69798947465614132301 :=
  GapBounds.node lb full 0x3bab7b177a69798947465614132301 0 [(0x47,0,0x3bab477b177a69798947465614132301),(0x57,0,0x3bab577b177a69798947465614132301)] [] [(0x36,16,16,true,[6]),(0x3a,16,16,false,[]),(0x6a,20,10,false,[])]
    (by decide +kernel) ⟨d1652 lb,d1655 lb,trivial⟩

private theorem d1434 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab577b177a69798947465614132301 :=
  GapBounds.node lb full 0xab577b177a69798947465614132301 0 [(0x3b,0,0x3bab577b177a69798947465614132301),(0x6b,0,0x6bab577b177a69798947465614132301)] [] [(0x67,7,24,false,[4]),(0x6a,20,10,false,[]),(0x7a,5,26,true,[11])]
    (by decide +kernel) ⟨d1655 lb,d1656 lb,trivial⟩

private theorem d1433 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7a577b177a69798947465614132301 :=
  GapBounds.node lb full 0x7a577b177a69798947465614132301 0 [(0x3a,0,0x3a7a577b177a69798947465614132301)] [] [(0x67,10,10,false,[]),(0x6b,20,20,true,[11]),(0x7b,5,5,false,[])]
    (by decide +kernel) ⟨d1654 lb,trivial⟩

private theorem d1432 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab477b177a69798947465614132301 :=
  GapBounds.node lb full 0xab477b177a69798947465614132301 0 [(0x3b,0,0x3bab477b177a69798947465614132301),(0x6b,0,0x6bab477b177a69798947465614132301)] [] [(0x67,21,21,false,[]),(0x6a,20,10,false,[]),(0x7a,4,7,false,[7])]
    (by decide +kernel) ⟨d1652 lb,d1653 lb,trivial⟩

private theorem d1431 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6735373bab39798947465614132301 :=
  GapBounds.node lb full 0x6735373bab39798947465614132301 0 [] [] [(0x56,20,5,false,[])]
    (by decide +kernel) trivial

private theorem d1430 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6734373bab39798947465614132301 :=
  GapBounds.node lb full 0x6734373bab39798947465614132301 0 [] [] [(0x46,7,7,false,[])]
    (by decide +kernel) trivial

private theorem d1429 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab7b177a39798947465614132301 :=
  GapBounds.node lb full 0x6bab7b177a39798947465614132301 0 [(0x47,0,0x6bab477b177a39798947465614132301),(0x57,0,0x6bab577b177a39798947465614132301)] [] [(0x36,16,16,true,[6]),(0x3a,16,10,false,[]),(0x6a,20,20,false,[])]
    (by decide +kernel) ⟨d1648 lb,d1651 lb,trivial⟩

private theorem d1428 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab7b177a39798947465614132301 :=
  GapBounds.node lb full 0x3bab7b177a39798947465614132301 0 [(0x47,0,0x3bab477b177a39798947465614132301),(0x57,0x45,0x3bab477b177a39798947465614132301)] [] [(0x3a,16,10,false,[])]
    (by decide +kernel) ⟨d1647 lb,d1647 lb,trivial⟩

private theorem d1427 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab577b177a39798947465614132301 :=
  GapBounds.node lb full 0xab577b177a39798947465614132301 0 [(0x37,0,0xab37577b177a39798947465614132301),(0x3b,0x45,0x3bab477b177a39798947465614132301),(0x6b,0,0x6bab577b177a39798947465614132301)] [] [(0x3a,16,10,false,[]),(0x7a,16,10,false,[7])]
    (by decide +kernel) ⟨d1650 lb,d1647 lb,d1651 lb,trivial⟩

private theorem d1426 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7a577b177a39798947465614132301 :=
  GapBounds.node lb full 0x7a577b177a39798947465614132301 0 [] [] [(0x37,16,10,false,[]),(0x3b,16,10,true,[11]),(0x7b,5,5,false,[])]
    (by decide +kernel) trivial

private theorem d1425 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x37577b177a39798947465614132301 :=
  GapBounds.node lb full 0x37577b177a39798947465614132301 0 [(0x67,0,0x6737577b177a39798947465614132301),(0xab,0,0xab37577b177a39798947465614132301)] [] [(0x3a,5,11,false,[3]),(0x3b,5,5,false,[]),(0x7a,21,21,true,[6,10]),(0x7b,4,21,true,[6,11])]
    (by decide +kernel) ⟨d1649 lb,d1650 lb,trivial⟩

private theorem d1424 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab477b177a39798947465614132301 :=
  GapBounds.node lb full 0xab477b177a39798947465614132301 0 [(0x3b,0,0x3bab477b177a39798947465614132301),(0x6b,0,0x6bab477b177a39798947465614132301)] [] [(0x37,16,4,false,[]),(0x3a,16,10,false,[]),(0x7a,4,7,false,[7])]
    (by decide +kernel) ⟨d1647 lb,d1648 lb,trivial⟩

private theorem d1423 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x37355b177bab397989674514132301 :=
  GapBounds.node lb full 0x37355b177bab397989674514132301 0 [(3,0,0x337355b177bab397989674514132301),(0x23,0x1202,0x337355b177bab397989674514132301),(0x34,0x231202,0x337355b177bab397989674514132301),(0x36,0x231202,0x337355b177bab397989674514132301),(0x38,0x231202,0x337355b177bab397989674514132301),(0x3a,0x231202,0x337355b177bab397989674514132301)] [] [(0x57,20,20,true,[7])]
    (by decide +kernel) ⟨d1646 lb,d1646 lb,d1646 lb,d1646 lb,d1646 lb,d1646 lb,trivial⟩

private theorem d1422 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x455b34373bab397989674514132301 :=
  GapBounds.node lb full 0x455b34373bab397989674514132301 0 [] [] [(0x47,5,5,false,[]),(0x57,22,22,true,[7])]
    (by decide +kernel) trivial

private theorem d1421 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355b13373bab397989674514132301 :=
  GapBounds.node lb full 0x355b13373bab397989674514132301 0 [] [] [(0x37,4,4,false,[]),(0x57,20,20,true,[7])]
    (by decide +kernel) trivial

private theorem d1420 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355713373bab397989674514132301 :=
  GapBounds.node lb full 0x355713373bab397989674514132301 0 [(3,0x9a79231301,0x5a343a3b7b177a397989674514132301),(0x23,0x9a7923,0x5a343a3b7b177a397989674514132301),(0x34,0x9a79,0x5a343a3b7b177a397989674514132301),(0x36,0x9a79,0x5a343a3b7b177a397989674514132301),(0x38,0x9a79,0x5a343a3b7b177a397989674514132301),(0x3a,0x9a79,0x5a343a3b7b177a397989674514132301)] [] []
    (by decide +kernel) ⟨d1643 lb,d1643 lb,d1643 lb,d1643 lb,d1643 lb,d1643 lb,trivial⟩

private theorem d1419 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x37355bab177a397989674514132301 :=
  GapBounds.node lb full 0x37355bab177a397989674514132301 0 [(3,0,0x337355bab177a397989674514132301),(0x23,0x1202,0x337355bab177a397989674514132301),(0x34,0x231202,0x337355bab177a397989674514132301),(0x36,0x231202,0x337355bab177a397989674514132301),(0x38,0x231202,0x337355bab177a397989674514132301),(0x3a,0x231202,0x337355bab177a397989674514132301)] [] [(0x57,20,20,true,[7])]
    (by decide +kernel) ⟨d1645 lb,d1645 lb,d1645 lb,d1645 lb,d1645 lb,d1645 lb,trivial⟩

private theorem d1418 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3a3b7b177a397989674514132301 :=
  GapBounds.node lb full 0x5b3a3b7b177a397989674514132301 0 [(0x34,0,0x5b343a3b7b177a397989674514132301)] [] [(0x35,20,20,false,[])]
    (by decide +kernel) ⟨d1644 lb,trivial⟩

private theorem d1417 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a3a3b7b177a397989674514132301 :=
  GapBounds.node lb full 0x5a3a3b7b177a397989674514132301 0 [(0x34,0,0x5a343a3b7b177a397989674514132301)] [] [(0x35,20,20,false,[])]
    (by decide +kernel) ⟨d1643 lb,trivial⟩

private theorem d1416 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x343a3b7b177a397989674514132301 :=
  GapBounds.node lb full 0x343a3b7b177a397989674514132301 0 [(0x5a,0,0x5a343a3b7b177a397989674514132301),(0x5b,0,0x5b343a3b7b177a397989674514132301)] [] []
    (by decide +kernel) ⟨d1643 lb,d1644 lb,trivial⟩

private theorem d1415 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x242b6b686a04488a9a784656341201 :=
  GapBounds.node lb full 0x242b6b686a04488a9a784656341201 1 [(0x16,0,0x242b166b686a04488a9a784656341201),(0x26,0,0x26242b6b686a04488a9a784656341201),(0x48,0,0x48242b6b686a04488a9a784656341201)] [] [(0x28,0,0,false,[])]
    (by decide +kernel) ⟨d1640 lb,d1641 lb,d1642 lb,trivial⟩

private theorem d1414 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46166b686a04488a9a784656341201 :=
  GapBounds.node lb full 0x46166b686a04488a9a784656341201 2 [(0x2b,0x4626,0x242b166b686a04488a9a784656341201)] [] [(0x28,0,11,false,[4]),(0x48,0,0,false,[]),(0x4b,0,0,false,[]),(0x68,0,11,false,[4]),(0x6b,0,1,true,[8]),(0x8b,0,0,true,[11])]
    (by decide +kernel) ⟨d1640 lb,trivial⟩

private theorem d1413 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x2b166b686a04488a9a784656341201 :=
  GapBounds.node lb full 0x2b166b686a04488a9a784656341201 2 [(0x24,0,0x242b166b686a04488a9a784656341201),(0x26,0x46,0x242b166b686a04488a9a784656341201),(0x46,0x4626,0x242b166b686a04488a9a784656341201)] [] [(0x28,0,0,true,[8]),(0x48,0,0,false,[]),(0x68,0,0,true,[8])]
    (by decide +kernel) ⟨d1640 lb,d1640 lb,d1640 lb,trivial⟩

private theorem d1412 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x166b28686a04488a9a784656341201 :=
  GapBounds.node lb full 0x166b28686a04488a9a784656341201 2 [] [] [(0x24,16,11,true,[4]),(0x26,16,11,true,[6]),(0x2b,0,0,true,[11]),(0x46,0,11,false,[4]),(0x4b,0,0,false,[]),(0x6b,2,2,false,[])]
    (by decide +kernel) trivial

private theorem d1411 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b2428686a04488a9a784656341201 :=
  GapBounds.node lb full 0x6b2428686a04488a9a784656341201 1 [] [] [(0x16,16,11,true,[4]),(0x26,16,11,true,[4]),(0x2b,0,0,false,[]),(0x4b,16,11,false,[6])]
    (by decide +kernel) trivial

private theorem d1410 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x2b6b686a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x2b6b686a4b04488a9a784656341201 1 [(0x16,0,0x2b166b686a4b04488a9a784656341201)] [] [(0x26,16,16,false,[]),(0x28,0,11,false,[4])]
    (by decide +kernel) ⟨d1639 lb,trivial⟩

private theorem d1409 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x166b686a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x166b686a4b04488a9a784656341201 2 [(0x2b,0,0x2b166b686a4b04488a9a784656341201)] [] [(0x28,0,11,false,[4]),(0x68,0,0,true,[8]),(0x8b,0,11,false,[4])]
    (by decide +kernel) ⟨d1639 lb,trivial⟩

private theorem d1408 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x676b24272bab297989474656341201 :=
  GapBounds.node lb full 0x676b24272bab297989474656341201 0 [] [] [(0x46,7,7,false,[]),(0x47,16,16,false,[])]
    (by decide +kernel) trivial

theorem d1407 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x15599bab13398937576745132301 :=
  GapBounds.node lb full 0x15599bab13398937576745132301 0 [(0x39,0,0x5b5737177bab397989671545132301)] [] [(0x35,4,5,false,[4]),(0x59,0,1,false,[0])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1406 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3353bab13398937576745132301 :=
  GapBounds.node lb full 0x3353bab13398937576745132301 1 [] [] [(0x13,0,0,false,[1]),(0x15,26,26,true,[11]),(0x1a,10,11,true,[9]),(0x35,0,0,false,[]),(0x59,10,11,false,[10]),(0x5b,4,5,false,[4]),(0x9b,4,5,false,[4])]
    (by decide +kernel) trivial

theorem d1405 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9b1aab13398937576745132301 :=
  GapBounds.node lb full 0x9a9b1aab13398937576745132301 0 [(0x35,0,0x9a9b1aab3513398937576745132301),(0x5a,0,0x5a9a9b1aab13398937576745132301)] [] [(0x39,10,10,false,[]),(0x3a,10,11,false,[9]),(0x59,10,10,false,[5])]
    (by decide +kernel) ⟨d1626 lb,d1638 lb,trivial⟩

theorem d1404 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b5a1aab13398937576745132301 :=
  GapBounds.node lb full 0x9b5a1aab13398937576745132301 0 [(5,0,0x9b055a1aab13398937576745132301),(0x25,0x1202,0x9b055a1aab13398937576745132301),(0x39,0,0x399b5a1aab13398937576745132301),(0x3a,0,0x9b3a5a1aab13398937576745132301),(0x58,0x251202,0x9b055a1aab13398937576745132301),(0x9a,0,0x9a9b5a1aab13398937576745132301)] [] [(0x35,10,10,false,[]),(0x59,10,10,false,[5])]
    (by decide +kernel) ⟨d1631 lb,d1631 lb,d1636 lb,d1634 lb,d1631 lb,d1637 lb,trivial⟩

theorem d1403 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585a1aab13398937576745132301 :=
  GapBounds.node lb full 0x585a1aab13398937576745132301 0 [(0x3a,0,0x583a5a1aab13398937576745132301),(0x3b,0,0x585a3b1aab13398937576745132301),(0x9b,0x251202,0x9b055a1aab13398937576745132301),(0xab,0x9a8978675645362705,0x4b393b13363a9a3868785614132301)] [] [(0x38,8,9,false,[3]),(0x8a,8,8,false,[]),(0x8b,8,9,false,[])]
    (by decide +kernel) ⟨d1632 lb,d1629 lb,d1631 lb,d1508 lb,trivial⟩

theorem d1402 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a5a1aab13398937576745132301 :=
  GapBounds.node lb full 0x3a5a1aab13398937576745132301 0 [(5,0,0x3a055a1aab13398937576745132301),(0x25,0x1202,0x3a055a1aab13398937576745132301),(0x3b,0x9a89786745,0x4b463b13363a9a3868785614132301),(0x58,0,0x583a5a1aab13398937576745132301),(0x9a,0,0x9a3a5a1aab13398937576745132301),(0x9b,0,0x9b3a5a1aab13398937576745132301),(0xab,0,0xab3a5a1aab13398937576745132301)] [] [(0x35,10,10,false,[]),(0x5b,10,10,false,[5])]
    (by decide +kernel) ⟨d1630 lb,d1630 lb,d1509 lb,d1632 lb,d1633 lb,d1634 lb,d1635 lb,trivial⟩

theorem d1401 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x55a1aab13398937576745132301 :=
  GapBounds.node lb full 0x55a1aab13398937576745132301 2 [(0x3a,0,0x3a055a1aab13398937576745132301),(0x3b,0,0x55a3b1aab13398937576745132301),(0x9b,0,0x9b055a1aab13398937576745132301),(0xab,0x9a8978674636271301,0x4b353b13363a9a3868785614132301)] [] [(0x35,0,1,false,[3]),(0x5a,0,0,false,[]),(0x5b,0,1,false,[])]
    (by decide +kernel) ⟨d1630 lb,d1627 lb,d1631 lb,d1507 lb,trivial⟩

theorem d1400 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3b1aab13398937576745132301 :=
  GapBounds.node lb full 0x9b3b1aab13398937576745132301 0 [] [] [(0x35,4,5,false,[3,4]),(0x39,20,20,false,[]),(0x3a,10,11,false,[3]),(0x59,20,20,true,[9]),(0x5a,4,5,false,[4,5]),(0x9a,24,24,false,[])]
    (by decide +kernel) trivial

theorem d1399 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a3b1aab13398937576745132301 :=
  GapBounds.node lb full 0x5a3b1aab13398937576745132301 0 [(5,0,0x55a3b1aab13398937576745132301),(0x25,0x1202,0x55a3b1aab13398937576745132301),(0x35,0,0x355a3b1aab13398937576745132301),(0x3a,0x9a89786745,0x46344b133b3a9a3868785614132301),(0x58,0,0x585a3b1aab13398937576745132301)] [] [(0x9b,4,5,false,[4,5]),(0xab,4,5,false,[4,5])]
    (by decide +kernel) ⟨d1627 lb,d1627 lb,d1628 lb,d1519 lb,d1629 lb,trivial⟩

theorem d1398 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x353b1aab13398937576745132301 :=
  GapBounds.node lb full 0x353b1aab13398937576745132301 0 [(0x5a,0x9a89786745,0x464b36133b3a9a3868785614132301)] [] [(3,10,11,true,[9]),(0x23,10,11,true,[9]),(0x34,10,11,true,[9]),(0x36,10,11,true,[9]),(0x38,10,11,true,[9]),(0x3a,10,11,true,[9]),(0x59,10,11,false,[3]),(0x5b,4,5,false,[3,4]),(0x9b,4,5,false,[3,4])]
    (by decide +kernel) ⟨d1518 lb,trivial⟩

theorem d1397 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b1aab3513398937576745132301 :=
  GapBounds.node lb full 0x9b1aab3513398937576745132301 0 [(0x59,0,0x5b5737177bab397989671545132301),(0x9a,0,0x9a9b1aab3513398937576745132301)] [] [(0x39,4,5,false,[3,4]),(0x3a,0,1,false,[0,3]),(0x5a,10,10,false,[])]
    (by decide +kernel) ⟨d1536 lb,d1626 lb,trivial⟩

theorem d1396 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x79393b199bab8915576745132301 :=
  GapBounds.node lb full 0x79393b199bab8915576745132301 0 [(0x35,0,0x7935393b199bab8915576745132301)] [] [(0x37,20,20,false,[]),(0x57,20,20,true,[7])]
    (by decide +kernel) ⟨d1625 lb,trivial⟩

theorem d1395 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x59393b199bab8915576745132301 :=
  GapBounds.node lb full 0x59393b199bab8915576745132301 0 [(0x35,0xab9a8a7b5a,0x6b463a394916693868785614132301)] [] []
    (by decide +kernel) ⟨d1465 lb,trivial⟩

theorem d1394 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x35393b199bab8915576745132301 :=
  GapBounds.node lb full 0x35393b199bab8915576745132301 0 [(0x34,0,0x3435393b199bab8915576745132301),(0x36,0x46,0x3435393b199bab8915576745132301),(0x57,0,0x5735393b199bab8915576745132301),(0x59,0xab9a8a7b5a,0x6b463a394916693868785614132301),(0x79,0,0x7935393b199bab8915576745132301)] [] []
    (by decide +kernel) ⟨d1623 lb,d1623 lb,d1624 lb,d1465 lb,d1625 lb,trivial⟩

theorem d1393 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab5b155a598915576745132301 :=
  GapBounds.node lb full 0x3bab5b155a598915576745132301 0 [(0x37,0,0x3bab5b155a59893715576745132301)] [] [(5,24,10,true,[9]),(0x25,24,10,true,[9]),(0x39,24,10,false,[5]),(0x3a,16,16,false,[]),(0x45,24,10,true,[9]),(0x56,24,10,true,[9]),(0x58,24,10,true,[9]),(0x79,24,10,false,[5])]
    (by decide +kernel) ⟨d1616 lb,trivial⟩

theorem d1392 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7bab155a39598915576745132301 :=
  GapBounds.node lb full 0x7bab155a39598915576745132301 0 [(0x37,0,0x5b5737177bab397989671545132301)] [] [(0x35,16,16,false,[]),(0x57,0,1,false,[0])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1391 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x79593b9bab188915576745132301 :=
  GapBounds.node lb full 0x79593b9bab188915576745132301 0 [(0x37,0,0x5b5737177bab397989671545132301)] [] [(0x35,16,16,false,[]),(0x38,8,26,false,[]),(0x57,20,20,false,[]),(0x58,8,8,false,[5]),(0x78,8,8,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1390 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x79593b5bab188915576745132301 :=
  GapBounds.node lb full 0x79593b5bab188915576745132301 0 [(0x37,0,0x5b5737177bab397989671545132301)] [] [(0x35,16,16,false,[]),(0x38,8,8,false,[]),(0x57,20,20,false,[]),(0x58,8,8,false,[5]),(0x78,8,26,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1389 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7b3b3a5a8a188915576745132301 :=
  GapBounds.node lb full 0x7b3b3a5a8a188915576745132301 0 [(0x59,0,0x597b3b3a5a8a188915576745132301),(0x79,0,0x797b3b3a5a8a188915576745132301)] [] [(0x57,8,10,false,[8])]
    (by decide +kernel) ⟨d1621 lb,d1622 lb,trivial⟩

theorem d1388 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x79393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x79393a5a8a188915576745132301 0 [(0x35,0,0x7935393a5a8a188915576745132301)] [] [(0x37,20,20,false,[]),(0x3b,16,11,false,[3]),(0x57,20,10,false,[8]),(0x5b,16,11,false,[5]),(0x7b,16,11,false,[7])]
    (by decide +kernel) ⟨d1619 lb,trivial⟩

theorem d1387 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x5b393a5a8a188915576745132301 0 [(0x3b,0,0x3b5b393a5a8a188915576745132301)] [] [(0x58,16,11,true,[9]),(0x79,16,11,false,[5]),(0x9b,16,11,false,[5])]
    (by decide +kernel) ⟨d1620 lb,trivial⟩

theorem d1386 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x3b393a5a8a188915576745132301 0 [(0x5b,0,0x5b35393a5a8a188915576745132301)] [] [(0x34,16,11,true,[9]),(0x36,16,11,true,[9]),(0x79,16,11,false,[3])]
    (by decide +kernel) ⟨d1618 lb,trivial⟩

theorem d1385 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x35393a5a8a188915576745132301 :=
  GapBounds.node lb full 0x35393a5a8a188915576745132301 0 [(0x34,0,0x3435393a5a8a188915576745132301),(0x36,0x46,0x3435393a5a8a188915576745132301),(0x5b,0,0x5b35393a5a8a188915576745132301),(0x79,0,0x7935393a5a8a188915576745132301)] [] [(0x3b,0,1,false,[0,3])]
    (by decide +kernel) ⟨d1617 lb,d1617 lb,d1618 lb,d1619 lb,trivial⟩

theorem d1384 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7bab5a3959188915576745132301 :=
  GapBounds.node lb full 0x7bab5a3959188915576745132301 0 [(0x37,0,0x5b5737177bab397989671545132301)] [] [(0x38,16,16,false,[]),(0x78,8,26,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1383 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x577a3a3959188915576745132301 :=
  GapBounds.node lb full 0x577a3a3959188915576745132301 0 [] [] [(0x58,8,9,false,[5]),(0x5b,8,9,false,[5]),(0x78,8,8,false,[]),(0x7b,20,20,true,[11]),(0x8b,16,11,false,[8])]
    (by decide +kernel) trivial

theorem d1382 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3b3a5a59893715576745132301 :=
  GapBounds.node lb full 0x9b3b3a5a59893715576745132301 0 [(0x15,0x9a8a58,0x5bab8a353918893715576745132301),(0x18,0x9a8a58,0x5bab8a353918893715576745132301)] [] [(0x13,11,11,true,[10]),(0x19,24,24,false,[]),(0x35,11,11,true,[10]),(0x38,11,11,true,[10]),(0x9a,11,11,false,[3])]
    (by decide +kernel) ⟨d1593 lb,d1593 lb,trivial⟩

theorem d1381 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x153b3a5a59893715576745132301 :=
  GapBounds.node lb full 0x153b3a5a59893715576745132301 0 [(0x9b,0x9a8a58,0x5bab8a353918893715576745132301)] [] [(0x35,11,11,true,[10]),(0x38,11,11,true,[10]),(0x5b,24,10,true,[9]),(0x9a,11,11,false,[3]),(0xab,11,11,false,[3])]
    (by decide +kernel) ⟨d1593 lb,trivial⟩

theorem d1380 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab155a59893715576745132301 :=
  GapBounds.node lb full 0x9bab155a59893715576745132301 0 [(0x39,0,0x5b5737177bab397989671545132301)] [] [(0x35,10,10,false,[]),(0x59,24,24,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1379 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab5b155a59893715576745132301 :=
  GapBounds.node lb full 0xab5b155a59893715576745132301 0 [(0x3a,0xab9b8a,0x585bab383918893715576745132301),(0x3b,0,0x3bab5b155a59893715576745132301)] [] [(5,24,10,true,[9]),(0x25,24,10,true,[9]),(0x39,24,10,false,[5]),(0x45,24,10,true,[9]),(0x56,24,10,true,[9]),(0x58,24,10,true,[9]),(0x9b,24,10,false,[5])]
    (by decide +kernel) ⟨d1601 lb,d1616 lb,trivial⟩

theorem d1378 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b5b155a59893715576745132301 :=
  GapBounds.node lb full 0x3b5b155a59893715576745132301 0 [(0x3a,0x9b8a,0x585bab383918893715576745132301),(0xab,0,0xab3b5b155a59893715576745132301)] [] [(5,24,10,true,[9]),(0x25,24,10,true,[9]),(0x45,24,10,true,[9]),(0x56,24,10,true,[9]),(0x58,24,10,true,[9]),(0x9b,24,10,false,[5])]
    (by decide +kernel) ⟨d1601 lb,d1615 lb,trivial⟩

theorem d1377 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a5b155a59893715576745132301 :=
  GapBounds.node lb full 0x3a5b155a59893715576745132301 0 [(0x3b,0xab9b8a,0x585bab383918893715576745132301)] [] [(5,11,11,true,[10]),(0x25,11,11,true,[10]),(0x35,11,11,true,[10]),(0x45,11,11,true,[10]),(0x56,11,11,true,[10]),(0x58,11,11,true,[10]),(0x9a,11,11,false,[5]),(0xab,11,11,false,[5])]
    (by decide +kernel) ⟨d1601 lb,trivial⟩

theorem d1376 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3aab3559893715576745132301 :=
  GapBounds.node lb full 0x9b3aab3559893715576745132301 0 [(0x18,0,0x9b3aab355918893715576745132301),(0x59,0x9a685613,0x8b5b5a199a38353715576745132301),(0x9a,0x9a8a13,0x9bab8a355918893715576745132301)] [] [(0x19,24,24,false,[1]),(0x1a,24,24,false,[]),(0x5a,10,10,false,[])]
    (by decide +kernel) ⟨d1611 lb,d1542 lb,d1609 lb,trivial⟩

theorem d1375 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3aab3559893715576745132301 :=
  GapBounds.node lb full 0x5b3aab3559893715576745132301 0 [(0x18,0,0x5b3aab355918893715576745132301),(0x59,0x9a685613,0x8b5b5a199a38353715576745132301),(0x5a,0x9a89,0x588b355b5a9a383715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1a,24,24,true,[9])]
    (by decide +kernel) ⟨d1610 lb,d1542 lb,d1576 lb,trivial⟩

theorem d1374 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3355bab39893715576745132301 :=
  GapBounds.node lb full 0x3355bab39893715576745132301 1 [] [] [(0x13,0,0,false,[1]),(0x15,24,24,true,[9]),(0x18,8,9,true,[11]),(0x1a,10,11,true,[9]),(0x35,0,0,false,[]),(0x59,10,11,false,[10]),(0x5b,8,9,false,[8]),(0x9b,8,9,false,[8])]
    (by decide +kernel) trivial

theorem d1373 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b5b5a3a39893715576745132301 :=
  GapBounds.node lb full 0x9b5b5a3a39893715576745132301 0 [(0x13,0x9a8a5838,0x5bab8a355918893715576745132301),(0x18,0x9a8a5838,0x5bab8a355918893715576745132301)] [] [(0x15,11,11,true,[10]),(0x19,24,24,false,[]),(0x35,11,11,true,[10]),(0x58,11,11,true,[10]),(0x9a,11,11,false,[5])]
    (by decide +kernel) ⟨d1608 lb,d1608 lb,trivial⟩

theorem d1372 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x135b5a3a39893715576745132301 :=
  GapBounds.node lb full 0x135b5a3a39893715576745132301 0 [(0x9b,0x9a8a5838,0x5bab8a355918893715576745132301)] [] [(0x35,11,11,true,[10]),(0x3b,24,10,true,[9]),(0x58,11,11,true,[10]),(0x9a,11,11,false,[5]),(0xab,11,11,false,[5])]
    (by decide +kernel) ⟨d1608 lb,trivial⟩

theorem d1371 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab133a39893715576745132301 :=
  GapBounds.node lb full 0x9bab133a39893715576745132301 0 [(0x59,0,0x5b5737177bab397989671545132301)] [] [(0x35,10,10,false,[]),(0x39,24,24,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1370 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab3b133a39893715576745132301 :=
  GapBounds.node lb full 0xab3b133a39893715576745132301 0 [(0x5a,0xab9b8a786745,0x363bab464916693868785614132301),(0x5b,0,0x5bab3b133a39893715576745132301)] [] [(3,24,10,true,[9]),(0x23,24,10,true,[9]),(0x34,24,10,true,[9]),(0x36,24,10,true,[9]),(0x38,24,10,true,[9]),(0x59,24,10,false,[3]),(0x9b,24,10,false,[3])]
    (by decide +kernel) ⟨d1473 lb,d1614 lb,trivial⟩

theorem d1369 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3aab3539893715576745132301 :=
  GapBounds.node lb full 0x9b3aab3539893715576745132301 0 [(0x18,0,0x9b3aab353918893715576745132301),(0x59,0x9a685613,0x8b5b5a199a38353715576745132301),(0x9a,0x9a8a13,0x9bab8a353918893715576745132301)] [] [(0x19,24,24,false,[1]),(0x1a,24,24,false,[]),(0x5a,10,10,false,[])]
    (by decide +kernel) ⟨d1596 lb,d1542 lb,d1594 lb,trivial⟩

theorem d1368 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3aab3539893715576745132301 :=
  GapBounds.node lb full 0x5b3aab3539893715576745132301 0 [(0x18,0,0x5b3aab353918893715576745132301),(0x59,0x9a685613,0x8b5b5a199a38353715576745132301),(0x5a,0x9a89,0x588b353b3a9a583715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1a,24,24,true,[9])]
    (by decide +kernel) ⟨d1595 lb,d1542 lb,d1590 lb,trivial⟩

theorem d1367 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x593b9bab18893715576745132301 :=
  GapBounds.node lb full 0x593b9bab18893715576745132301 0 [(0x39,0,0x5b5737177bab397989671545132301)] [] [(0x35,8,9,false,[3]),(0x38,8,26,false,[]),(0x58,8,8,false,[5]),(0x89,8,8,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1366 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b399bab18893715576745132301 :=
  GapBounds.node lb full 0x5b399bab18893715576745132301 0 [(0x59,0,0x5b5737177bab397989671545132301)] [] [(0x35,8,9,false,[3]),(0x38,8,8,false,[3]),(0x58,8,26,false,[]),(0x89,8,8,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1365 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b393bab18893715576745132301 :=
  GapBounds.node lb full 0x5b393bab18893715576745132301 0 [(0x59,0,0x5b5737177bab397989671545132301)] [] [(0x35,8,9,false,[3]),(0x38,8,8,false,[3]),(0x58,8,8,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1364 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b353bab18893715576745132301 :=
  GapBounds.node lb full 0x9b353bab18893715576745132301 0 [(0x59,0,0x5b5737177bab397989671545132301)] [] [(0x38,0,1,false,[0,3]),(0x39,10,11,false,[3,10]),(0x58,8,8,false,[]),(0x89,8,26,false,[8])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1363 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b3a5a8a18893715576745132301 :=
  GapBounds.node lb full 0x3b3a5a8a18893715576745132301 0 [(0x38,0x9a78675645,0x344b3a394916693868785614132301),(0x59,0xab9b786745,0x6b463a394916693868785614132301),(0x9b,0,0x9b3b3a5a8a18893715576745132301)] [] [(0x5b,8,26,true,[11])]
    (by decide +kernel) ⟨d1467 lb,d1465 lb,d1613 lb,trivial⟩

theorem d1362 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b5a3a8a18893715576745132301 :=
  GapBounds.node lb full 0x5b5a3a8a18893715576745132301 0 [(0x39,0xab9b78674534,0x6b463a394916693868785614132301),(0x58,0x8935,0x8a355b5a199a383715576745132301),(0x9b,0x9a,0xab8b5a593918893715576745132301)] [] [(0x3b,8,26,true,[11])]
    (by decide +kernel) ⟨d1465 lb,d1568 lb,d1603 lb,trivial⟩

theorem d1361 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab355918893715576745132301 :=
  GapBounds.node lb full 0x9bab355918893715576745132301 0 [(0x3a,0,0x9b3aab355918893715576745132301),(0x59,0x9a896856,0x8b5b5a199a38353715576745132301),(0x89,0,0x9bab8a355918893715576745132301)] [] [(0x38,8,9,false,[3]),(0x39,8,9,false,[3]),(0x58,8,8,false,[])]
    (by decide +kernel) ⟨d1611 lb,d1542 lb,d1609 lb,trivial⟩

theorem d1360 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab355918893715576745132301 :=
  GapBounds.node lb full 0x5bab355918893715576745132301 0 [(0x3a,0,0x5b3aab355918893715576745132301),(0x58,0,0x585bab355918893715576745132301),(0x59,0x9a896856,0x8b5b5a199a38353715576745132301)] [] [(0x35,8,9,false,[3]),(0x38,8,9,false,[3])]
    (by decide +kernel) ⟨d1610 lb,d1612 lb,d1542 lb,trivial⟩

theorem d1359 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab355918893715576745132301 :=
  GapBounds.node lb full 0x3aab355918893715576745132301 0 [(0x59,0x9a6858,0x355b5a199a38353715576745132301),(0x5b,0,0x5b3aab355918893715576745132301),(0x8b,0,0x3aab8a355918893715576745132301),(0x9b,0,0x9b3aab355918893715576745132301)] [] [(0x58,8,8,false,[]),(0x5a,10,10,false,[]),(0x8a,8,9,false,[8]),(0xab,8,9,false,[])]
    (by decide +kernel) ⟨d1541 lb,d1610 lb,d1607 lb,d1611 lb,trivial⟩

theorem d1358 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab8a355918893715576745132301 :=
  GapBounds.node lb full 0xab8a355918893715576745132301 0 [(0x38,0,0xab388a355918893715576745132301),(0x3a,0,0x3aab8a355918893715576745132301),(0x59,0x8a78675a45,0x6b463a394916693868785614132301),(0x5b,0,0x5bab8a355918893715576745132301),(0x9b,0,0x9bab8a355918893715576745132301)] [] []
    (by decide +kernel) ⟨d1606 lb,d1607 lb,d1465 lb,d1608 lb,d1609 lb,trivial⟩

theorem d1357 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x388a355918893715576745132301 :=
  GapBounds.node lb full 0x388a355918893715576745132301 0 [(0x59,0xab78675a4534,0x466b4a394916693868785614132301),(0xab,0,0xab388a355918893715576745132301)] [] [(0x58,8,8,false,[]),(0x5a,24,24,true,[9,10]),(0x5b,10,10,true,[11]),(0x8a,8,9,false,[]),(0x8b,8,9,false,[8])]
    (by decide +kernel) ⟨d1471 lb,d1606 lb,trivial⟩

theorem d1356 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b5bab3918893715576745132301 :=
  GapBounds.node lb full 0x9b5bab3918893715576745132301 0 [] [] [(0x35,8,9,false,[3]),(0x38,8,9,false,[3]),(0x39,24,24,true,[9]),(0x58,8,26,false,[]),(0x59,24,24,false,[]),(0x89,8,8,false,[])]
    (by decide +kernel) trivial

theorem d1355 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355bab3918893715576745132301 :=
  GapBounds.node lb full 0x355bab3918893715576745132301 0 [] [] [(3,8,9,true,[11]),(0x23,8,9,true,[11]),(0x34,8,9,true,[11]),(0x36,8,9,true,[11]),(0x38,8,9,true,[11]),(0x3a,8,9,true,[11]),(0x58,8,26,true,[11]),(0x59,10,11,false,[3,10]),(0x5b,8,9,false,[3]),(0x9b,8,9,false,[3])]
    (by decide +kernel) trivial

theorem d1354 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b8a593918893715576745132301 :=
  GapBounds.node lb full 0x5b8a593918893715576745132301 0 [(0x3a,0xab78674534,0x6b463a394916693868785614132301),(0x3b,0x7867564534,0x6b463a394916693868785614132301),(0x58,0x9a8935,0x8a355b5a199a383715576745132301),(0xab,0,0xab8b5a593918893715576745132301)] [] []
    (by decide +kernel) ⟨d1465 lb,d1465 lb,d1568 lb,d1603 lb,trivial⟩

theorem d1353 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a8a593918893715576745132301 :=
  GapBounds.node lb full 0x5a8a593918893715576745132301 0 [(0x35,0,0x355a8a593918893715576745132301),(0x3b,0xab786745,0x6b463a394916693868785614132301),(0x5b,0,0x5b5a8a593918893715576745132301)] [] []
    (by decide +kernel) ⟨d1604 lb,d1465 lb,d1605 lb,trivial⟩

theorem d1352 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab5a593918893715576745132301 :=
  GapBounds.node lb full 0xab5a593918893715576745132301 0 [(0x38,0,0xab5a59383918893715576745132301),(0x3b,0,0x5b5737177bab397989671545132301)] [] []
    (by decide +kernel) ⟨d1599 lb,d1536 lb,trivial⟩

theorem d1351 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b5a593918893715576745132301 :=
  GapBounds.node lb full 0x8b5a593918893715576745132301 0 [(0x3a,0xab7867564534,0x6b463a394916693868785614132301),(0x3b,0x78674534,0x6b463a394916693868785614132301),(0x58,0x9a8935,0x8a355b5a199a383715576745132301),(0xab,0,0xab8b5a593918893715576745132301)] [] []
    (by decide +kernel) ⟨d1465 lb,d1465 lb,d1568 lb,d1603 lb,trivial⟩

theorem d1350 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b5a593918893715576745132301 :=
  GapBounds.node lb full 0x3b5a593918893715576745132301 0 [(0x35,0x9a89,0x355b5a199a38353715576745132301),(0x8b,0x78674534,0x6b463a394916693868785614132301),(0xab,0x9a,0x8b5b5a199a38353715576745132301)] [] [(0x8a,8,8,false,[])]
    (by decide +kernel) ⟨d1541 lb,d1465 lb,d1542 lb,trivial⟩

theorem d1349 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab3a3918893715576745132301 :=
  GapBounds.node lb full 0x9bab3a3918893715576745132301 0 [(0x59,0,0x5b5737177bab397989671545132301)] [] [(0x58,8,8,false,[]),(0x89,26,26,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1348 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab3a3918893715576745132301 :=
  GapBounds.node lb full 0x5bab3a3918893715576745132301 0 [(0x59,0,0x5b5737177bab397989671545132301)] [] [(0x58,8,26,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1347 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab8b3a3918893715576745132301 :=
  GapBounds.node lb full 0xab8b3a3918893715576745132301 0 [(0x59,0x78674534,0xab6b4a394916693868785614132301),(0x5a,0,0x5aab8b3a3918893715576745132301)] [] [(0x38,8,26,true,[11]),(0x5b,8,26,false,[8]),(0x9b,8,26,false,[8])]
    (by decide +kernel) ⟨d1472 lb,d1602 lb,trivial⟩

theorem d1346 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x388b3a3918893715576745132301 :=
  GapBounds.node lb full 0x388b3a3918893715576745132301 0 [(0x59,0x78674534,0x466b4a394916693868785614132301),(0x5b,0xab9a78675645,0x343b3a4a4916693868785614132301)] [] [(0x58,8,9,false,[]),(0x5a,11,11,true,[10]),(0x8a,11,11,false,[]),(0x8b,10,10,false,[]),(0xab,8,26,true,[11])]
    (by decide +kernel) ⟨d1471 lb,d1479 lb,trivial⟩

theorem d1345 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab383918893715576745132301 :=
  GapBounds.node lb full 0x9bab383918893715576745132301 0 [(0x3a,0,0x8bab399b199a383715576745132301),(0x59,0x9b,0xab5a59383918893715576745132301)] [] [(0x35,8,8,false,[]),(0x39,8,8,false,[3]),(0x58,8,9,false,[3]),(0x89,8,26,false,[3])]
    (by decide +kernel) ⟨d1575 lb,d1599 lb,trivial⟩

theorem d1344 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8bab383918893715576745132301 :=
  GapBounds.node lb full 0x8bab383918893715576745132301 0 [(0x59,0x8a78674534,0xab6b4a394916693868785614132301)] [] [(0x35,8,8,false,[]),(0x38,8,8,false,[3]),(0x3a,8,26,true,[11]),(0x58,8,9,false,[3]),(0x5b,8,26,false,[3]),(0x9b,8,26,false,[3])]
    (by decide +kernel) ⟨d1472 lb,trivial⟩

theorem d1343 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab383918893715576745132301 :=
  GapBounds.node lb full 0x5bab383918893715576745132301 0 [(0x58,0,0x585bab383918893715576745132301),(0x59,0,0xab5a59383918893715576745132301)] [] [(0x35,8,9,true,[11]),(0x3a,8,9,true,[11]),(0x8b,8,9,false,[3]),(0x9b,8,9,false,[3])]
    (by decide +kernel) ⟨d1601 lb,d1599 lb,trivial⟩

theorem d1342 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab383918893715576745132301 :=
  GapBounds.node lb full 0x3aab383918893715576745132301 0 [(0x59,0xab5b,0x355a59383918893715576745132301),(0x5a,0,0x5a3aab383918893715576745132301),(0x9b,0,0x8bab399b199a383715576745132301)] [] [(0x58,8,9,false,[]),(0x5b,8,9,true,[11]),(0x8a,10,10,false,[]),(0x8b,8,26,true,[11]),(0xab,8,9,false,[])]
    (by decide +kernel) ⟨d1598 lb,d1600 lb,d1575 lb,trivial⟩

theorem d1341 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab8a383918893715576745132301 :=
  GapBounds.node lb full 0xab8a383918893715576745132301 0 [(0x59,0x78674534,0xab6a46394916693868785614132301)] [] [(0x35,8,8,false,[]),(0x5b,8,26,false,[3]),(0x9b,8,26,false,[3])]
    (by decide +kernel) ⟨d1468 lb,trivial⟩

theorem d1340 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a59383918893715576745132301 :=
  GapBounds.node lb full 0x5a59383918893715576745132301 0 [(0x35,0,0x355a59383918893715576745132301),(0x8b,0x78674534,0x6b463a394916693868785614132301),(0xab,0,0xab5a59383918893715576745132301)] [] [(0x3a,8,8,false,[]),(0x3b,8,8,false,[3]),(0x8a,24,24,true,[10])]
    (by decide +kernel) ⟨d1598 lb,d1465 lb,d1599 lb,trivial⟩

theorem d1339 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab353918893715576745132301 :=
  GapBounds.node lb full 0x9bab353918893715576745132301 0 [(0x3a,0,0x9b3aab353918893715576745132301),(0x59,0x9a896856,0x8b5b5a199a38353715576745132301),(0x89,0,0x9bab8a353918893715576745132301)] [] [(0x38,8,9,false,[3]),(0x39,8,9,false,[3]),(0x58,8,8,false,[])]
    (by decide +kernel) ⟨d1596 lb,d1542 lb,d1594 lb,trivial⟩

theorem d1338 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab353918893715576745132301 :=
  GapBounds.node lb full 0x5bab353918893715576745132301 0 [(0x3a,0,0x5b3aab353918893715576745132301),(0x58,0,0x585bab353918893715576745132301),(0x59,0x9a896856,0x8b5b5a199a38353715576745132301)] [] [(0x35,8,9,false,[3]),(0x38,8,9,false,[3])]
    (by decide +kernel) ⟨d1595 lb,d1597 lb,d1542 lb,trivial⟩

theorem d1337 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab353918893715576745132301 :=
  GapBounds.node lb full 0x3aab353918893715576745132301 0 [(0x59,0x9a6858,0x355b5a199a38353715576745132301),(0x5b,0,0x5b3aab353918893715576745132301),(0x8b,0,0x3aab8a353918893715576745132301),(0x9b,0,0x9b3aab353918893715576745132301)] [] [(0x58,8,8,false,[]),(0x5a,10,10,false,[]),(0x8a,8,9,false,[8]),(0xab,8,9,false,[])]
    (by decide +kernel) ⟨d1541 lb,d1595 lb,d1592 lb,d1596 lb,trivial⟩

theorem d1336 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab8a353918893715576745132301 :=
  GapBounds.node lb full 0xab8a353918893715576745132301 0 [(0x38,0,0xab388a353918893715576745132301),(0x3a,0,0x3aab8a353918893715576745132301),(0x59,0x8a78675a45,0x6b463a394916693868785614132301),(0x5b,0,0x5bab8a353918893715576745132301),(0x9b,0,0x9bab8a353918893715576745132301)] [] []
    (by decide +kernel) ⟨d1591 lb,d1592 lb,d1465 lb,d1593 lb,d1594 lb,trivial⟩

theorem d1335 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x388a353918893715576745132301 :=
  GapBounds.node lb full 0x388a353918893715576745132301 0 [(0x59,0xab78675a4534,0x466b4a394916693868785614132301),(0xab,0,0xab388a353918893715576745132301)] [] [(0x58,8,8,false,[]),(0x5a,24,24,true,[9,10]),(0x5b,10,10,true,[11]),(0x8a,8,9,false,[]),(0x8b,8,9,false,[8])]
    (by decide +kernel) ⟨d1471 lb,d1591 lb,trivial⟩

theorem d1334 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b353b3a9a583715576745132301 :=
  GapBounds.node lb full 0x8b353b3a9a583715576745132301 0 [(0x19,0,0x8b353b3a199a583715576745132301),(0x58,0,0x588b353b3a9a583715576745132301)] [] [(0x15,8,8,false,[1]),(0x18,25,25,true,[10])]
    (by decide +kernel) ⟨d1583 lb,d1590 lb,trivial⟩

theorem d1333 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a353b3a9a583715576745132301 :=
  GapBounds.node lb full 0x8a353b3a9a583715576745132301 0 [(0x19,0x9a8a78675645,0x344b3a394916693868785614132301)] [] [(0x15,8,8,false,[1]),(0x1b,25,25,false,[]),(0x58,8,11,false,[5]),(0x5b,8,8,false,[]),(0x8b,8,8,true,[11])]
    (by decide +kernel) ⟨d1467 lb,trivial⟩

theorem d1332 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a133b3a9a583715576745132301 :=
  GapBounds.node lb full 0x8a133b3a9a583715576745132301 0 [] [] [(0x38,11,11,false,[]),(0x3b,25,25,false,[]),(0x8b,25,25,true,[11])]
    (by decide +kernel) trivial

theorem d1331 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8bab9b199a583715576745132301 :=
  GapBounds.node lb full 0x8bab9b199a583715576745132301 0 [(0x3a,0,0x8b9b393a199a583715576745132301),(0x59,0x786745,0x9b4aab464916693868785614132301)] [] [(0x38,9,27,true,[8]),(0x8a,24,9,false,[9])]
    (by decide +kernel) ⟨d1581 lb,d1475 lb,trivial⟩

theorem d1330 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab599b199a583715576745132301 :=
  GapBounds.node lb full 0xab599b199a583715576745132301 0 [(0x39,0,0xab39599b199a583715576745132301),(0x3a,0x5939,0x9b35393a199a583715576745132301),(0x8b,0x786745,0x9b4aab464916693868785614132301)] [] [(0x38,9,9,true,[8]),(0x89,9,9,false,[]),(0x8a,24,9,true,[10]),(0x9a,8,25,true,[11])]
    (by decide +kernel) ⟨d1588 lb,d1578 lb,d1475 lb,trivial⟩

theorem d1329 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a599b199a583715576745132301 :=
  GapBounds.node lb full 0x9a599b199a583715576745132301 0 [(0x3b,0,0x3b9a599b199a583715576745132301)] [] [(0x38,9,9,true,[8]),(0x39,8,9,false,[3]),(0x89,9,9,false,[]),(0x8b,24,9,true,[11]),(0x9b,8,8,false,[])]
    (by decide +kernel) ⟨d1589 lb,trivial⟩

theorem d1328 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x39599b199a583715576745132301 :=
  GapBounds.node lb full 0x39599b199a583715576745132301 0 [(0x89,0x35,0x8959399b199a383715576745132301),(0xab,0,0xab39599b199a583715576745132301)] [] [(0x38,9,9,false,[]),(0x3a,8,9,false,[3]),(0x3b,8,8,false,[]),(0x8a,11,11,true,[10]),(0x8b,24,9,true,[11]),(0x9a,11,11,true,[10]),(0x9b,24,9,true,[8,11])]
    (by decide +kernel) ⟨d1572 lb,d1588 lb,trivial⟩

theorem d1327 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b3b9b199a583715576745132301 :=
  GapBounds.node lb full 0x8b3b9b199a583715576745132301 0 [(0x3a,0xab,0x9b8a393a199a583715576745132301),(0x59,0xab8978674534,0x9a344b4a166a393868785614132301),(0x8a,0xab,0x8b9b8a3a199a583715576745132301)] [] [(0x38,24,9,false,[9])]
    (by decide +kernel) ⟨d1580 lb,d1455 lb,d1585 lb,trivial⟩

theorem d1326 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b9b8a199a583715576745132301 :=
  GapBounds.node lb full 0x8b9b8a199a583715576745132301 0 [] [] [(0x38,9,10,false,[3]),(0x3a,11,11,false,[9]),(0x59,11,11,true,[10]),(0xab,11,11,false,[9])]
    (by decide +kernel) trivial

theorem d1325 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b898a199a583715576745132301 :=
  GapBounds.node lb full 0x9b898a199a583715576745132301 0 [] [] [(0x38,9,9,false,[]),(0x3a,11,11,false,[9]),(0x3b,25,25,true,[10,11]),(0xab,11,11,false,[9])]
    (by decide +kernel) trivial

theorem d1324 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab388a199a583715576745132301 :=
  GapBounds.node lb full 0xab388a199a583715576745132301 0 [] [] [(0x39,24,9,false,[3]),(0x89,24,24,false,[])]
    (by decide +kernel) trivial

theorem d1323 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b388a199a583715576745132301 :=
  GapBounds.node lb full 0x9b388a199a583715576745132301 0 [] [] [(0x39,11,11,true,[10]),(0x3b,9,10,false,[3]),(0x59,11,11,true,[10]),(0x8a,11,11,false,[9]),(0x8b,25,25,true,[10,11]),(0xab,11,11,false,[9])]
    (by decide +kernel) trivial

theorem d1322 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b9b3a199a583715576745132301 :=
  GapBounds.node lb full 0x8b9b3a199a583715576745132301 0 [(0x38,0,0x388b9b3a199a583715576745132301)] [] [(0x3b,24,9,false,[9]),(0x59,24,9,true,[11]),(0xab,24,9,false,[9])]
    (by decide +kernel) ⟨d1587 lb,trivial⟩

theorem d1321 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x599b3a199a583715576745132301 :=
  GapBounds.node lb full 0x599b3a199a583715576745132301 0 [(0x39,0,0x39599b3a199a583715576745132301),(0x3b,0x5939,0x9b35393a199a583715576745132301),(0x8a,0x8978674534,0x9a344b4a166a393868785614132301)] [] [(0x38,11,11,true,[8]),(0x89,9,9,false,[]),(0x8b,24,9,true,[11]),(0x9b,8,8,false,[])]
    (by decide +kernel) ⟨d1586 lb,d1578 lb,d1455 lb,trivial⟩

theorem d1320 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b8a3a199a583715576745132301 :=
  GapBounds.node lb full 0x9b8a3a199a583715576745132301 0 [(0x3b,0,0x9b8a393a199a583715576745132301),(0x59,0x8978674534,0x9a344b4a166a393868785614132301),(0x8b,0,0x8b9b8a3a199a583715576745132301)] [] [(0x38,24,9,false,[9])]
    (by decide +kernel) ⟨d1580 lb,d1455 lb,d1585 lb,trivial⟩

theorem d1319 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b8a3a199a583715576745132301 :=
  GapBounds.node lb full 0x8b8a3a199a583715576745132301 0 [(0x39,0,0x8b8a393a199a583715576745132301)] [] [(0x3b,25,25,true,[11]),(0x9b,9,9,false,[])]
    (by decide +kernel) ⟨d1579 lb,trivial⟩

theorem d1318 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b3b3a199a583715576745132301 :=
  GapBounds.node lb full 0x8b3b3a199a583715576745132301 0 [(0x35,0,0x8b353b3a199a583715576745132301),(0x89,0,0x898b3b3a199a583715576745132301)] [] []
    (by decide +kernel) ⟨d1583 lb,d1584 lb,trivial⟩

theorem d1317 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a3b3a199a583715576745132301 :=
  GapBounds.node lb full 0x8a3b3a199a583715576745132301 0 [(0x35,0x9a8a78675645,0x344b3a394916693868785614132301),(0x9b,0,0x9b8a393a199a583715576745132301)] [] [(0x89,9,9,false,[]),(0x8b,25,25,true,[11])]
    (by decide +kernel) ⟨d1467 lb,d1580 lb,trivial⟩

theorem d1316 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x353b3a199a583715576745132301 :=
  GapBounds.node lb full 0x353b3a199a583715576745132301 0 [(0x59,0,0x59353b3a199a583715576745132301),(0x8a,0x9a8a78675645,0x344b3a394916693868785614132301),(0x8b,0,0x8b353b3a199a583715576745132301),(0x9b,0,0x9b35393a199a583715576745132301)] [] [(0x58,11,11,false,[]),(0x5b,8,8,false,[]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1582 lb,d1467 lb,d1583 lb,d1578 lb,trivial⟩

theorem d1315 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b393a199a583715576745132301 :=
  GapBounds.node lb full 0x9b393a199a583715576745132301 0 [(0x35,0,0x9b35393a199a583715576745132301),(0x59,0x5939,0x9b35393a199a583715576745132301),(0x8a,0,0x9b8a393a199a583715576745132301),(0x8b,0,0x8b9b393a199a583715576745132301)] [] [(0x38,9,9,false,[])]
    (by decide +kernel) ⟨d1578 lb,d1578 lb,d1580 lb,d1581 lb,trivial⟩

theorem d1314 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b393a199a583715576745132301 :=
  GapBounds.node lb full 0x8b393a199a583715576745132301 0 [] [] [(0x35,24,9,true,[11]),(0x38,24,9,true,[11]),(0x9b,24,9,false,[3]),(0xab,24,9,false,[3])]
    (by decide +kernel) trivial

theorem d1313 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a393a199a583715576745132301 :=
  GapBounds.node lb full 0x8a393a199a583715576745132301 0 [(0x35,0x8978675645,0x9a34464a166a393868785614132301),(0x8b,0,0x8b8a393a199a583715576745132301),(0x9b,0,0x9b8a393a199a583715576745132301)] [] [(0x38,9,9,false,[]),(0x3b,9,9,false,[3]),(0x89,25,25,true,[9])]
    (by decide +kernel) ⟨d1450 lb,d1579 lb,d1580 lb,trivial⟩

theorem d1312 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x35393a199a583715576745132301 :=
  GapBounds.node lb full 0x35393a199a583715576745132301 0 [(0x5b,0,0x5b35393a199a583715576745132301),(0x8a,0x8978675645,0x9a34464a166a393868785614132301),(0x9b,0,0x9b35393a199a583715576745132301)] [] [(0x58,9,9,false,[]),(0x59,8,8,false,[]),(0x89,25,25,true,[9,10]),(0x8b,24,9,true,[11])]
    (by decide +kernel) ⟨d1577 lb,d1450 lb,d1578 lb,trivial⟩

theorem d1311 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a383a199a583715576745132301 :=
  GapBounds.node lb full 0x8a383a199a583715576745132301 0 [] [] [(0x39,24,9,false,[3]),(0x3b,11,11,false,[3]),(0x89,24,24,false,[]),(0x8b,25,25,true,[11]),(0x9b,11,11,false,[9])]
    (by decide +kernel) trivial

theorem d1310 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b355b5a9a383715576745132301 :=
  GapBounds.node lb full 0x8b355b5a9a383715576745132301 0 [(0x19,0,0x8b355b5a199a383715576745132301),(0x58,0,0x588b355b5a9a383715576745132301)] [] [(0x15,8,8,false,[1]),(0x18,25,25,true,[10])]
    (by decide +kernel) ⟨d1569 lb,d1576 lb,trivial⟩

theorem d1309 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a355b5a9a383715576745132301 :=
  GapBounds.node lb full 0x8a355b5a9a383715576745132301 0 [(0x19,0,0x8a355b5a199a383715576745132301)] [] [(0x15,8,8,false,[1]),(0x1b,25,25,false,[]),(0x58,8,11,false,[5]),(0x5b,8,8,false,[]),(0x8b,8,8,true,[11])]
    (by decide +kernel) ⟨d1568 lb,trivial⟩

theorem d1308 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a155b5a9a383715576745132301 :=
  GapBounds.node lb full 0x8a155b5a9a383715576745132301 0 [] [] [(0x58,11,11,false,[]),(0x5b,25,25,false,[]),(0x8b,25,25,true,[11])]
    (by decide +kernel) trivial

theorem d1307 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8bab9b199a383715576745132301 :=
  GapBounds.node lb full 0x8bab9b199a383715576745132301 0 [(0x39,0,0x8bab399b199a383715576745132301),(0x5a,0x89786745,0x9b6b464a166a393868785614132301)] [] [(0x58,9,27,true,[8]),(0x8a,24,9,false,[9])]
    (by decide +kernel) ⟨d1575 lb,d1452 lb,trivial⟩

theorem d1306 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b5b9b199a383715576745132301 :=
  GapBounds.node lb full 0x8b5b9b199a383715576745132301 0 [(0x39,0xab8978675645,0x9a344b4a166a393868785614132301),(0x5a,0xab89786745,0x9a6b464a166a393868785614132301),(0x8a,0xab8978675645,0x9b9a4b4a166a393868785614132301)] [] [(0x58,24,9,false,[9])]
    (by decide +kernel) ⟨d1455 lb,d1451 lb,d1456 lb,trivial⟩

theorem d1305 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab399b199a383715576745132301 :=
  GapBounds.node lb full 0xab399b199a383715576745132301 0 [(0x59,0,0xab59399b199a383715576745132301),(0x5a,0x8978675645,0x6b34464a166a393868785614132301),(0x8b,0,0x8bab399b199a383715576745132301)] [] [(0x58,9,9,true,[8]),(0x89,9,9,false,[]),(0x8a,24,9,true,[10]),(0x9a,8,25,true,[11])]
    (by decide +kernel) ⟨d1573 lb,d1449 lb,d1575 lb,trivial⟩

theorem d1304 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a399b199a383715576745132301 :=
  GapBounds.node lb full 0x9a399b199a383715576745132301 0 [(0x5b,0,0x5b9a399b199a383715576745132301)] [] [(0x58,9,9,true,[8]),(0x59,8,9,false,[5]),(0x89,9,9,false,[]),(0x8b,24,9,true,[11]),(0x9b,8,8,false,[])]
    (by decide +kernel) ⟨d1574 lb,trivial⟩

theorem d1303 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x59399b199a383715576745132301 :=
  GapBounds.node lb full 0x59399b199a383715576745132301 0 [(0x89,0,0x8959399b199a383715576745132301),(0xab,0,0xab59399b199a383715576745132301)] [] [(0x58,9,9,false,[]),(0x5a,8,9,false,[5]),(0x5b,8,8,false,[]),(0x8a,11,11,true,[10]),(0x8b,24,9,true,[11]),(0x9a,11,11,true,[10]),(0x9b,24,9,true,[8,11])]
    (by decide +kernel) ⟨d1572 lb,d1573 lb,trivial⟩

theorem d1302 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b9b8a199a383715576745132301 :=
  GapBounds.node lb full 0x8b9b8a199a383715576745132301 0 [] [] [(0x39,11,11,true,[10]),(0x58,9,10,false,[5]),(0x5a,11,11,false,[9]),(0xab,11,11,false,[9])]
    (by decide +kernel) trivial

theorem d1301 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b9b8a199a383715576745132301 :=
  GapBounds.node lb full 0x5b9b8a199a383715576745132301 0 [(0x58,0,0x585b9b8a199a383715576745132301)] [] [(0x39,11,11,true,[10]),(0x5a,11,11,false,[9]),(0xab,11,11,false,[9])]
    (by decide +kernel) ⟨d1571 lb,trivial⟩

theorem d1300 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b898a199a383715576745132301 :=
  GapBounds.node lb full 0x9b898a199a383715576745132301 0 [] [] [(0x58,9,9,false,[]),(0x5a,11,11,false,[9]),(0x5b,25,25,true,[10,11]),(0xab,11,11,false,[9])]
    (by decide +kernel) trivial

theorem d1299 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b588a199a383715576745132301 :=
  GapBounds.node lb full 0x9b588a199a383715576745132301 0 [] [] [(0x39,11,11,true,[10]),(0x59,11,11,true,[10]),(0x5b,9,10,false,[5]),(0x8a,11,11,false,[9]),(0x8b,25,25,true,[10,11]),(0xab,11,11,false,[9])]
    (by decide +kernel) trivial

theorem d1298 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b8a5a199a383715576745132301 :=
  GapBounds.node lb full 0x8b8a5a199a383715576745132301 0 [(0x59,0x89786745,0x9b9a464a166a393868785614132301)] [] [(0x5b,25,25,true,[11]),(0x9b,9,9,false,[])]
    (by decide +kernel) ⟨d1453 lb,trivial⟩

theorem d1297 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b5b5a199a383715576745132301 :=
  GapBounds.node lb full 0x8b5b5a199a383715576745132301 0 [(0x35,0,0x8b355b5a199a383715576745132301),(0x89,0,0x898b5b5a199a383715576745132301)] [] []
    (by decide +kernel) ⟨d1569 lb,d1570 lb,trivial⟩

theorem d1296 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a5b5a199a383715576745132301 :=
  GapBounds.node lb full 0x8a5b5a199a383715576745132301 0 [(0x35,0,0x8a355b5a199a383715576745132301),(0x9b,0x89786745,0x9a6b464a166a393868785614132301)] [] [(0x89,9,9,false,[]),(0x8b,25,25,true,[11])]
    (by decide +kernel) ⟨d1568 lb,d1451 lb,trivial⟩

theorem d1295 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355b5a199a383715576745132301 :=
  GapBounds.node lb full 0x355b5a199a383715576745132301 0 [(0x59,0,0x59355b5a199a383715576745132301),(0x8a,0,0x8a355b5a199a383715576745132301),(0x8b,0,0x8b355b5a199a383715576745132301),(0x9b,0x89786745,0x6b34464a166a393868785614132301)] [] [(0x58,11,11,false,[]),(0x5b,8,8,false,[]),(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1567 lb,d1568 lb,d1569 lb,d1449 lb,trivial⟩

theorem d1294 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a585a199a383715576745132301 :=
  GapBounds.node lb full 0x8a585a199a383715576745132301 0 [] [] [(0x59,24,9,false,[5]),(0x5b,11,11,false,[5]),(0x89,24,24,false,[]),(0x8b,25,25,true,[11]),(0x9b,11,11,false,[9])]
    (by decide +kernel) trivial

theorem d1293 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b5b1aab89383715576745132301 :=
  GapBounds.node lb full 0x9b5b1aab89383715576745132301 0 [] [] [(0x59,24,24,false,[]),(0x5a,24,10,false,[5]),(0x9a,24,24,false,[])]
    (by decide +kernel) trivial

theorem d1292 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b1aab5989383715576745132301 :=
  GapBounds.node lb full 0x5b1aab5989383715576745132301 0 [] [] [(0x5a,24,10,false,[5])]
    (by decide +kernel) trivial

theorem d1291 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a9b1aab59383715576745132301 :=
  GapBounds.node lb full 0x9a9b1aab59383715576745132301 0 [] [] [(0x39,8,8,true,[11]),(0x89,10,10,false,[]),(0x8a,26,26,true,[10,11]),(0x8b,8,8,false,[3])]
    (by decide +kernel) trivial

theorem d1290 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a8b1aab59383715576745132301 :=
  GapBounds.node lb full 0x8a8b1aab59383715576745132301 0 [] [] [(0x58,9,9,true,[11]),(0x89,10,10,false,[]),(0x9a,26,26,true,[10,11]),(0x9b,9,9,false,[5])]
    (by decide +kernel) trivial

theorem d1289 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b1aab8959383715576745132301 :=
  GapBounds.node lb full 0x8b1aab8959383715576745132301 0 [(0x8a,0,0x8a8b1aab8959383715576745132301)] [] []
    (by decide +kernel) ⟨d1566 lb,trivial⟩

theorem d1288 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b199bab89353715576745132301 :=
  GapBounds.node lb full 0x5b199bab89353715576745132301 0 [] [] [(0x35,24,24,false,[]),(0x39,8,9,false,[8]),(0x59,24,24,true,[9])]
    (by decide +kernel) trivial

theorem d1287 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x39199bab89353715576745132301 :=
  GapBounds.node lb full 0x39199bab89353715576745132301 0 [(0x9b,0x231202,0x9bab033a3989353715576745132301)] [] [(0x38,8,9,true,[5]),(0x3a,10,11,true,[5]),(0x59,8,9,false,[8]),(0x5b,8,9,false,[8])]
    (by decide +kernel) ⟨d1563 lb,trivial⟩

theorem d1286 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab5a5989353715576745132301 :=
  GapBounds.node lb full 0x3bab5a5989353715576745132301 0 [(0x15,0,0x5b5737177bab397989671545132301),(0x18,0,0x5b5737177bab397989671545132301),(0x1a,0,0x5b5737177bab397989671545132301)] [] [(0x13,24,24,false,[])]
    (by decide +kernel) ⟨d1536 lb,d1536 lb,d1536 lb,trivial⟩

theorem d1285 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b3a5a5989353715576745132301 :=
  GapBounds.node lb full 0x3b3a5a5989353715576745132301 0 [(0x15,0,0x153b3a5a5989353715576745132301),(0x18,0,0x153b3a5a5989353715576745132301)] [] [(3,11,11,true,[10]),(0x13,11,11,true,[10]),(0x1b,24,24,false,[]),(0x23,11,11,true,[10]),(0x34,11,11,true,[10]),(0x35,11,11,true,[10]),(0x36,11,11,true,[10]),(0x38,11,11,true,[10]),(0xab,11,11,false,[3])]
    (by decide +kernel) ⟨d1565 lb,d1565 lb,trivial⟩

theorem d1284 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b155a5989353715576745132301 :=
  GapBounds.node lb full 0x5b155a5989353715576745132301 0 [(5,0xab9a45251501,0x585b5a8a1889353715576745132301),(0x25,0xab9a4525,0x585b5a8a1889353715576745132301),(0x45,0xab9a45,0x585b5a8a1889353715576745132301),(0x56,0xab9a,0x585b5a8a1889353715576745132301),(0x58,0x786745,0x466b4a394916693868785614132301),(0xab,0,0xab5b155a5989353715576745132301)] [] [(0x3a,24,10,false,[5]),(0x3b,10,11,false,[5])]
    (by decide +kernel) ⟨d1562 lb,d1562 lb,d1562 lb,d1562 lb,d1471 lb,d1564 lb,trivial⟩

theorem d1283 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3aab3989353715576745132301 :=
  GapBounds.node lb full 0x9b3aab3989353715576745132301 0 [(0x18,0,0x9b3aab391889353715576745132301),(0x59,0x9a685613,0x8b5b5a199a38353715576745132301),(0x9a,0x897a695847251603,0x242b6b686a04488a9a784656341201)] [] [(0x19,24,24,false,[1]),(0x1a,24,24,false,[]),(0x5a,10,10,false,[])]
    (by decide +kernel) ⟨d1560 lb,d1542 lb,d1415 lb,trivial⟩

theorem d1282 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3aab3989353715576745132301 :=
  GapBounds.node lb full 0x5b3aab3989353715576745132301 0 [(0x18,0,0x5b3aab391889353715576745132301),(0x59,0x9a685613,0x8b5b5a199a38353715576745132301)] [] [(0x15,0,1,false,[0,1]),(0x1a,24,24,true,[9]),(0x5a,8,9,false,[8])]
    (by decide +kernel) ⟨d1558 lb,d1542 lb,trivial⟩

theorem d1281 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab593989353715576745132301 :=
  GapBounds.node lb full 0x5bab593989353715576745132301 0 [(0x18,0x9a896856,0x8b5b5a199a38353715576745132301),(0x1a,0,0x5b5737177bab397989671545132301),(0x3a,0x9a685613,0x8b5b5a199a38353715576745132301)] [] [(0x13,24,24,false,[]),(0x15,24,24,false,[1]),(0x35,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1542 lb,d1536 lb,d1542 lb,trivial⟩

theorem d1280 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab593989353715576745132301 :=
  GapBounds.node lb full 0x3aab593989353715576745132301 0 [(0x18,0x9a6858,0x355b5a199a38353715576745132301),(0x5b,0x9a685613,0x8b5b5a199a38353715576745132301)] [] [(0x1a,24,24,false,[]),(0x1b,24,24,false,[1]),(0x5a,10,10,false,[]),(0xab,8,9,false,[8])]
    (by decide +kernel) ⟨d1541 lb,d1542 lb,trivial⟩

theorem d1279 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab5a593989353715576745132301 :=
  GapBounds.node lb full 0xab5a593989353715576745132301 0 [(0x18,0,0x5b5737177bab397989671545132301)] [] [(0x13,24,24,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1278 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab3a3989353715576745132301 :=
  GapBounds.node lb full 0x9bab3a3989353715576745132301 0 [(3,0,0x9bab033a3989353715576745132301),(0x13,0x231202,0x9bab033a3989353715576745132301),(0x18,0,0x9bab3a391889353715576745132301),(0x1a,0,0x9bab3a391889353715576745132301),(0x23,2,0x9bab033a3989353715576745132301),(0x34,0x2302,0x9bab033a3989353715576745132301),(0x36,0x2302,0x9bab033a3989353715576745132301),(0x38,0x2302,0x9bab033a3989353715576745132301),(0x3a,0x2302,0x9bab033a3989353715576745132301)] [] [(0x19,24,24,false,[]),(0x59,8,9,false,[3,8])]
    (by decide +kernel) ⟨d1563 lb,d1563 lb,d1551 lb,d1551 lb,d1563 lb,d1563 lb,d1563 lb,d1563 lb,d1563 lb,trivial⟩

theorem d1277 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab033a3989353715576745132301 :=
  GapBounds.node lb full 0xab033a3989353715576745132301 1 [(0x9b,0,0x9bab033a3989353715576745132301)] [] [(0x13,0,0,false,[1]),(0x18,8,9,true,[5]),(0x1a,10,11,true,[5,9]),(0x35,0,0,false,[]),(0x59,8,9,false,[8]),(0x5b,8,9,false,[8])]
    (by decide +kernel) ⟨d1563 lb,trivial⟩

theorem d1276 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b9bab1889353715576745132301 :=
  GapBounds.node lb full 0x5b9bab1889353715576745132301 0 [] [] [(0x35,24,24,false,[]),(0x38,8,8,false,[]),(0x39,8,9,false,[3]),(0x58,8,26,false,[]),(0x59,24,24,true,[9]),(0x89,8,8,false,[8])]
    (by decide +kernel) trivial

theorem d1275 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x585bab1889353715576745132301 :=
  GapBounds.node lb full 0x585bab1889353715576745132301 0 [(5,0xab8b45251501,0x585b5a8a1889353715576745132301),(0x25,0xab8b4525,0x585b5a8a1889353715576745132301),(0x39,0,0x585bab391889353715576745132301),(0x45,0xab8b45,0x585b5a8a1889353715576745132301),(0x56,0xab8b,0x585b5a8a1889353715576745132301),(0x5a,0xab8b,0x585b5a8a1889353715576745132301)] [] [(0x35,8,8,false,[]),(0x38,8,26,false,[]),(0x59,8,8,false,[5]),(0x89,8,26,true,[9])]
    (by decide +kernel) ⟨d1562 lb,d1562 lb,d1561 lb,d1562 lb,d1562 lb,d1562 lb,trivial⟩

theorem d1274 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3bab1889353715576745132301 :=
  GapBounds.node lb full 0x9b3bab1889353715576745132301 0 [(0x39,0,0x9bab3a391889353715576745132301),(0x59,0,0x5b5737177bab397989671545132301)] [] [(0x38,0,1,false,[0,3]),(0x58,8,8,false,[]),(0x89,8,26,false,[8])]
    (by decide +kernel) ⟨d1551 lb,d1536 lb,trivial⟩

theorem d1273 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3bab1889353715576745132301 :=
  GapBounds.node lb full 0x5b3bab1889353715576745132301 0 [(0x59,0,0x5b5737177bab397989671545132301)] [] [(0x38,0,1,false,[0,3]),(0x39,10,11,false,[3,10]),(0x58,8,8,false,[]),(0x89,0,1,false,[0])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1272 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x393bab1889353715576745132301 :=
  GapBounds.node lb full 0x393bab1889353715576745132301 0 [(0x9b,0,0x9bab3a391889353715576745132301)] [] [(3,8,9,true,[5,11]),(0x23,8,9,true,[5,11]),(0x34,8,9,true,[5,11]),(0x36,8,9,true,[5,11]),(0x38,8,9,true,[5,11]),(0x3a,8,9,true,[5,11]),(0x58,8,8,false,[]),(0x59,10,11,false,[3,10]),(0x5b,10,11,false,[3,10])]
    (by decide +kernel) ⟨d1551 lb,trivial⟩

theorem d1271 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab8a1889353715576745132301 :=
  GapBounds.node lb full 0x5bab8a1889353715576745132301 0 [(0x39,0,0x5bab8a391889353715576745132301)] [] [(0x35,26,26,false,[]),(0x59,26,26,true,[9])]
    (by decide +kernel) ⟨d1557 lb,trivial⟩

theorem d1270 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a8a1889353715576745132301 :=
  GapBounds.node lb full 0x9b9a8a1889353715576745132301 0 [(0x3b,0xab,0x9b898a199a38353715576745132301)] [] [(0x39,8,9,true,[5]),(0x5a,8,9,false,[9]),(0x5b,8,9,false,[9])]
    (by decide +kernel) ⟨d1543 lb,trivial⟩

theorem d1269 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a9a8a1889353715576745132301 :=
  GapBounds.node lb full 0x5a9a8a1889353715576745132301 0 [(0x3b,0xab9a89,0x5bab9b199a38353715576745132301)] [] [(0x35,24,24,false,[]),(0x39,8,9,false,[3]),(0x59,24,24,true,[9]),(0x5b,8,26,true,[11]),(0x9b,8,9,false,[9])]
    (by decide +kernel) ⟨d1547 lb,trivial⟩

theorem d1268 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b5a8a1889353715576745132301 :=
  GapBounds.node lb full 0x5b5a8a1889353715576745132301 0 [(0x39,0,0x5b5a8a391889353715576745132301),(0x58,0,0x585b5a8a1889353715576745132301)] [] [(0x3b,8,26,true,[11]),(0x9b,8,26,true,[11])]
    (by decide +kernel) ⟨d1555 lb,d1562 lb,trivial⟩

theorem d1267 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b3a8a1889353715576745132301 :=
  GapBounds.node lb full 0x3b3a8a1889353715576745132301 0 [(3,0x9b89231301,0x9a399b199a38353715576745132301),(0x23,0x9b8923,0x9a399b199a38353715576745132301),(0x34,0x9b89,0x9a399b199a38353715576745132301),(0x36,0x9b89,0x9a399b199a38353715576745132301),(0x39,0x9b89,0x9a399b199a38353715576745132301),(0x9b,0x9a,0xab8a38391889353715576745132301)] [] [(0x38,8,10,true,[5]),(0x59,8,10,false,[8]),(0x5a,8,10,false,[8]),(0x5b,8,8,true,[11])]
    (by decide +kernel) ⟨d1544 lb,d1544 lb,d1544 lb,d1544 lb,d1544 lb,d1549 lb,trivial⟩

theorem d1266 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a58591889353715576745132301 :=
  GapBounds.node lb full 0x3a58591889353715576745132301 0 [(0x35,0xab8a7867564534,0x466b4a394916693868785614132301),(0x8b,0x786745,0x6b463a394916693868785614132301),(0xab,0x8a78674534,0x6b463a394916693868785614132301)] [] [(0x5a,8,8,false,[]),(0x5b,8,8,false,[5]),(0x8a,8,9,false,[5])]
    (by decide +kernel) ⟨d1471 lb,d1465 lb,d1465 lb,trivial⟩

theorem d1265 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab391889353715576745132301 :=
  GapBounds.node lb full 0x9bab391889353715576745132301 0 [(0x38,0,0x9bab38391889353715576745132301),(0x39,0,0x9bab3a391889353715576745132301),(0x3a,0,0x9b3aab391889353715576745132301),(0x59,0x9a896856,0x8b5b5a199a38353715576745132301),(0x89,0x9a7a69584736251303,0x242b6b686a04488a9a784656341201)] [] [(0x58,8,8,false,[])]
    (by decide +kernel) ⟨d1550 lb,d1551 lb,d1560 lb,d1542 lb,d1415 lb,trivial⟩

theorem d1264 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab391889353715576745132301 :=
  GapBounds.node lb full 0x5bab391889353715576745132301 0 [(0x3a,0,0x5b3aab391889353715576745132301),(0x58,0,0x585bab391889353715576745132301),(0x59,0x9a896856,0x8b5b5a199a38353715576745132301)] [] [(0x35,8,9,false,[3]),(0x38,8,9,false,[3])]
    (by decide +kernel) ⟨d1558 lb,d1561 lb,d1542 lb,trivial⟩

theorem d1263 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3aab391889353715576745132301 :=
  GapBounds.node lb full 0x3aab391889353715576745132301 0 [(0x59,0x9a6858,0x355b5a199a38353715576745132301),(0x5b,0,0x5b3aab391889353715576745132301),(0x8a,0,0x8a3aab391889353715576745132301),(0x8b,0,0x3aab8a391889353715576745132301),(0x9b,0,0x9b3aab391889353715576745132301)] [] [(0x58,8,8,false,[]),(0x5a,8,8,true,[10]),(0xab,8,9,true,[5])]
    (by decide +kernel) ⟨d1541 lb,d1558 lb,d1559 lb,d1556 lb,d1560 lb,trivial⟩

theorem d1262 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab8a391889353715576745132301 :=
  GapBounds.node lb full 0xab8a391889353715576745132301 0 [(0x38,0,0xab388a391889353715576745132301),(0x3a,0,0x3aab8a391889353715576745132301),(0x59,0x8a78675a45,0x6b463a394916693868785614132301),(0x5b,0,0x5bab8a391889353715576745132301),(0x9b,0x9a7a69584736251303,0x242b6b686a04488a9a784656341201)] [] []
    (by decide +kernel) ⟨d1554 lb,d1556 lb,d1465 lb,d1557 lb,d1415 lb,trivial⟩

theorem d1261 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a8a391889353715576745132301 :=
  GapBounds.node lb full 0x5a8a391889353715576745132301 0 [(0x38,0,0x5a388a391889353715576745132301),(0x5b,0,0x5b5a8a391889353715576745132301)] [] [(0x35,8,9,false,[3]),(0x3b,8,9,false,[3])]
    (by decide +kernel) ⟨d1552 lb,d1555 lb,trivial⟩

theorem d1260 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x388a391889353715576745132301 :=
  GapBounds.node lb full 0x388a391889353715576745132301 0 [(0x59,0xab78675a4534,0x466b4a394916693868785614132301),(0x5a,0,0x5a388a391889353715576745132301),(0x8b,0,0x8b388a391889353715576745132301),(0xab,0,0xab388a391889353715576745132301)] [] [(0x58,8,8,false,[]),(0x5b,8,8,true,[11]),(0x8a,8,9,true,[5])]
    (by decide +kernel) ⟨d1471 lb,d1552 lb,d1553 lb,d1554 lb,trivial⟩

theorem d1259 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab3a391889353715576745132301 :=
  GapBounds.node lb full 0xab3a391889353715576745132301 0 [(0x9b,0,0x9bab3a391889353715576745132301)] [] [(3,8,9,true,[5]),(0x23,8,9,true,[5]),(0x34,8,9,true,[5]),(0x36,8,9,true,[5]),(0x38,8,9,true,[5]),(0x3a,8,9,true,[5]),(0x58,8,8,false,[]),(0x59,8,9,false,[3]),(0x5b,8,9,false,[3])]
    (by decide +kernel) ⟨d1551 lb,trivial⟩

theorem d1258 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b3a391889353715576745132301 :=
  GapBounds.node lb full 0x8b3a391889353715576745132301 0 [(0xab,0,0xab8a38391889353715576745132301)] [] [(3,8,9,true,[5]),(0x23,8,9,true,[5]),(0x34,8,9,true,[5]),(0x36,8,9,true,[5]),(0x38,8,9,true,[5]),(0x3b,8,9,true,[5]),(0x59,8,9,false,[3]),(0x5a,8,8,true,[10]),(0x5b,8,9,false,[3])]
    (by decide +kernel) ⟨d1549 lb,trivial⟩

theorem d1257 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab38391889353715576745132301 :=
  GapBounds.node lb full 0xab38391889353715576745132301 0 [(0x8b,0,0xab8a38391889353715576745132301),(0x9b,0,0x9bab38391889353715576745132301)] [] [(3,8,9,true,[5]),(0x23,8,9,true,[5]),(0x34,8,9,true,[5]),(0x36,8,9,true,[5]),(0x3a,8,9,true,[5]),(0x3b,8,9,true,[5]),(0x58,8,8,false,[]),(0x59,8,9,false,[3]),(0x5b,8,9,false,[3])]
    (by decide +kernel) ⟨d1549 lb,d1550 lb,trivial⟩

theorem d1256 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a38391889353715576745132301 :=
  GapBounds.node lb full 0x8a38391889353715576745132301 0 [(0xab,0,0xab8a38391889353715576745132301)] [] [(3,8,9,true,[5]),(0x23,8,9,true,[5]),(0x34,8,9,true,[5]),(0x36,8,9,true,[5]),(0x38,8,9,true,[5]),(0x3b,8,9,true,[5]),(0x59,8,9,false,[3]),(0x5a,8,9,false,[3]),(0x5b,8,8,true,[11])]
    (by decide +kernel) ⟨d1549 lb,trivial⟩

theorem d1255 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b5b5a9a38353715576745132301 :=
  GapBounds.node lb full 0x8b5b5a9a38353715576745132301 0 [(0x15,0x896856,0x8b5b5a199a38353715576745132301),(0x19,0,0x8b5b5a199a38353715576745132301),(0x35,0x89685613,0x8b5b5a199a38353715576745132301),(0x39,0x13,0x8b5b5a199a38353715576745132301)] [] [(0x18,0,1,false,[0,1])]
    (by decide +kernel) ⟨d1542 lb,d1542 lb,d1542 lb,d1542 lb,trivial⟩

theorem d1254 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x155b5a9a38353715576745132301 :=
  GapBounds.node lb full 0x155b5a9a38353715576745132301 0 [(0x39,0,0x355b5a199a38353715576745132301),(0x8b,0x896856,0x8b5b5a199a38353715576745132301)] [] [(0x58,11,11,false,[]),(0x5b,0,1,false,[0])]
    (by decide +kernel) ⟨d1541 lb,d1542 lb,trivial⟩

theorem d1253 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab9b199a38353715576745132301 :=
  GapBounds.node lb full 0xab9b199a38353715576745132301 0 [(0x39,0,0xab399b199a38353715576745132301),(0x3a,0,0x3aab9b199a38353715576745132301),(0x5a,0x9a8a786745,0x6b463a394916693868785614132301),(0x5b,0,0x5bab9b199a38353715576745132301),(0x8a,0,0x9b898a199a38353715576745132301),(0x8b,0,0x8bab9b199a38353715576745132301)] [] [(0x58,8,8,false,[3])]
    (by decide +kernel) ⟨d1545 lb,d1546 lb,d1465 lb,d1547 lb,d1543 lb,d1548 lb,trivial⟩

theorem d1252 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b9b199a38353715576745132301 :=
  GapBounds.node lb full 0x8b9b199a38353715576745132301 0 [(0x8a,0xab,0x9b898a199a38353715576745132301)] [] [(0x39,24,9,true,[11]),(0x58,24,24,true,[8,11]),(0x5a,9,11,false,[9]),(0x5b,24,9,false,[9]),(0xab,24,9,false,[9])]
    (by decide +kernel) ⟨d1543 lb,trivial⟩

theorem d1251 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b9b199a38353715576745132301 :=
  GapBounds.node lb full 0x5b9b199a38353715576745132301 0 [(0x39,0xab9a8a78674534,0x466b4a394916693868785614132301),(0x5a,0xab9a8a786745,0x6b463a394916693868785614132301),(0x8a,0xab9a8a78674534,0xab6b4a394916693868785614132301)] [] [(0x58,9,11,false,[9])]
    (by decide +kernel) ⟨d1471 lb,d1465 lb,d1472 lb,trivial⟩

theorem d1250 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x399b199a38353715576745132301 :=
  GapBounds.node lb full 0x399b199a38353715576745132301 0 [(0x5a,0x9a8a78674534,0x466b4a394916693868785614132301),(0x5b,0xab9a8a78674534,0x466b4a394916693868785614132301),(0x9a,0,0x9a399b199a38353715576745132301),(0xab,0,0xab399b199a38353715576745132301)] [] [(0x58,8,8,false,[]),(0x59,8,8,true,[9]),(0x89,9,9,false,[]),(0x8a,11,11,true,[10]),(0x8b,24,9,true,[11]),(0x9b,8,8,false,[])]
    (by decide +kernel) ⟨d1471 lb,d1471 lb,d1544 lb,d1545 lb,trivial⟩

theorem d1249 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab8a199a38353715576745132301 :=
  GapBounds.node lb full 0xab8a199a38353715576745132301 0 [] [] [(0x58,24,24,true,[8]),(0x59,9,9,false,[]),(0x89,24,9,false,[8])]
    (by decide +kernel) trivial

theorem d1248 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b8a199a38353715576745132301 :=
  GapBounds.node lb full 0x8b8a199a38353715576745132301 0 [(0x9b,0,0x9b898a199a38353715576745132301)] [] [(0x38,11,11,true,[10]),(0x59,9,9,false,[]),(0x5a,11,11,false,[8]),(0x5b,9,10,false,[8]),(0xab,11,11,false,[8])]
    (by decide +kernel) ⟨d1543 lb,trivial⟩

theorem d1247 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x898a199a38353715576745132301 :=
  GapBounds.node lb full 0x898a199a38353715576745132301 0 [(0x9b,0,0x9b898a199a38353715576745132301)] [] [(0x38,24,9,true,[10]),(0x58,8,8,false,[3]),(0x59,9,10,false,[8]),(0x5a,24,9,false,[8]),(0x5b,9,9,true,[11]),(0x8b,8,8,false,[3,8]),(0xab,24,9,false,[8])]
    (by decide +kernel) ⟨d1543 lb,trivial⟩

theorem d1246 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5a8a199a38353715576745132301 :=
  GapBounds.node lb full 0x5a8a199a38353715576745132301 0 [] [] [(0x58,24,24,true,[8]),(0x59,9,9,false,[]),(0x5b,9,9,true,[11]),(0x89,24,9,false,[8]),(0x8b,11,11,false,[8]),(0x9b,11,11,false,[9])]
    (by decide +kernel) trivial

theorem d1245 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b5a199a38353715576745132301 :=
  GapBounds.node lb full 0x5b5a199a38353715576745132301 0 [(0x35,0,0x355b5a199a38353715576745132301),(0x8b,0,0x8b5b5a199a38353715576745132301),(0x9b,0x9a8a786745,0x6b463a394916693868785614132301)] [] [(0x89,9,9,false,[])]
    (by decide +kernel) ⟨d1541 lb,d1542 lb,d1465 lb,trivial⟩

theorem d1244 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b1aab8938353715576745132301 :=
  GapBounds.node lb full 0x9b1aab8938353715576745132301 0 [(0x59,0,0x5b5737177bab397989671545132301)] [] [(0x5a,10,10,false,[]),(0x9a,24,10,false,[9])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1243 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b1aab8938353715576745132301 :=
  GapBounds.node lb full 0x5b1aab8938353715576745132301 0 [(0x59,0,0x5b5737177bab397989671545132301),(0x5a,0x9b78674534,0x6b463a394916693868785614132301)] [] []
    (by decide +kernel) ⟨d1536 lb,d1465 lb,trivial⟩

theorem d1242 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab598938353715576745132301 :=
  GapBounds.node lb full 0x5bab598938353715576745132301 0 [(0x1a,0,0x5b5737177bab397989671545132301),(0x3a,0x2312,0x5b5737177bab397989671545132301)] [] [(0x15,24,24,false,[1])]
    (by decide +kernel) ⟨d1536 lb,d1536 lb,trivial⟩

theorem d1241 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x1aab598938353715576745132301 :=
  GapBounds.node lb full 0x1aab598938353715576745132301 0 [(0x5b,0,0x5b5737177bab397989671545132301)] [] [(0x5a,10,10,false,[]),(0xab,0,1,false,[0])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1240 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab5a598938353715576745132301 :=
  GapBounds.node lb full 0xab5a598938353715576745132301 0 [] [] []
    (by decide +kernel) trivial

theorem d1239 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x37575b177bab7989671545132301 :=
  GapBounds.node lb full 0x37575b177bab7989671545132301 0 [(0x39,0,0x5b5737177bab397989671545132301)] [] [(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1238 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7b57177bab597989671545132301 :=
  GapBounds.node lb full 0x7b57177bab597989671545132301 0 [(0x37,0,0x5b5737177bab397989671545132301)] [] [(0x57,26,26,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1237 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3757177bab597989671545132301 :=
  GapBounds.node lb full 0x3757177bab597989671545132301 0 [(0x3b,0,0x5b5737177bab397989671545132301)] [] [(0x35,16,16,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1236 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x373b177bab597989671545132301 :=
  GapBounds.node lb full 0x373b177bab597989671545132301 0 [(0x35,0,0x35373b177bab597989671545132301),(0x57,0,0x5b5737177bab397989671545132301)] [] []
    (by decide +kernel) ⟨d1540 lb,d1536 lb,trivial⟩

theorem d1235 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3705575bab597989671545132301 :=
  GapBounds.node lb full 0x3705575bab597989671545132301 1 [] [] [(0x13,0,1,false,[1]),(0x15,0,0,false,[1]),(0x35,0,18,false,[])]
    (by decide +kernel) trivial

theorem d1234 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x15573b5bab597989671545132301 :=
  GapBounds.node lb full 0x15573b5bab597989671545132301 0 [(0x35,0,0x3515573b5bab597989671545132301)] [] [(0x37,22,22,true,[7]),(0x57,0,1,false,[0])]
    (by decide +kernel) ⟨d1539 lb,trivial⟩

theorem d1233 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5573b5bab597989671545132301 :=
  GapBounds.node lb full 0x5573b5bab597989671545132301 1 [] [] [(0x13,22,22,false,[]),(0x15,0,0,false,[1]),(0x17,0,1,false,[1]),(0x35,0,18,false,[]),(0x37,22,22,true,[7]),(0x57,0,0,false,[])]
    (by decide +kernel) trivial

theorem d1232 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x575b177bab397989671545132301 :=
  GapBounds.node lb full 0x575b177bab397989671545132301 0 [(0x35,0x57,0x355b37177bab397989671545132301),(0x37,0,0x5b5737177bab397989671545132301)] [] []
    (by decide +kernel) ⟨d1537 lb,d1536 lb,trivial⟩

theorem d1231 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355b177bab397989671545132301 :=
  GapBounds.node lb full 0x355b177bab397989671545132301 0 [(0x37,0,0x37355b177bab397989671545132301),(0x57,0,0x5b5737177bab397989671545132301)] [] []
    (by decide +kernel) ⟨d1538 lb,d1536 lb,trivial⟩

theorem d1230 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b37177bab397989671545132301 :=
  GapBounds.node lb full 0x5b37177bab397989671545132301 0 [(0x35,0,0x355b37177bab397989671545132301),(0x57,0,0x5b5737177bab397989671545132301)] [] []
    (by decide +kernel) ⟨d1537 lb,d1536 lb,trivial⟩

theorem d1229 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5737177bab397989671545132301 :=
  GapBounds.node lb full 0x5737177bab397989671545132301 0 [(0x5b,0,0x5b5737177bab397989671545132301)] [] [(0x35,20,20,false,[])]
    (by decide +kernel) ⟨d1536 lb,trivial⟩

theorem d1228 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b34373bab397989671545132301 :=
  GapBounds.node lb full 0x5b34373bab397989671545132301 0 [(0x45,0,0x455b34373bab397989674514132301)] [] [(0x14,4,4,false,[1]),(0x15,22,22,false,[]),(0x17,0,1,false,[0,1]),(0x47,4,4,false,[]),(0x57,22,22,true,[7])]
    (by decide +kernel) ⟨d1422 lb,trivial⟩

theorem d1227 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b13373bab397989671545132301 :=
  GapBounds.node lb full 0x5b13373bab397989671545132301 0 [(0x35,0,0x355b13373bab397989671545132301)] [] [(0x37,0,1,false,[0]),(0x57,22,22,true,[7])]
    (by decide +kernel) ⟨d1535 lb,trivial⟩

theorem d1226 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5713373bab397989671545132301 :=
  GapBounds.node lb full 0x5713373bab397989671545132301 0 [(0x35,0,0x355713373bab397989671545132301)] [] []
    (by decide +kernel) ⟨d1534 lb,trivial⟩

theorem d1225 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b4b6b3a166a9a68785614132301 :=
  GapBounds.node lb full 0x8b4b6b3a166a9a68785614132301 0 [] [] [(0x34,4,25,false,[]),(0x38,21,21,true,[8]),(0x48,21,21,false,[])]
    (by decide +kernel) trivial

theorem d1224 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b4b6b3a166a9a68785614132301 :=
  GapBounds.node lb full 0x3b4b6b3a166a9a68785614132301 0 [] [] [(0x34,4,25,false,[])]
    (by decide +kernel) trivial

theorem d1223 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b8b8a4a6a166968785614132301 :=
  GapBounds.node lb full 0x3b8b8a4a6a166968785614132301 0 [(0x49,0x9a382705,0x8b3b39494a6a166968785614132301)] [] [(0x34,4,21,false,[]),(0x39,4,21,true,[9])]
    (by decide +kernel) ⟨d1530 lb,trivial⟩

theorem d1222 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab9b4b4a6a166968785614132301 :=
  GapBounds.node lb full 0xab9b4b4a6a166968785614132301 0 [(0x38,0,0xab9b4b4a6a16693868785614132301),(0x8a,0,0x8b9b8a4b4a6a166968785614132301)] [] [(0x9a,20,20,false,[])]
    (by decide +kernel) ⟨d1499 lb,d1533 lb,trivial⟩

theorem d1221 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b9b4b4a6a166968785614132301 :=
  GapBounds.node lb full 0x8b9b4b4a6a166968785614132301 0 [(0x38,0,0x3b9b4b4a6a16693868785614132301),(0x8a,0,0x8b9b8a4b4a6a166968785614132301)] [] [(0x89,21,21,false,[])]
    (by decide +kernel) ⟨d1498 lb,d1533 lb,trivial⟩

theorem d1220 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b9b4b4a6a166968785614132301 :=
  GapBounds.node lb full 0x3b9b4b4a6a166968785614132301 0 [(0x38,0,0x3b9b4b4a6a16693868785614132301),(0x8a,0,0x3b9b8a4b4a6a166968785614132301)] [] [(0x39,16,16,false,[])]
    (by decide +kernel) ⟨d1498 lb,d1532 lb,trivial⟩

theorem d1219 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b8a4b4a6a166968785614132301 :=
  GapBounds.node lb full 0x9b8a4b4a6a166968785614132301 0 [(0x3b,0,0x3b9b8a4b4a6a166968785614132301),(0x8b,0,0x8b9b8a4b4a6a166968785614132301)] [] [(0x89,20,9,false,[])]
    (by decide +kernel) ⟨d1532 lb,d1533 lb,trivial⟩

theorem d1218 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a39494a6a166968785614132301 :=
  GapBounds.node lb full 0x8a39494a6a166968785614132301 0 [(0x3b,0,0x8a3b39494a6a166968785614132301),(0x8b,0x382705,0x8a3b39494a6a166968785614132301)] [] [(0x34,16,16,false,[]),(0x38,20,20,true,[8]),(0x48,21,21,false,[]),(0x4b,4,21,false,[4])]
    (by decide +kernel) ⟨d1529 lb,d1529 lb,trivial⟩

theorem d1217 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b39494a6a166968785614132301 :=
  GapBounds.node lb full 0x3b39494a6a166968785614132301 0 [(0x8a,0,0x8a3b39494a6a166968785614132301),(0x8b,0,0x8b3b39494a6a166968785614132301),(0xab,0,0xab3b39494a6a166968785614132301)] [] [(0x4b,16,16,false,[])]
    (by decide +kernel) ⟨d1529 lb,d1530 lb,d1531 lb,trivial⟩

theorem d1216 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab6b4a49166968785614132301 :=
  GapBounds.node lb full 0x9bab6b4a49166968785614132301 0 [(0x38,0,0x9bab6b4a4916693868785614132301),(0x39,0,0x3bab6b4a3949166968785614132301),(0x46,0,0x9bab466b4a49166968785614132301),(0x89,0x382705,0x3bab6b4a3949166968785614132301)] [] [(0x9a,20,20,false,[])]
    (by decide +kernel) ⟨d1490 lb,d1524 lb,d1528 lb,d1524 lb,trivial⟩

theorem d1215 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab6b4a49166968785614132301 :=
  GapBounds.node lb full 0x3bab6b4a49166968785614132301 0 [(0x39,0,0x3bab6b4a3949166968785614132301),(0x46,0,0x3bab466b4a49166968785614132301),(0x89,0x382705,0x8bab6b4a3949166968785614132301)] [(0x38,0x7868453513,0x5b3aab3559893715576745132301)] [(0x3a,16,16,false,[])]
    (by decide +kernel) ⟨d1524 lb,d1527 lb,d1525 lb,trivial⟩

theorem d1214 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab466b4a49166968785614132301 :=
  GapBounds.node lb full 0xab466b4a49166968785614132301 0 [(0x38,0,0xab466b4a4916693868785614132301),(0x39,0,0xab466b4a3949166968785614132301),(0x3b,0,0x3bab466b4a49166968785614132301),(0x89,0x382705,0xab466b4a3949166968785614132301),(0x8b,0x382705,0x3bab466b4a49166968785614132301),(0x9b,0,0x9bab466b4a49166968785614132301)] [] [(0x6a,4,9,false,[6])]
    (by decide +kernel) ⟨d1488 lb,d1523 lb,d1527 lb,d1523 lb,d1527 lb,d1528 lb,trivial⟩

theorem d1213 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b4aab4649166968785614132301 :=
  GapBounds.node lb full 0x9b4aab4649166968785614132301 0 [(0x38,0,0x9b4aab464916693868785614132301),(0x9a,0,0x9a9b4aab4649166968785614132301)] [] [(0x69,4,26,false,[]),(0x6a,10,10,false,[])]
    (by decide +kernel) ⟨d1475 lb,d1526 lb,trivial⟩

theorem d1212 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab6b4a3949166968785614132301 :=
  GapBounds.node lb full 0xab6b4a3949166968785614132301 0 [(0x38,0,0xab6b4a394916693868785614132301),(0x3b,0,0x3bab6b4a3949166968785614132301),(0x46,0,0xab466b4a3949166968785614132301),(0x8b,0,0x8bab6b4a3949166968785614132301)] [] [(0x3a,16,10,false,[4])]
    (by decide +kernel) ⟨d1472 lb,d1524 lb,d1523 lb,d1525 lb,trivial⟩

theorem d1211 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x466b4a3949166968785614132301 :=
  GapBounds.node lb full 0x466b4a3949166968785614132301 0 [(0x38,0,0x466b4a394916693868785614132301),(0xab,0,0xab466b4a3949166968785614132301)] [] [(0x36,16,16,false,[]),(0x3a,20,20,true,[10]),(0x3b,4,25,true,[11]),(0x6a,11,11,false,[]),(0x6b,10,10,false,[])]
    (by decide +kernel) ⟨d1471 lb,d1523 lb,trivial⟩

theorem d1210 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab463949166968785614132301 :=
  GapBounds.node lb full 0x6bab463949166968785614132301 0 [(0x38,0x6a,0xab6b4a394916693868785614132301)] [] [(0x34,16,16,false,[]),(0x36,16,16,false,[]),(0x3b,4,26,false,[4]),(0x46,4,4,false,[4]),(0x4a,4,26,true,[11]),(0x8b,4,26,false,[4])]
    (by decide +kernel) ⟨d1472 lb,trivial⟩

theorem d1209 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4aab463949166968785614132301 :=
  GapBounds.node lb full 0x4aab463949166968785614132301 0 [(0x38,0xab4b3b,0x34463a394916693868785614132301)] [] [(0x36,16,16,false,[]),(0x3a,16,10,false,[]),(0x3b,16,16,true,[11]),(0x6a,10,10,false,[]),(0x6b,4,26,true,[11]),(0xab,4,9,false,[])]
    (by decide +kernel) ⟨d1464 lb,trivial⟩

theorem d1208 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab6a463949166968785614132301 :=
  GapBounds.node lb full 0xab6a463949166968785614132301 0 [(0x38,0,0xab6a46394916693868785614132301)] [] [(0x34,16,16,false,[]),(0x3b,4,26,false,[4]),(0x8b,4,26,false,[4])]
    (by decide +kernel) ⟨d1468 lb,trivial⟩

theorem d1207 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8a463a3949166968785614132301 :=
  GapBounds.node lb full 0x8a463a3949166968785614132301 0 [] [] [(0x48,4,4,false,[]),(0x4b,4,4,false,[4]),(0x68,4,9,false,[4]),(0x6b,16,11,false,[6]),(0x8b,16,11,false,[8])]
    (by decide +kernel) trivial

theorem d1206 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b463a3949166968785614132301 :=
  GapBounds.node lb full 0x6b463a3949166968785614132301 0 [] [] [(0x4a,16,16,false,[]),(0x8a,16,11,false,[6]),(0xab,16,11,false,[6])]
    (by decide +kernel) trivial

theorem d1205 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab4b6b166a9a3868785614132301 :=
  GapBounds.node lb full 0xab4b6b166a9a3868785614132301 0 [] [] [(0x34,4,21,false,[]),(0x3a,21,21,true,[10]),(0x4a,25,25,false,[])]
    (by decide +kernel) trivial

theorem d1204 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b4b6b166a9a3868785614132301 :=
  GapBounds.node lb full 0x3b4b6b166a9a3868785614132301 0 [] [] [(0x34,4,21,false,[])]
    (by decide +kernel) trivial

theorem d1203 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x49464b3b3a9a3868785614132301 :=
  GapBounds.node lb full 0x49464b3b3a9a3868785614132301 0 [(0x13,0,0x49464b133b3a9a3868785614132301)] [] [(0x69,9,9,false,[]),(0x6b,5,6,false,[5]),(0xab,5,6,false,[5])]
    (by decide +kernel) ⟨d1522 lb,trivial⟩

theorem d1202 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x34464b3b3a9a3868785614132301 :=
  GapBounds.node lb full 0x34464b3b3a9a3868785614132301 0 [(0x14,0x69,0x4b363b3a6a16693868785614132301)] [] [(0x46,20,20,true,[11]),(0x6b,5,6,false,[5]),(0xab,5,6,false,[5])]
    (by decide +kernel) ⟨d1494 lb,trivial⟩

theorem d1201 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x14464b3b3a9a3868785614132301 :=
  GapBounds.node lb full 0x14464b3b3a9a3868785614132301 0 [(0x34,0x69,0x4b363b3a6a16693868785614132301)] [] [(0x46,4,4,false,[]),(0x6b,5,6,false,[5]),(0xab,5,6,false,[5])]
    (by decide +kernel) ⟨d1494 lb,trivial⟩

theorem d1200 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4464b3b3a9a3868785614132301 :=
  GapBounds.node lb full 0x4464b3b3a9a3868785614132301 1 [(0x13,0,0x4464b133b3a9a3868785614132301)] [] [(0x46,0,0,false,[]),(0x6b,5,6,false,[5]),(0xab,5,6,false,[5])]
    (by decide +kernel) ⟨d1521 lb,trivial⟩

theorem d1199 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab4b133b3a9a3868785614132301 :=
  GapBounds.node lb full 0xab4b133b3a9a3868785614132301 0 [] [] [(0x34,4,11,false,[3]),(0x36,5,6,false,[3,5]),(0x3a,4,4,false,[]),(0x46,5,6,false,[4,5]),(0x4a,25,25,false,[]),(0x6a,21,21,true,[10])]
    (by decide +kernel) trivial

theorem d1198 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x464b133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x464b133b3a9a3868785614132301 0 [(4,0,0x4464b133b3a9a3868785614132301),(0x24,0x1202,0x4464b133b3a9a3868785614132301),(0x34,0x69,0x4b363b3a6a16693868785614132301),(0x36,0,0x46344b133b3a9a3868785614132301),(0x49,0,0x49464b133b3a9a3868785614132301)] [] [(0x6b,5,6,false,[4,5]),(0xab,5,6,false,[4,5])]
    (by decide +kernel) ⟨d1521 lb,d1521 lb,d1494 lb,d1519 lb,d1522 lb,trivial⟩

theorem d1197 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x344b133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x344b133b3a9a3868785614132301 0 [(0x46,0,0x46344b133b3a9a3868785614132301),(0x6b,0,0x6b344b133b3a9a3868785614132301)] [] [(0x35,4,11,true,[10]),(0x36,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0xab,4,11,false,[3])]
    (by decide +kernel) ⟨d1519 lb,d1520 lb,trivial⟩

theorem d1196 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b36133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x4b36133b3a9a3868785614132301 0 [(0x46,0,0x464b36133b3a9a3868785614132301)] [] [(3,4,11,true,[10]),(0x23,4,11,true,[10]),(0x34,4,11,true,[10]),(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x6b,5,6,false,[3,5]),(0xab,5,6,false,[3,5])]
    (by decide +kernel) ⟨d1518 lb,trivial⟩

theorem d1195 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4636133b3a9a3868785614132301 :=
  GapBounds.node lb full 0x4636133b3a9a3868785614132301 0 [(0x6b,0,0x6b4636133b3a9a3868785614132301)] [] [(3,4,11,true,[10]),(0x23,4,11,true,[10]),(0x34,20,20,true,[6]),(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0x3b,4,4,false,[]),(0x4b,4,25,true,[10]),(0x6a,4,11,false,[3])]
    (by decide +kernel) ⟨d1517 lb,trivial⟩

theorem d1194 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6a4613363a9a3868785614132301 :=
  GapBounds.node lb full 0x6a4613363a9a3868785614132301 0 [(0x34,0,0x6a344613363a9a3868785614132301)] [] [(0x36,4,4,false,[]),(0x3b,11,11,false,[3]),(0x46,16,16,false,[]),(0x4b,11,11,false,[4]),(0x6b,4,4,true,[11])]
    (by decide +kernel) ⟨d1515 lb,trivial⟩

theorem d1193 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x344613363a9a3868785614132301 :=
  GapBounds.node lb full 0x344613363a9a3868785614132301 0 [(3,0x6946231301,0x343b3a4a4916693868785614132301),(0x23,0x694623,0x343b3a4a4916693868785614132301),(0x35,0x6946,0x343b3a4a4916693868785614132301),(0x37,0x6946,0x343b3a4a4916693868785614132301),(0x39,0x6946,0x343b3a4a4916693868785614132301),(0x3b,0x6946,0x343b3a4a4916693868785614132301),(0x4b,0xab9a69,0x363bab464916693868785614132301),(0x6a,0,0x6a344613363a9a3868785614132301),(0x6b,0,0x6b344613363a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d1479 lb,d1479 lb,d1479 lb,d1479 lb,d1479 lb,d1479 lb,d1473 lb,d1515 lb,d1516 lb,trivial⟩

theorem d1192 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x6b3b13363a9a3868785614132301 0 [(0x46,0,0x466b3b13363a9a3868785614132301),(0x4b,0,0x4b6b3b13363a9a3868785614132301)] [] [(0x35,4,11,true,[10]),(0x37,4,11,true,[10]),(0x39,4,11,true,[10]),(0xab,4,11,false,[3])]
    (by decide +kernel) ⟨d1513 lb,d1514 lb,trivial⟩

theorem d1191 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b3b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x4b3b13363a9a3868785614132301 0 [(0x35,0,0x4b353b13363a9a3868785614132301),(0x37,0x57,0x4b353b13363a9a3868785614132301),(0x39,0,0x4b393b13363a9a3868785614132301),(0x46,0,0x464b3b13363a9a3868785614132301),(0x6b,0,0x6b4b3b13363a9a3868785614132301),(0xab,0,0xab4b3b13363a9a3868785614132301)] [] []
    (by decide +kernel) ⟨d1507 lb,d1507 lb,d1508 lb,d1510 lb,d1511 lb,d1512 lb,trivial⟩

theorem d1190 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x463b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x463b13363a9a3868785614132301 0 [(0x4b,0,0x4b463b13363a9a3868785614132301)] [] [(0x34,11,11,true,[6]),(0x35,11,11,true,[6]),(0x37,11,11,true,[6]),(0x39,11,11,true,[6]),(0x6a,11,11,false,[3]),(0x6b,11,11,false,[3])]
    (by decide +kernel) ⟨d1509 lb,trivial⟩

theorem d1189 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x393b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x393b13363a9a3868785614132301 0 [(0x4b,0,0x4b393b13363a9a3868785614132301)] [] [(0x46,11,11,true,[6]),(0x49,9,10,false,[]),(0x69,9,10,false,[6]),(0x6b,4,11,true,[10]),(0x9b,9,9,false,[])]
    (by decide +kernel) ⟨d1508 lb,trivial⟩

theorem d1188 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x353b13363a9a3868785614132301 :=
  GapBounds.node lb full 0x353b13363a9a3868785614132301 0 [(0x4b,0,0x4b353b13363a9a3868785614132301)] [] [(0x45,5,6,false,[]),(0x46,11,11,true,[6]),(0x56,5,6,false,[5]),(0x5b,5,5,false,[]),(0x6b,4,11,true,[10])]
    (by decide +kernel) ⟨d1507 lb,trivial⟩

theorem d1187 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a3a4a49693868785614132301 :=
  GapBounds.node lb full 0x9b9a3a4a49693868785614132301 0 [] [(0x16,0x9a78685848,0x8b1aab8959383715576745132301)] [(0x3b,20,20,false,[])]
    (by decide +kernel) trivial

theorem d1186 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3b3a4a49693868785614132301 :=
  GapBounds.node lb full 0x9b3b3a4a49693868785614132301 0 [(0x13,0,0x9b133b3a4a49693868785614132301),(0x16,0,0x9b3b3a4a4916693868785614132301),(0x34,0x13,0x9b133b3a4a49693868785614132301),(0x36,0x13,0x9b133b3a4a49693868785614132301)] [] []
    (by decide +kernel) ⟨d1505 lb,d1483 lb,d1505 lb,d1505 lb,trivial⟩

theorem d1185 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a3b3a4a49693868785614132301 :=
  GapBounds.node lb full 0x9a3b3a4a49693868785614132301 0 [(0x13,0,0x9a133b3a4a49693868785614132301),(0x16,0,0x9a3b3a4a4916693868785614132301),(0x34,0,0x9a343b3a4a49693868785614132301),(0x36,0x36271605,0x9a133b3a4a49693868785614132301)] [] [(0x9b,26,26,true,[11])]
    (by decide +kernel) ⟨d1504 lb,d1482 lb,d1506 lb,d1504 lb,trivial⟩

theorem d1184 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x343b3a4a49693868785614132301 :=
  GapBounds.node lb full 0x343b3a4a49693868785614132301 0 [(0x16,0,0x343b3a4a4916693868785614132301),(0x9a,0,0x9a343b3a4a49693868785614132301),(0x9b,0x13,0x9b133b3a4a49693868785614132301)] [] [(0x4b,10,10,false,[])]
    (by decide +kernel) ⟨d1479 lb,d1506 lb,d1505 lb,trivial⟩

theorem d1183 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x133b3a4a49693868785614132301 :=
  GapBounds.node lb full 0x133b3a4a49693868785614132301 0 [(0x36,0,0x363b3a4a4916693868785614132301),(0x9a,0,0x9a133b3a4a49693868785614132301),(0x9b,0,0x9b133b3a4a49693868785614132301)] [] [(0x3b,4,4,false,[])]
    (by decide +kernel) ⟨d1480 lb,d1504 lb,d1505 lb,trivial⟩

theorem d1182 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b3a4a3949693868785614132301 :=
  GapBounds.node lb full 0x3b3a4a3949693868785614132301 0 [(3,0,0x33b3a4a3949693868785614132301),(0x13,0x231202,0x33b3a4a3949693868785614132301),(0x16,0,0x3b3a4a394916693868785614132301),(0x23,2,0x33b3a4a3949693868785614132301),(0x34,0x2302,0x33b3a4a3949693868785614132301),(0x35,0x2302,0x33b3a4a3949693868785614132301),(0x36,0x2302,0x33b3a4a3949693868785614132301),(0x37,0x2302,0x33b3a4a3949693868785614132301)] [] []
    (by decide +kernel) ⟨d1503 lb,d1503 lb,d1470 lb,d1503 lb,d1503 lb,d1503 lb,d1503 lb,d1503 lb,trivial⟩

theorem d1181 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab4b3a3949693868785614132301 :=
  GapBounds.node lb full 0xab4b3a3949693868785614132301 0 [(0x34,0,0xab344b3a3949693868785614132301)] [] [(0x16,16,4,true,[11])]
    (by decide +kernel) ⟨d1502 lb,trivial⟩

theorem d1180 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x344b3a3949693868785614132301 :=
  GapBounds.node lb full 0x344b3a3949693868785614132301 0 [(0x16,0,0x344b3a394916693868785614132301),(0xab,0,0xab344b3a3949693868785614132301)] [] [(0x4a,11,11,false,[]),(0x4b,10,10,false,[])]
    (by decide +kernel) ⟨d1467 lb,d1502 lb,trivial⟩

theorem d1179 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46363bab16693868785614132301 :=
  GapBounds.node lb full 0x46363bab16693868785614132301 0 [(0x49,0,0x4946363bab16693868785614132301),(0x69,0,0x6946363bab16693868785614132301)] [] [(3,4,9,true,[11]),(0x23,4,9,true,[11]),(0x34,20,20,true,[6]),(0x35,4,9,true,[11]),(0x37,4,9,true,[11]),(0x39,4,4,false,[]),(0x3a,4,9,true,[11]),(0x6b,4,9,false,[3])]
    (by decide +kernel) ⟨d1500 lb,d1501 lb,trivial⟩

theorem d1178 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b4b4a6a16693868785614132301 :=
  GapBounds.node lb full 0x9b4b4a6a16693868785614132301 0 [(0x3b,0,0x3b9b4b4a6a16693868785614132301),(0xab,0,0xab9b4b4a6a16693868785614132301)] [] [(0x39,16,9,false,[])]
    (by decide +kernel) ⟨d1498 lb,d1499 lb,trivial⟩

theorem d1177 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b3b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x4b3b3a6a16693868785614132301 0 [(0x36,0,0x4b363b3a6a16693868785614132301),(0x49,0,0x494b3b3a6a16693868785614132301),(0x9b,0,0x9b4b3b3a6a16693868785614132301),(0xab,0,0xab4b3b3a6a16693868785614132301)] [] []
    (by decide +kernel) ⟨d1494 lb,d1495 lb,d1496 lb,d1497 lb,trivial⟩

theorem d1176 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x363b3a6a16693868785614132301 :=
  GapBounds.node lb full 0x363b3a6a16693868785614132301 0 [(0x46,0,0x46363b3a6a16693868785614132301),(0x49,0x46,0x343b3a4a4916693868785614132301),(0x4b,0,0x4b363b3a6a16693868785614132301),(0x69,0x69492705,0x46363b3a6a16693868785614132301),(0x9b,0x492705,0x4b363b3a6a16693868785614132301)] [] [(0x6b,10,10,false,[])]
    (by decide +kernel) ⟨d1493 lb,d1479 lb,d1494 lb,d1493 lb,d1494 lb,trivial⟩

theorem d1175 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b343a6a16693868785614132301 :=
  GapBounds.node lb full 0x3b343a6a16693868785614132301 0 [(3,0,0x339343a6a16693868785614132301),(0x23,0x1202,0x339343a6a16693868785614132301),(0x35,0x231202,0x339343a6a16693868785614132301),(0x36,0x231202,0x339343a6a16693868785614132301),(0x37,0x231202,0x339343a6a16693868785614132301),(0x39,0x231202,0x339343a6a16693868785614132301),(0x9b,0,0x9b3b343a6a16693868785614132301)] [] []
    (by decide +kernel) ⟨d1491 lb,d1491 lb,d1491 lb,d1491 lb,d1491 lb,d1491 lb,d1492 lb,trivial⟩

theorem d1174 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x39343a6a16693868785614132301 :=
  GapBounds.node lb full 0x39343a6a16693868785614132301 0 [(3,0,0x339343a6a16693868785614132301),(0x23,0x1202,0x339343a6a16693868785614132301),(0x35,0x231202,0x339343a6a16693868785614132301),(0x36,0x231202,0x339343a6a16693868785614132301),(0x37,0x231202,0x339343a6a16693868785614132301),(0x3b,0x231202,0x339343a6a16693868785614132301)] [] []
    (by decide +kernel) ⟨d1491 lb,d1491 lb,d1491 lb,d1491 lb,d1491 lb,d1491 lb,trivial⟩

theorem d1173 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b3bab4916693868785614132301 :=
  GapBounds.node lb full 0x9b3bab4916693868785614132301 0 [] [] [(0x34,10,11,false,[3,10]),(0x36,4,9,false,[3]),(0x39,20,20,false,[]),(0x46,4,9,false,[4]),(0x49,26,26,false,[]),(0x69,26,26,false,[])]
    (by decide +kernel) trivial

theorem d1172 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x343bab4916693868785614132301 :=
  GapBounds.node lb full 0x343bab4916693868785614132301 0 [(3,0xab4b231301,0x343b3a4a4916693868785614132301),(0x23,0xab4b23,0x343b3a4a4916693868785614132301),(0x35,0xab4b,0x343b3a4a4916693868785614132301),(0x36,0xab4b,0x343b3a4a4916693868785614132301),(0x37,0xab4b,0x343b3a4a4916693868785614132301),(0x3a,0xab4b,0x343b3a4a4916693868785614132301),(0x46,0,0x363bab464916693868785614132301)] [] [(0x49,10,11,false,[3,10]),(0x9b,10,11,false,[3,10])]
    (by decide +kernel) ⟨d1479 lb,d1479 lb,d1479 lb,d1479 lb,d1479 lb,d1479 lb,d1473 lb,trivial⟩

theorem d1171 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab6b4a4916693868785614132301 :=
  GapBounds.node lb full 0xab6b4a4916693868785614132301 0 [(0x39,0,0xab6b4a394916693868785614132301),(0x3a,0,0x3aab6b4a4916693868785614132301),(0x46,0,0xab466b4a4916693868785614132301),(0x9b,0,0x9bab6b4a4916693868785614132301)] [(0x3b,0x7868453513,0x5b3aab3559893715576745132301)] []
    (by decide +kernel) ⟨d1472 lb,d1489 lb,d1488 lb,d1490 lb,trivial⟩

theorem d1170 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x466b4a4916693868785614132301 :=
  GapBounds.node lb full 0x466b4a4916693868785614132301 0 [(0x39,0,0x466b4a394916693868785614132301),(0x3a,0,0x466b3a4a4916693868785614132301),(0x3b,0xab,0x466b3a4a4916693868785614132301),(0xab,0,0xab466b4a4916693868785614132301)] [] [(0x36,4,9,false,[]),(0x6a,11,11,false,[]),(0x6b,10,10,false,[])]
    (by decide +kernel) ⟨d1471 lb,d1485 lb,d1485 lb,d1488 lb,trivial⟩

theorem d1169 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x9a3a4a4916693868785614132301 0 [(0x36,0,0x9a363a4a4916693868785614132301),(0x3b,0,0x9a3b3a4a4916693868785614132301),(0x6b,0,0x9a6b3a4a4916693868785614132301)] [(0x9b,0x9a78685848,0x8b1aab8959383715576745132301)] [(0x39,20,20,false,[]),(0x69,20,20,true,[9])]
    (by decide +kernel) ⟨d1478 lb,d1482 lb,d1486 lb,trivial⟩

theorem d1168 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x6b3a4a4916693868785614132301 0 [(0x36,0,0x366b3a4a4916693868785614132301),(0x3b,0,0x6b3b3a4a4916693868785614132301),(0x46,0,0x466b3a4a4916693868785614132301),(0x9a,0,0x9a6b3a4a4916693868785614132301),(0xab,0,0xab6b3a4a4916693868785614132301)] [] []
    (by decide +kernel) ⟨d1484 lb,d1481 lb,d1485 lb,d1486 lb,d1487 lb,trivial⟩

theorem d1167 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b3a4a4916693868785614132301 :=
  GapBounds.node lb full 0x3b3a4a4916693868785614132301 0 [(0x34,0,0x343b3a4a4916693868785614132301),(0x36,0,0x363b3a4a4916693868785614132301),(0x6b,0,0x6b3b3a4a4916693868785614132301),(0x9a,0,0x9a3b3a4a4916693868785614132301),(0x9b,0,0x9b3b3a4a4916693868785614132301)] [] []
    (by decide +kernel) ⟨d1479 lb,d1480 lb,d1481 lb,d1482 lb,d1483 lb,trivial⟩

theorem d1166 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x363a4a4916693868785614132301 :=
  GapBounds.node lb full 0x363a4a4916693868785614132301 0 [(3,0,0x3363a4a4916693868785614132301),(0x23,0x1202,0x3363a4a4916693868785614132301),(0x34,0x231202,0x3363a4a4916693868785614132301),(0x35,0x231202,0x3363a4a4916693868785614132301),(0x37,0x231202,0x3363a4a4916693868785614132301),(0x3b,0x231202,0x3363a4a4916693868785614132301),(0x6b,0,0x6b363a4a4916693868785614132301),(0x9a,0,0x9a363a4a4916693868785614132301)] [] []
    (by decide +kernel) ⟨d1476 lb,d1476 lb,d1476 lb,d1476 lb,d1476 lb,d1476 lb,d1477 lb,d1478 lb,trivial⟩

theorem d1165 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab464916693868785614132301 :=
  GapBounds.node lb full 0x9bab464916693868785614132301 0 [(0x39,0x9b,0xab463a394916693868785614132301),(0x4a,0,0x9b4aab464916693868785614132301)] [] [(0x34,4,4,false,[]),(0x36,4,9,false,[4]),(0x49,4,4,false,[4]),(0x69,4,26,false,[4])]
    (by decide +kernel) ⟨d1466 lb,d1475 lb,trivial⟩

theorem d1164 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab464916693868785614132301 :=
  GapBounds.node lb full 0x6bab464916693868785614132301 0 [(0x39,0x6a,0xab6b4a394916693868785614132301)] [] [(0x34,4,4,false,[]),(0x36,4,9,false,[4]),(0x3b,4,26,false,[4]),(0x46,4,4,false,[4]),(0x4a,4,26,true,[11]),(0x9b,4,26,false,[4])]
    (by decide +kernel) ⟨d1472 lb,trivial⟩

theorem d1163 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4aab464916693868785614132301 :=
  GapBounds.node lb full 0x4aab464916693868785614132301 0 [(0x39,0xab4b3b,0x34463a394916693868785614132301),(0x3a,0,0x3a4aab464916693868785614132301),(0x9b,0,0x9b4aab464916693868785614132301)] [] [(0x36,4,9,false,[]),(0x3b,4,9,true,[11]),(0x6a,10,10,false,[]),(0x6b,4,26,true,[11]),(0xab,4,9,false,[])]
    (by decide +kernel) ⟨d1464 lb,d1474 lb,d1475 lb,trivial⟩

theorem d1162 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab464916693868785614132301 :=
  GapBounds.node lb full 0x3bab464916693868785614132301 0 [(0x36,0,0x363bab464916693868785614132301),(0x39,0,0xab463a394916693868785614132301)] [] [(0x34,4,9,true,[11]),(0x4a,4,9,true,[11]),(0x6b,4,9,false,[4]),(0x9b,4,9,false,[4])]
    (by decide +kernel) ⟨d1473 lb,d1466 lb,trivial⟩

theorem d1161 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab6a464916693868785614132301 :=
  GapBounds.node lb full 0xab6a464916693868785614132301 0 [(0x39,0,0xab6a46394916693868785614132301)] [] [(0x34,4,4,false,[]),(0x3b,4,26,false,[4]),(0x9b,4,26,false,[4])]
    (by decide +kernel) ⟨d1468 lb,trivial⟩

theorem d1160 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b4a394916693868785614132301 :=
  GapBounds.node lb full 0x6b4a394916693868785614132301 0 [(0x3a,0xab4634,0x6b463a394916693868785614132301),(0x3b,0x34,0x6b463a394916693868785614132301),(0x46,0,0x466b4a394916693868785614132301),(0xab,0,0xab6b4a394916693868785614132301)] [] []
    (by decide +kernel) ⟨d1465 lb,d1465 lb,d1471 lb,d1472 lb,trivial⟩

theorem d1159 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b4a394916693868785614132301 :=
  GapBounds.node lb full 0x3b4a394916693868785614132301 0 [(0x34,0,0x344b3a394916693868785614132301),(0x6a,0xab,0x6b463a394916693868785614132301)] [] [(0x6b,16,4,false,[]),(0xab,16,4,true,[11])]
    (by decide +kernel) ⟨d1467 lb,d1465 lb,trivial⟩

theorem d1158 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a4a394916693868785614132301 :=
  GapBounds.node lb full 0x3a4a394916693868785614132301 0 [(0x36,0,0x363a4a394916693868785614132301),(0x3b,0,0x3b3a4a394916693868785614132301),(0x6b,0xab4634,0x6b463a394916693868785614132301)] [] []
    (by decide +kernel) ⟨d1469 lb,d1470 lb,d1465 lb,trivial⟩

theorem d1157 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6a46394916693868785614132301 :=
  GapBounds.node lb full 0x6a46394916693868785614132301 0 [(0x3b,0xab,0x6b463a394916693868785614132301),(0xab,0,0xab6a46394916693868785614132301)] [] [(0x34,4,4,false,[]),(0x3a,20,20,true,[10]),(0x4b,4,4,false,[4])]
    (by decide +kernel) ⟨d1465 lb,d1468 lb,trivial⟩

theorem d1156 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab3a394916693868785614132301 :=
  GapBounds.node lb full 0xab3a394916693868785614132301 0 [(0x46,0,0xab463a394916693868785614132301)] [] []
    (by decide +kernel) ⟨d1466 lb,trivial⟩

theorem d1155 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b3a394916693868785614132301 :=
  GapBounds.node lb full 0x4b3a394916693868785614132301 0 [(0x34,0,0x344b3a394916693868785614132301),(0x6b,0,0x6b463a394916693868785614132301)] [] [(0x6a,16,4,false,[]),(0xab,16,4,true,[11])]
    (by decide +kernel) ⟨d1467 lb,d1465 lb,trivial⟩

theorem d1154 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x463a394916693868785614132301 :=
  GapBounds.node lb full 0x463a394916693868785614132301 0 [(0x34,0,0x34463a394916693868785614132301),(0x6b,0,0x6b463a394916693868785614132301),(0xab,0,0xab463a394916693868785614132301)] [] [(0x4a,4,4,false,[]),(0x4b,4,4,false,[4]),(0x6a,20,20,true,[10])]
    (by decide +kernel) ⟨d1464 lb,d1465 lb,d1466 lb,trivial⟩

theorem d1153 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6a133b3a9a463868785614132301 :=
  GapBounds.node lb full 0x6a133b3a9a463868785614132301 0 [] [] [(0x34,4,4,false,[3]),(0x36,4,11,false,[3]),(0x3b,4,4,false,[]),(0x46,16,16,false,[]),(0x4b,5,6,false,[4,5]),(0x6b,4,4,true,[11])]
    (by decide +kernel) trivial

theorem d1152 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a4b4a6a393868785614132301 :=
  GapBounds.node lb full 0x9b9a4b4a6a393868785614132301 0 [(0x16,0,0x9b9a4b4a166a393868785614132301),(0x34,0,0x9b9a344b4a6a393868785614132301)] [] []
    (by decide +kernel) ⟨d1456 lb,d1462 lb,trivial⟩

theorem d1151 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b344b4a6a393868785614132301 :=
  GapBounds.node lb full 0x9b344b4a6a393868785614132301 0 [(0x49,0,0x499b344b4a6a393868785614132301)] [] [(0x16,16,4,true,[11]),(0xab,0,18,false,[0])]
    (by decide +kernel) ⟨d1463 lb,trivial⟩

theorem d1150 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a344b4a6a393868785614132301 :=
  GapBounds.node lb full 0x9a344b4a6a393868785614132301 0 [(0x16,0,0x9a344b4a166a393868785614132301),(0x9b,0,0x9b9a344b4a6a393868785614132301)] [] [(0x49,20,11,false,[]),(0x4b,9,9,false,[])]
    (by decide +kernel) ⟨d1455 lb,d1462 lb,trivial⟩

theorem d1149 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b4b6b166a393868785614132301 :=
  GapBounds.node lb full 0x9b4b6b166a393868785614132301 0 [(0x36,0,0x9b4b366b166a393868785614132301),(0x4a,0xab2705,0x9a4a4b6b166a393868785614132301),(0x9a,0,0x9a9b4b6b166a393868785614132301)] [] [(0x49,4,21,false,[])]
    (by decide +kernel) ⟨d1459 lb,d1460 lb,d1461 lb,trivial⟩

theorem d1148 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4a4b6b166a393868785614132301 :=
  GapBounds.node lb full 0x4a4b6b166a393868785614132301 0 [(0x34,0x46,0x4a4b366b166a393868785614132301),(0x36,0,0x4a4b366b166a393868785614132301),(0x9a,0,0x9a4a4b6b166a393868785614132301),(0x9b,0xab2705,0x9a4a4b6b166a393868785614132301)] [] [(0x49,4,21,false,[])]
    (by decide +kernel) ⟨d1458 lb,d1458 lb,d1460 lb,d1460 lb,trivial⟩

theorem d1147 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x4b366b166a393868785614132301 :=
  GapBounds.node lb full 0x4b366b166a393868785614132301 0 [(0x4a,0,0x4a4b366b166a393868785614132301),(0x6a,0x6a4a2705,0xab46366b166a393868785614132301),(0x9b,0,0x9b4b366b166a393868785614132301)] [] [(0x46,20,9,true,[11]),(0x49,4,21,false,[]),(0x69,11,11,false,[]),(0x9a,21,21,true,[10])]
    (by decide +kernel) ⟨d1458 lb,d1457 lb,d1459 lb,trivial⟩

theorem d1146 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x46366b166a393868785614132301 :=
  GapBounds.node lb full 0x46366b166a393868785614132301 0 [(0xab,0,0xab46366b166a393868785614132301)] [] [(0x49,4,4,false,[]),(0x4a,4,9,false,[4]),(0x4b,9,9,false,[]),(0x9a,21,21,true,[10]),(0x9b,4,21,true,[11])]
    (by decide +kernel) ⟨d1457 lb,trivial⟩

theorem d1145 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab9b4a166a393868785614132301 :=
  GapBounds.node lb full 0xab9b4a166a393868785614132301 0 [] [] [(0x46,4,25,false,[4]),(0x4a,25,25,false,[]),(0x6a,25,25,false,[])]
    (by decide +kernel) trivial

theorem d1144 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b9a4a166a393868785614132301 :=
  GapBounds.node lb full 0x9b9a4a166a393868785614132301 0 [(0x46,0,0x9b9a464a166a393868785614132301)] [] [(0x4b,4,21,false,[]),(0x6b,16,4,false,[])]
    (by decide +kernel) ⟨d1453 lb,trivial⟩

theorem d1143 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a4b4a166a393868785614132301 :=
  GapBounds.node lb full 0x9a4b4a166a393868785614132301 0 [(0x34,0,0x9a344b4a166a393868785614132301),(0x6b,0,0x9a6b464a166a393868785614132301),(0x9b,0,0x9b9a4b4a166a393868785614132301)] [] [(0x69,16,4,false,[])]
    (by decide +kernel) ⟨d1455 lb,d1451 lb,d1456 lb,trivial⟩

theorem d1142 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x344b4a166a393868785614132301 :=
  GapBounds.node lb full 0x344b4a166a393868785614132301 0 [(0x46,0,0x46344b4a166a393868785614132301),(0x6b,0,0x6b34464a166a393868785614132301),(0x9a,0,0x9a344b4a166a393868785614132301)] [] [(0x49,11,11,false,[]),(0x4b,9,9,false,[]),(0x69,16,4,false,[]),(0x9b,16,4,true,[11])]
    (by decide +kernel) ⟨d1454 lb,d1449 lb,d1455 lb,trivial⟩

theorem d1141 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9b464a166a393868785614132301 :=
  GapBounds.node lb full 0x9b464a166a393868785614132301 0 [] [] [(0x34,4,25,true,[11]),(0x49,4,25,true,[11]),(0x6b,4,25,false,[4]),(0xab,4,25,false,[4])]
    (by decide +kernel) trivial

theorem d1140 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9a464a166a393868785614132301 :=
  GapBounds.node lb full 0x9a464a166a393868785614132301 0 [(0x34,0,0x9a34464a166a393868785614132301),(0x6b,0,0x9a6b464a166a393868785614132301),(0x9b,0,0x9b9a464a166a393868785614132301)] [] [(0x49,4,4,false,[]),(0x4b,4,4,false,[4]),(0x69,20,20,true,[9])]
    (by decide +kernel) ⟨d1450 lb,d1451 lb,d1453 lb,trivial⟩

theorem d1139 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b464a166a393868785614132301 :=
  GapBounds.node lb full 0x6b464a166a393868785614132301 0 [(0x34,0,0x6b34464a166a393868785614132301),(0x36,0x46,0x6b34464a166a393868785614132301),(0x9a,0,0x9a6b464a166a393868785614132301),(0x9b,0,0x9b6b464a166a393868785614132301)] [] [(0x49,4,4,false,[])]
    (by decide +kernel) ⟨d1449 lb,d1449 lb,d1451 lb,d1452 lb,trivial⟩

theorem d1138 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x34464a166a393868785614132301 :=
  GapBounds.node lb full 0x34464a166a393868785614132301 0 [(0x4b,0,0x4b34464a166a393868785614132301),(0x6b,0,0x6b34464a166a393868785614132301),(0x9a,0,0x9a34464a166a393868785614132301)] [] [(0x46,9,9,false,[]),(0x49,4,4,false,[]),(0x69,20,20,true,[9,10]),(0x9b,4,25,true,[11])]
    (by decide +kernel) ⟨d1448 lb,d1449 lb,d1450 lb,trivial⟩

theorem d1137 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x383b6b6a488a9a78465614132301 :=
  GapBounds.node lb full 0x383b6b6a488a9a78465614132301 0 [] [] [(4,0,18,true,[8]),(0x14,16,4,true,[8]),(0x24,16,2,true,[8]),(0x34,16,16,false,[])]
    (by decide +kernel) trivial

theorem d1136 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b6b686a488a9a78465614132301 :=
  GapBounds.node lb full 0x3b6b686a488a9a78465614132301 0 [(4,0,0x3b6b686a04488a9a78465614132301),(0x14,0,0x3b6b686a14488a9a78465614132301),(0x24,2,0x3b6b686a04488a9a78465614132301)] [] [(6,21,11,true,[8]),(0x16,21,11,true,[8]),(0x26,21,11,true,[8]),(0x34,16,16,false,[]),(0x38,21,21,true,[8])]
    (by decide +kernel) ⟨d1446 lb,d1447 lb,d1446 lb,trivial⟩

theorem d1135 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b8b6a14488a9a78465614132301 :=
  GapBounds.node lb full 0x3b8b6a14488a9a78465614132301 0 [] [] [(0x34,4,4,false,[]),(0x36,21,21,true,[6]),(0x46,4,4,false,[])]
    (by decide +kernel) trivial

theorem d1134 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b6b6a14488a9a78465614132301 :=
  GapBounds.node lb full 0x3b6b6a14488a9a78465614132301 0 [] [] [(0x34,4,4,false,[]),(0x38,16,4,true,[8]),(0x48,4,4,false,[])]
    (by decide +kernel) trivial

theorem d1133 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b686a14488a9a78465614132301 :=
  GapBounds.node lb full 0x6b686a14488a9a78465614132301 0 [(0x3b,0,0x3b6b686a14488a9a78465614132301)] [] [(6,21,11,true,[8]),(0x26,21,11,true,[8]),(0x38,21,11,false,[6]),(0x48,20,20,true,[8]),(0x4b,4,4,false,[]),(0x8b,4,4,true,[11])]
    (by decide +kernel) ⟨d1447 lb,trivial⟩

theorem d1132 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x38686a14488a9a78465614132301 :=
  GapBounds.node lb full 0x38686a14488a9a78465614132301 0 [] [] [(0x34,4,4,false,[]),(0x36,16,16,false,[]),(0x3b,16,4,true,[11]),(0x46,4,4,false,[]),(0x4b,4,4,false,[4]),(0x6b,21,11,false,[6])]
    (by decide +kernel) trivial

theorem d1131 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b8b6a04488a9a78465614132301 :=
  GapBounds.node lb full 0x3b8b6a04488a9a78465614132301 1 [] [] [(0x34,0,18,false,[]),(0x36,21,21,true,[6]),(0x46,0,0,false,[])]
    (by decide +kernel) trivial

theorem d1130 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b6b6a04488a9a78465614132301 :=
  GapBounds.node lb full 0x3b6b6a04488a9a78465614132301 1 [] [] [(0x34,0,18,false,[]),(0x38,0,18,true,[8]),(0x48,0,0,false,[])]
    (by decide +kernel) trivial

theorem d1129 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b686a04488a9a78465614132301 :=
  GapBounds.node lb full 0x6b686a04488a9a78465614132301 1 [(0x3b,0,0x3b6b686a04488a9a78465614132301)] [] [(0x16,21,11,true,[8]),(0x26,21,11,true,[8]),(0x38,21,11,false,[6]),(0x48,0,0,false,[]),(0x4b,0,0,false,[]),(0x8b,0,0,true,[11])]
    (by decide +kernel) ⟨d1446 lb,trivial⟩

theorem d1128 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x38686a04488a9a78465614132301 :=
  GapBounds.node lb full 0x38686a04488a9a78465614132301 1 [] [] [(0x34,0,18,false,[]),(0x36,16,16,false,[]),(0x3b,0,18,true,[11]),(0x46,0,0,false,[]),(0x4b,0,18,false,[4]),(0x6b,21,11,false,[6])]
    (by decide +kernel) trivial

theorem d1127 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b6a4b04488a9a78465614132301 :=
  GapBounds.node lb full 0x8b6a4b04488a9a78465614132301 1 [] [] [(0x3b,0,18,false,[4]),(0x68,0,11,false,[4]),(0x6b,4,27,false,[1])]
    (by decide +kernel) trivial

theorem d1126 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b6a4b04488a9a78465614132301 :=
  GapBounds.node lb full 0x6b6a4b04488a9a78465614132301 1 [] [] [(0x3b,0,18,false,[4]),(0x68,0,11,false,[4]),(0x8b,4,27,false,[1])]
    (by decide +kernel) trivial

theorem d1125 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x686a4b04488a9a78465614132301 :=
  GapBounds.node lb full 0x686a4b04488a9a78465614132301 1 [(0x6b,0,0x6b686a4b04488a9a78465614132301)] [] [(0x38,0,18,false,[4]),(0x8b,21,11,false,[4])]
    (by decide +kernel) ⟨d1445 lb,trivial⟩

theorem d1124 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b3b38483a8a9a78465614132301 :=
  GapBounds.node lb full 0x6b3b38483a8a9a78465614132301 0 [(4,0,0x6b3b3804483a8a9a78465614132301),(0x14,0x241202,0x6b3b3804483a8a9a78465614132301),(0x24,2,0x6b3b3804483a8a9a78465614132301)] [] [(0x13,21,11,true,[8]),(0x34,21,11,true,[8]),(0x35,5,23,true,[8]),(0x46,16,16,false,[]),(0x68,21,21,true,[8])]
    (by decide +kernel) ⟨d1444 lb,d1444 lb,d1444 lb,trivial⟩

theorem d1123 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b8b14483a8a9a78465614132301 :=
  GapBounds.node lb full 0x6b8b14483a8a9a78465614132301 0 [] [] [(0x34,4,4,false,[]),(0x36,21,21,true,[6]),(0x46,4,4,false,[])]
    (by decide +kernel) trivial

theorem d1122 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b8b04483a8a9a78465614132301 :=
  GapBounds.node lb full 0x6b8b04483a8a9a78465614132301 1 [] [] [(0x34,0,18,false,[]),(0x36,21,21,true,[6]),(0x46,0,0,false,[])]
    (by decide +kernel) trivial

theorem d1121 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3b3804483a8a9a78465614132301 :=
  GapBounds.node lb full 0x3b3804483a8a9a78465614132301 1 [(0x6b,0,0x6b3b3804483a8a9a78465614132301)] [] [(0x13,21,11,true,[6,8]),(0x35,5,23,true,[8]),(0x48,0,0,false,[]),(0x4b,0,18,false,[]),(0x68,5,23,false,[5]),(0x8b,0,0,true,[11])]
    (by decide +kernel) ⟨d1444 lb,trivial⟩

theorem d1120 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b34483b3a8a9a78465614132301 :=
  GapBounds.node lb full 0x6b34483b3a8a9a78465614132301 0 [] [] [(0x46,4,21,false,[1]),(0x48,11,11,false,[]),(0x68,21,21,true,[8])]
    (by decide +kernel) trivial

theorem d1119 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b14483b3a8a9a78465614132301 :=
  GapBounds.node lb full 0x6b14483b3a8a9a78465614132301 0 [] [] [(0x46,4,4,false,[]),(0x48,4,4,false,[]),(0x68,21,21,true,[8])]
    (by decide +kernel) trivial

theorem d1118 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b04483b3a8a9a78465614132301 :=
  GapBounds.node lb full 0x6b04483b3a8a9a78465614132301 1 [] [] [(0x46,0,18,false,[]),(0x48,0,0,false,[]),(0x68,21,21,true,[8])]
    (by decide +kernel) trivial

theorem d1117 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3917796b9bab8947465614132301 :=
  GapBounds.node lb full 0x3917796b9bab8947465614132301 0 [] [] [(0x36,21,21,true,[6]),(0x37,16,4,false,[]),(0x67,4,21,false,[])]
    (by decide +kernel) trivial

theorem d1116 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6939373b9bab8947465614132301 :=
  GapBounds.node lb full 0x6939373b9bab8947465614132301 0 [(0x34,0x9b8a7b5a4a,0x6734373bab39798947465614132301),(0x35,0x9b8a7b5a4a,0x6734373bab39798947465614132301)] [] [(0x13,16,4,true,[7]),(0x36,20,20,false,[])]
    (by decide +kernel) ⟨d1430 lb,d1430 lb,trivial⟩

theorem d1115 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3539373b9bab8947465614132301 :=
  GapBounds.node lb full 0x3539373b9bab8947465614132301 0 [(0x69,0x9b8a7b5a4a,0x6734373bab39798947465614132301)] [] [(0x59,5,5,false,[]),(0x67,0,18,false,[0])]
    (by decide +kernel) ⟨d1430 lb,trivial⟩

theorem d1114 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x9bab7b177a798947465614132301 :=
  GapBounds.node lb full 0x9bab7b177a798947465614132301 0 [(0x39,0,0x3bab7b177a39798947465614132301),(0x47,0,0x9bab477b177a798947465614132301),(0x57,0,0x9bab577b177a798947465614132301),(0x69,0,0x6bab7b177a69798947465614132301)] [] [(0x9a,23,23,false,[])]
    (by decide +kernel) ⟨d1428 lb,d1439 lb,d1443 lb,d1436 lb,trivial⟩

theorem d1113 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab7b177a798947465614132301 :=
  GapBounds.node lb full 0x6bab7b177a798947465614132301 0 [(0x39,0,0x6bab7b177a39798947465614132301),(0x47,0,0x6bab477b177a798947465614132301),(0x57,0,0x6bab577b177a798947465614132301),(0x69,0,0x6bab7b177a69798947465614132301)] [] [(0x6a,20,20,false,[])]
    (by decide +kernel) ⟨d1429 lb,d1438 lb,d1442 lb,d1436 lb,trivial⟩

theorem d1112 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab7b177a798947465614132301 :=
  GapBounds.node lb full 0x3bab7b177a798947465614132301 0 [(0x39,0,0x3bab7b177a39798947465614132301),(0x47,0,0x3bab477b177a798947465614132301),(0x57,0,0x3bab577b177a798947465614132301),(0x69,0,0x3bab7b177a69798947465614132301)] [] [(0x3a,16,16,false,[])]
    (by decide +kernel) ⟨d1428 lb,d1437 lb,d1441 lb,d1435 lb,trivial⟩

theorem d1111 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab577b177a798947465614132301 :=
  GapBounds.node lb full 0xab577b177a798947465614132301 0 [(0x39,0,0xab577b177a39798947465614132301),(0x3b,0,0x3bab577b177a798947465614132301),(0x69,0,0xab577b177a69798947465614132301),(0x6b,0,0x6bab577b177a798947465614132301),(0x9b,0,0x9bab577b177a798947465614132301)] [] [(0x7a,5,26,true,[11])]
    (by decide +kernel) ⟨d1427 lb,d1441 lb,d1434 lb,d1442 lb,d1443 lb,trivial⟩

theorem d1110 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x7a577b177a798947465614132301 :=
  GapBounds.node lb full 0x7a577b177a798947465614132301 0 [(0x39,0,0x7a577b177a39798947465614132301),(0x3a,0,0x3a7a577b177a798947465614132301),(0x69,0,0x7a577b177a69798947465614132301)] [] [(0x7b,5,5,false,[])]
    (by decide +kernel) ⟨d1426 lb,d1440 lb,d1433 lb,trivial⟩

theorem d1109 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab477b177a798947465614132301 :=
  GapBounds.node lb full 0xab477b177a798947465614132301 0 [(0x39,0,0xab477b177a39798947465614132301),(0x3b,0,0x3bab477b177a798947465614132301),(0x69,0,0xab477b177a69798947465614132301),(0x6b,0,0x6bab477b177a798947465614132301),(0x9b,0,0x9bab477b177a798947465614132301)] [] [(0x7a,4,7,false,[7])]
    (by decide +kernel) ⟨d1424 lb,d1437 lb,d1432 lb,d1438 lb,d1439 lb,trivial⟩

theorem d1108 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab177a69798947465614132301 :=
  GapBounds.node lb full 0x3bab177a69798947465614132301 0 [] [] [(0x36,21,21,true,[6]),(0x37,16,4,false,[]),(0x67,21,21,false,[])]
    (by decide +kernel) trivial

theorem d1107 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab7b177a69798947465614132301 :=
  GapBounds.node lb full 0xab7b177a69798947465614132301 0 [(0x3b,0,0x3bab7b177a69798947465614132301),(0x47,0,0xab477b177a69798947465614132301),(0x57,0,0xab577b177a69798947465614132301),(0x6b,0,0x6bab7b177a69798947465614132301)] [] [(0x6a,20,10,false,[])]
    (by decide +kernel) ⟨d1435 lb,d1432 lb,d1434 lb,d1436 lb,trivial⟩

theorem d1106 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x577b177a69798947465614132301 :=
  GapBounds.node lb full 0x577b177a69798947465614132301 0 [(0x7a,0,0x7a577b177a69798947465614132301),(0xab,0,0xab577b177a69798947465614132301)] [] [(0x67,7,24,false,[4]),(0x6a,23,23,true,[10]),(0x6b,20,20,true,[11]),(0x7b,5,5,false,[])]
    (by decide +kernel) ⟨d1433 lb,d1434 lb,trivial⟩

theorem d1105 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x477b177a69798947465614132301 :=
  GapBounds.node lb full 0x477b177a69798947465614132301 0 [(0xab,0,0xab477b177a69798947465614132301)] [] [(0x67,21,21,false,[]),(0x6a,23,23,true,[10]),(0x6b,20,20,true,[11]),(0x7a,4,7,false,[7]),(0x7b,7,7,false,[])]
    (by decide +kernel) ⟨d1432 lb,trivial⟩

theorem d1104 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x67373bab39798947465614132301 :=
  GapBounds.node lb full 0x67373bab39798947465614132301 0 [(0x34,0,0x6734373bab39798947465614132301),(0x35,0,0x6735373bab39798947465614132301)] [] [(0x13,16,4,true,[11]),(0x36,20,20,false,[])]
    (by decide +kernel) ⟨d1430 lb,d1431 lb,trivial⟩

theorem d1103 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x35373bab39798947465614132301 :=
  GapBounds.node lb full 0x35373bab39798947465614132301 0 [(0x67,0,0x6735373bab39798947465614132301)] [] [(0x57,5,5,false,[]),(0x6b,0,18,false,[0])]
    (by decide +kernel) ⟨d1431 lb,trivial⟩

theorem d1102 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x34373bab39798947465614132301 :=
  GapBounds.node lb full 0x34373bab39798947465614132301 0 [(0x67,0,0x6734373bab39798947465614132301)] [] [(0x47,7,7,false,[]),(0x6b,0,18,false,[0])]
    (by decide +kernel) ⟨d1430 lb,trivial⟩

theorem d1101 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6bab177a39798947465614132301 :=
  GapBounds.node lb full 0x6bab177a39798947465614132301 0 [] [] [(0x36,21,21,true,[6]),(0x37,16,4,false,[]),(0x67,4,21,false,[])]
    (by decide +kernel) trivial

theorem d1100 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0xab7b177a39798947465614132301 :=
  GapBounds.node lb full 0xab7b177a39798947465614132301 0 [(0x3b,0,0x3bab7b177a39798947465614132301),(0x47,0,0xab477b177a39798947465614132301),(0x57,0,0xab577b177a39798947465614132301),(0x6b,0,0x6bab7b177a39798947465614132301)] [] [(0x3a,16,10,false,[])]
    (by decide +kernel) ⟨d1428 lb,d1424 lb,d1427 lb,d1429 lb,trivial⟩

theorem d1099 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x577b177a39798947465614132301 :=
  GapBounds.node lb full 0x577b177a39798947465614132301 0 [(0x37,0,0x37577b177a39798947465614132301),(0x7a,0,0x7a577b177a39798947465614132301),(0xab,0,0xab577b177a39798947465614132301)] [] [(0x3a,4,23,true,[10]),(0x3b,16,10,true,[11]),(0x7b,5,5,false,[])]
    (by decide +kernel) ⟨d1425 lb,d1426 lb,d1427 lb,trivial⟩

theorem d1098 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x477b177a39798947465614132301 :=
  GapBounds.node lb full 0x477b177a39798947465614132301 0 [(0xab,0,0xab477b177a39798947465614132301)] [] [(0x37,16,4,false,[]),(0x3a,4,23,true,[10]),(0x3b,16,10,true,[11]),(0x7a,4,7,false,[7]),(0x7b,7,7,false,[])]
    (by decide +kernel) ⟨d1424 lb,trivial⟩

theorem d1097 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x177b6a3a39798947465614132301 :=
  GapBounds.node lb full 0x177b6a3a39798947465614132301 0 [] [] [(0x67,21,11,false,[]),(0x6b,21,21,true,[11]),(0x7b,4,4,false,[])]
    (by decide +kernel) trivial

theorem d1096 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x37575b177bab7989674514132301 :=
  GapBounds.node lb full 0x37575b177bab7989674514132301 0 [] [] [(0x35,16,16,false,[])]
    (by decide +kernel) trivial

theorem d1095 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3757177bab597989674514132301 :=
  GapBounds.node lb full 0x3757177bab597989674514132301 0 [] [] [(0x35,16,16,false,[])]
    (by decide +kernel) trivial

theorem d1094 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x573b177bab597989674514132301 :=
  GapBounds.node lb full 0x573b177bab597989674514132301 0 [] [] [(0x35,16,4,false,[]),(0x37,20,20,true,[7])]
    (by decide +kernel) trivial

theorem d1093 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3715575bab597989674514132301 :=
  GapBounds.node lb full 0x3715575bab597989674514132301 0 [] [] [(0x35,16,4,false,[])]
    (by decide +kernel) trivial

theorem d1092 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3705575bab597989674514132301 :=
  GapBounds.node lb full 0x3705575bab597989674514132301 1 [] [] [(0x35,0,18,false,[])]
    (by decide +kernel) trivial

theorem d1091 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x15573b5bab597989674514132301 :=
  GapBounds.node lb full 0x15573b5bab597989674514132301 0 [] [] [(0x35,16,4,false,[]),(0x37,22,22,true,[7]),(0x57,4,4,false,[])]
    (by decide +kernel) trivial

theorem d1090 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5573b5bab597989674514132301 :=
  GapBounds.node lb full 0x5573b5bab597989674514132301 1 [] [] [(0x35,0,18,false,[]),(0x37,22,22,true,[7]),(0x57,0,0,false,[])]
    (by decide +kernel) trivial

theorem d1089 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3bab7b177a597989674514132301 :=
  GapBounds.node lb full 0x3bab7b177a597989674514132301 0 [] [] [(0x35,20,20,true,[5]),(0x3a,16,16,false,[]),(0x5a,20,10,false,[])]
    (by decide +kernel) trivial

theorem d1088 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x575b177bab397989674514132301 :=
  GapBounds.node lb full 0x575b177bab397989674514132301 0 [] [] [(0x35,16,4,false,[]),(0x37,20,20,true,[7])]
    (by decide +kernel) trivial

theorem d1087 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355b177bab397989674514132301 :=
  GapBounds.node lb full 0x355b177bab397989674514132301 0 [(0x37,0,0x37355b177bab397989674514132301)] [] [(0x57,20,20,true,[7])]
    (by decide +kernel) ⟨d1423 lb,trivial⟩

theorem d1086 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b34373bab397989674514132301 :=
  GapBounds.node lb full 0x5b34373bab397989674514132301 0 [(0x45,0,0x455b34373bab397989674514132301)] [] [(0x47,5,5,false,[]),(0x57,22,22,true,[7])]
    (by decide +kernel) ⟨d1422 lb,trivial⟩

theorem d1085 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b13373bab397989674514132301 :=
  GapBounds.node lb full 0x5b13373bab397989674514132301 0 [(0x35,0,0x355b13373bab397989674514132301)] [] [(0x37,4,4,false,[]),(0x57,22,22,true,[7])]
    (by decide +kernel) ⟨d1421 lb,trivial⟩

theorem d1084 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5713373bab397989674514132301 :=
  GapBounds.node lb full 0x5713373bab397989674514132301 0 [(0x35,0,0x355713373bab397989674514132301)] [] []
    (by decide +kernel) ⟨d1420 lb,trivial⟩

theorem d1083 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x575bab177a397989674514132301 :=
  GapBounds.node lb full 0x575bab177a397989674514132301 0 [] [] [(0x35,16,4,false,[]),(0x37,20,20,true,[7])]
    (by decide +kernel) trivial

theorem d1082 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x355bab177a397989674514132301 :=
  GapBounds.node lb full 0x355bab177a397989674514132301 0 [(0x37,0,0x37355bab177a397989674514132301)] [] [(0x57,20,20,true,[7])]
    (by decide +kernel) ⟨d1419 lb,trivial⟩

theorem d1081 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5bab7b177a397989674514132301 :=
  GapBounds.node lb full 0x5bab7b177a397989674514132301 0 [] [] [(0x35,20,20,true,[5]),(0x3a,16,10,false,[]),(0x5a,20,20,false,[])]
    (by decide +kernel) trivial

theorem d1080 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x5b3b7b177a397989674514132301 :=
  GapBounds.node lb full 0x5b3b7b177a397989674514132301 0 [(0x3a,0,0x5b3a3b7b177a397989674514132301)] [] [(0x35,20,20,false,[]),(0x5a,20,20,true,[10])]
    (by decide +kernel) ⟨d1418 lb,trivial⟩

theorem d1079 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x3a3b7b177a397989674514132301 :=
  GapBounds.node lb full 0x3a3b7b177a397989674514132301 0 [(0x34,0,0x343a3b7b177a397989674514132301),(0x5a,0,0x5a3a3b7b177a397989674514132301),(0x5b,0,0x5b3a3b7b177a397989674514132301)] [] []
    (by decide +kernel) ⟨d1416 lb,d1417 lb,d1418 lb,trivial⟩

theorem d1078 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x242b28686a488a9a784656341201 :=
  GapBounds.node lb full 0x242b28686a488a9a784656341201 0 [] [] [(0x46,11,11,false,[]),(0x4b,16,16,false,[]),(0x6b,16,16,false,[])]
    (by decide +kernel) trivial

theorem d1077 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x262b8b6a04488a9a784656341201 :=
  GapBounds.node lb full 0x262b8b6a04488a9a784656341201 1 [] [] [(0x24,0,17,true,[6]),(0x46,16,16,true,[6])]
    (by decide +kernel) trivial

theorem d1076 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x242b8b6a04488a9a784656341201 :=
  GapBounds.node lb full 0x242b8b6a04488a9a784656341201 1 [] [] [(0x26,0,0,false,[]),(0x46,16,16,true,[6])]
    (by decide +kernel) trivial

theorem d1075 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x282b6b6a04488a9a784656341201 :=
  GapBounds.node lb full 0x282b6b6a04488a9a784656341201 1 [] [] [(0x24,0,17,true,[8]),(0x48,16,16,true,[8])]
    (by decide +kernel) trivial

theorem d1074 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x242b6b6a04488a9a784656341201 :=
  GapBounds.node lb full 0x242b6b6a04488a9a784656341201 1 [] [] [(0x28,0,0,false,[]),(0x48,16,16,true,[8])]
    (by decide +kernel) trivial

theorem d1073 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x2b6b686a04488a9a784656341201 :=
  GapBounds.node lb full 0x2b6b686a04488a9a784656341201 1 [(0x16,0,0x2b166b686a04488a9a784656341201),(0x24,0,0x242b6b686a04488a9a784656341201)] [] [(0x28,0,0,true,[8]),(0x48,0,0,false,[])]
    (by decide +kernel) ⟨d1413 lb,d1415 lb,trivial⟩

theorem d1072 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x166b686a04488a9a784656341201 :=
  GapBounds.node lb full 0x166b686a04488a9a784656341201 2 [(0x28,0,0x166b28686a04488a9a784656341201),(0x2b,0,0x2b166b686a04488a9a784656341201),(0x46,0,0x46166b686a04488a9a784656341201)] [] [(0x48,0,0,false,[]),(0x4b,0,0,false,[]),(0x68,0,0,true,[8]),(0x6b,2,2,false,[]),(0x8b,0,0,true,[11])]
    (by decide +kernel) ⟨d1412 lb,d1413 lb,d1414 lb,trivial⟩

theorem d1071 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b28686a04488a9a784656341201 :=
  GapBounds.node lb full 0x6b28686a04488a9a784656341201 1 [(0x16,0,0x166b28686a04488a9a784656341201),(0x24,0,0x6b2428686a04488a9a784656341201)] [] [(0x2b,0,0,true,[11]),(0x4b,0,0,false,[])]
    (by decide +kernel) ⟨d1412 lb,d1411 lb,trivial⟩

theorem d1070 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x2b28686a04488a9a784656341201 :=
  GapBounds.node lb full 0x2b28686a04488a9a784656341201 1 [] [] [(0x46,0,0,false,[]),(0x4b,16,16,true,[11]),(0x6b,16,16,false,[])]
    (by decide +kernel) trivial

theorem d1069 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x2428686a04488a9a784656341201 :=
  GapBounds.node lb full 0x2428686a04488a9a784656341201 1 [(0x6b,0,0x6b2428686a04488a9a784656341201)] [] [(0x26,0,0,false,[]),(0x2b,0,0,false,[2]),(0x46,16,16,false,[]),(0x4b,16,16,true,[11])]
    (by decide +kernel) ⟨d1411 lb,trivial⟩

theorem d1068 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b8b6a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x6b8b6a4b04488a9a784656341201 1 [] [] [(0x68,0,11,false,[4])]
    (by decide +kernel) trivial

theorem d1067 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x2b8b6a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x2b8b6a4b04488a9a784656341201 1 [] [] [(0x26,16,16,true,[6]),(0x28,16,16,false,[]),(0x68,0,11,false,[4])]
    (by decide +kernel) trivial

theorem d1066 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b6b6a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x8b6b6a4b04488a9a784656341201 1 [] [] [(0x68,0,11,false,[4])]
    (by decide +kernel) trivial

theorem d1065 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x2b6b6a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x2b6b6a4b04488a9a784656341201 1 [] [] [(0x26,16,16,false,[]),(0x28,16,16,true,[8]),(0x68,0,11,false,[4])]
    (by decide +kernel) trivial

theorem d1064 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x8b686a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x8b686a4b04488a9a784656341201 1 [] [] [(0x68,0,11,false,[4])]
    (by decide +kernel) trivial

theorem d1063 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b686a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x6b686a4b04488a9a784656341201 1 [(0x16,0,0x166b686a4b04488a9a784656341201),(0x2b,0,0x2b6b686a4b04488a9a784656341201)] [] [(0x28,0,11,false,[4]),(0x8b,0,11,false,[4])]
    (by decide +kernel) ⟨d1409 lb,d1410 lb,trivial⟩

theorem d1062 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x28686a4b04488a9a784656341201 :=
  GapBounds.node lb full 0x28686a4b04488a9a784656341201 1 [] [] [(0x26,16,16,false,[]),(0x2b,16,16,true,[11]),(0x6b,0,11,false,[4])]
    (by decide +kernel) trivial

theorem d1061 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x676b272bab297989474656341201 :=
  GapBounds.node lb full 0x676b272bab297989474656341201 0 [(0x24,0,0x676b24272bab297989474656341201)] [] [(0x23,3,23,true,[7]),(0x25,5,23,true,[7]),(0x26,19,19,false,[])]
    (by decide +kernel) ⟨d1408 lb,trivial⟩

theorem d1060 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b24272bab297989474656341201 :=
  GapBounds.node lb full 0x6b24272bab297989474656341201 0 [(0x67,0,0x676b24272bab297989474656341201)] [] [(0x46,7,7,false,[]),(0x47,7,7,false,[])]
    (by decide +kernel) ⟨d1408 lb,trivial⟩

theorem d1059 (lb : Valid 12 5 25 twelve) : Excludes 12 5 25 0x6b23272bab297989474656341201 :=
  GapBounds.node lb full 0x6b23272bab297989474656341201 0 [] [] [(0x36,3,21,false,[]),(0x37,3,3,false,[]),(0x67,3,23,true,[7])]
    (by decide +kernel) trivial

#print axioms d1059
end Order12
