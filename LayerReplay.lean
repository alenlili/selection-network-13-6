import StageSieve

/-! A specialized checker for twelve wires. The constants for the
weight layers and the formula for each stripe are checked once.
All further checks are proved equivalent to the general node rule. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

namespace LayerReplay
open LayerCuts Packed GapBounds
open PinCuts (Cut index side)

def seed (k : Nat) : Nat :=
  if k = 6 then 0x1000000010001011600000001000101160001011601161668000000010001011600010116011616680001011601161668011616681668688000000001000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000000000010001011600010116011616680001011601161668011616681668688000010116011616680116166816686880011616681668688016686880688080000001011601161668011616681668688001161668166868801668688068808000011616681668688016686880688080001668688068808000688080008000000000000001000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000000101160116166801161668166868800116166816686880166868806880800001161668166868801668688068808000166868806880800068808000800000000001011601161668011616681668688001161668166868801668688068808000011616681668688016686880688080001668688068808000688080008000000001161668166868801668688068808000166868806880800068808000800000001668688068808000688080008000000068808000800000008000000000000000
  else if k = 5 then 0x100000000000000010000000100010116000000000000000100000001000101160000000100010116000101160116166800000000000000010000000100010116000000010001011600010116011616680000000100010116000101160116166800010116011616680116166816686880000000000000000100000001000101160000000100010116000101160116166800000001000101160001011601161668000101160116166801161668166868800000000100010116000101160116166800010116011616680116166816686880000101160116166801161668166868800116166816686880166868806880800000000000000000010000000100010116000000010001011600010116011616680000000100010116000101160116166800010116011616680116166816686880000000010001011600010116011616680001011601161668011616681668688000010116011616680116166816686880011616681668688016686880688080000000000100010116000101160116166800010116011616680116166816686880000101160116166801161668166868800116166816686880166868806880800000010116011616680116166816686880011616681668688016686880688080000116166816686880166868806880800016686880688080006880800080000000
  else inputs 12 k

theorem seed_eq (k : Nat) : seed k = inputs 12 k := by
  by_cases h : k = 6
  · subst k
    decide +kernel
  by_cases h' : k = 5
  · subst k
    decide +kernel
  simp only [seed,if_neg h,if_neg h']

def band (i : W 12) := stripes 12 i.val

theorem band_eq : ∀ i : W 12, band i = stripe 12 i.val := by decide +kernel

def src (M : Nat) (i j : W 12) :=
  let t := M &&& band i
  (t ^^^ (t &&& band j)) &&& allBits 12

def one (M : Nat) (g : G 12) :=
  let s := src M g.1 g.2
  (M ^^^ s) ||| shifted s g.1 g.2

def flip (M : Nat) (g : G 12) :=
  let s := src M g.1 g.2
  let t := src M g.2 g.1
  (M ^^^ s ^^^ t) ||| shifted s g.1 g.2 ||| shifted t g.2 g.1

def useful (M : Nat) (g : G 12) : Bool :=
  (src M g.1 g.2 != 0) && (src M g.2 g.1 != 0)

def varies (M : Nat) (w : W 12) : Bool :=
  let v := M &&& allBits 12
  let o := v &&& band w
  (o != 0) && (o != v)

theorem src_eq (M : Nat) (i j : W 12) : src M i j = source M i j := by
  simp only [src,source,band_eq]
theorem one_eq (M : Nat) (g : G 12) : one M g = push M g := by
  simp only [one,push,src_eq]
theorem flip_eq (M : Nat) (g : G 12) : flip M g = exchange M g := by
  simp only [flip,exchange,src_eq]
theorem useful_eq (M : Nat) (g : G 12) : useful M g = active M g := by
  simp only [useful,active,src_eq]
theorem varies_eq (M : Nat) (w : W 12) : varies M w = mixed M w := by
  simp only [varies,mixed,band_eq]

def steps (M : Nat) : N 12 → Nat
  | [] => M
  | g :: p => steps (one M g) p

def exchangeAll (M : Nat) : N 12 → Nat
  | [] => M
  | g :: p => exchangeAll (flip M g) p

def unpaid (M : Nat) : N 12 → Nat × Nat
  | [] => (0,M)
  | g :: p =>
    let r := unpaid (one M g) p
    (r.1 + (if useful M g then 0 else 1),r.2)

theorem steps_eq (M : Nat) (p : N 12) : steps M p = eval M p := by
  induction p generalizing M with
  | nil => rfl
  | cons g p ih => simp only [steps,eval,one_eq,ih]
theorem exchange_eq (M : Nat) (p : N 12) : exchangeAll M p = rearrange M p := by
  induction p generalizing M with
  | nil => rfl
  | cons g p ih => simp only [exchangeAll,rearrange,flip_eq,ih]
theorem unpaid_eq (M : Nat) (p : N 12) : unpaid M p = PinCuts.paid M p := by
  induction p generalizing M with
  | nil => rfl
  | cons g p ih => simp only [unpaid,PinCuts.paid,one_eq,useful_eq,ih]

def pick (M : Nat) (i : W 12) (e : Bool) :=
  let r := M &&& band i
  if e then r else M ^^^ r

def fees (a : Schedule) (k : Nat) (p : N 12) (M : Nat) (c : Cut) : Bool :=
  let i := index 12 c.2.1
  let j := index 12 c.2.2.1
  let e := side c.2.1
  let f := side c.2.2.1
  let g := gate 12 c.1
  let x := pick (seed k) i e
  let s := if i = j then x else pick x j f
  let u := unpaid s (p ++ [g])
  let ws := c.2.2.2.2.map (index 12)
  (s &&& allBits 12 != 0) &&
    decide (price a i j e f < u.1 + ws.length) &&
    decide ws.Nodup &&
    ws.all (fun w => varies (one M g) w &&
      (u.2 &&& band w) == (if c.2.2.2.1 then u.2 else 0))

theorem fees_eq (a : Schedule) (k : Nat) (p : N 12) (M : Nat) :
    fees a k p M = feeTest a k p M := by
  funext c
  simp only [fees,feeTest,unpaid_eq,seed_eq,pick,band_eq,one_eq,varies_eq,
    PinCuts.constant,PinCuts.initial,PinCuts.filterRows]

def route (M : Nat) (g : G 12) (mask : Nat) (e : Bool) : Bool :=
  let a := band g.1
  let b := band g.2
  let all := allBits 12
  let y := if !e then (M &&& all) &&& (a &&& b)
           else (M &&& all) &&& (all ^^^ (a ||| b))
  (mask.testBit g.1.val || mask.testBit g.2.val) && (y != 0)

def seen (M lo hi : Nat) (ls ss : List Link) (t : Nat) :=
  let g := gate 12 t
  route M g lo false || route M g hi true || !useful M g ||
    ls.any (fun l => l.1 == t) || ss.any (fun l => l.1 == t)

theorem seen_eq (M lo hi : Nat) (ls ss : List Link) (t : Nat) :
    seen M lo hi ls ss t = covered 12 M lo hi ls ss t := by
  simp only [seen,route,covered,expensive,both,band_eq,useful_eq]

def link (k d M : Nat) (short : Bool) (l : Link) : Bool :=
  let p := network 12 26 l.2.2
  let x := steps (seed k) p
  (if short then decide (p.length < d) else decide (p.length ≤ d)) &&
    (exchangeAll x (network 12 12 l.2.1) == one M (gate 12 l.1))

theorem link_eq (k d M : Nat) (short : Bool) :
    link k d M short = checkLink 12 k 26 d M short := by
  funext l
  simp only [link,checkLink,seed_eq,steps_eq,exchange_eq,one_eq]

def verify (a : Schedule) (k : Nat) (pairs : List Nat) (c i : Nat)
    (links short : List Link) (cuts : List Cut) : Bool :=
  let p := network 12 26 c
  let M := steps (seed k) p
  let low := passMask p false (a.low-1) (List.finRange 12)
  let high := passMask p true (a.high-1) (List.finRange 12)
  varies M (Fin.ofNat 12 i) &&
    (decide (26 ≤ p.length) || pairs.all (fun z =>
      seen M low high links short z || cuts.any (fun t => t.1 == z))) &&
    links.all (link k (p.length+1) M false) &&
    short.all (link k (p.length+1) M true) &&
    cuts.all (fees a k p M)

theorem replay {a : Schedule} {k : Nat} {pairs : List Nat}
    (v : Valid 12 k 26 a) (full : Complete 12 pairs)
    (c i : Nat) (links short : List Link) (cuts : List Cut)
    (h : verify a k pairs c i links short cuts = true)
    (needed : Required 12 k 26 links) : Excludes 12 k 26 c := by
  apply GapBounds.node v full c i links short cuts _ needed
  simpa only [verify,GapBounds.checkNode,seed_eq,steps_eq,seen_eq,
    varies_eq,link_eq,fees_eq] using h

#print axioms seed_eq
#print axioms band_eq
#print axioms replay
end LayerReplay
