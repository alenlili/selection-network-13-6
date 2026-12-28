import PrefixAudit

/-!
Lower bounds for selection networks via short paths and fixed inputs.
The accompanying PinNine, PinEleven and PinThirteen files supply the
finite derivations. No search code or previous tree files are needed.
-/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-!
Finite sets of binary words as natural numbers. Position z stores membership
of the word whose wire i is bit i of z. No external evaluation is used.
-/

namespace Packed
open LayerCuts

variable {n : Nat}
abbrev W (n : Nat) := Fin n
abbrev N (n : Nat) := Net (W n)
abbrev G (n : Nat) := Gate (W n)
def bits (n z : Nat) : Row (W n) := fun i => z.testBit i.val
def View (n M : Nat) : Family (W n) :=
  fun x => ∃ z, z < 2^n ∧ M.testBit z = true ∧ bits n z = x

private theorem addBit {z i : Nat} (h : z.testBit i = false) :
    z + 2^i = z ||| 2^i := by
  let p := 2^(i+1)
  have hp : 0 < p := Nat.two_pow_pos _
  have rem : z % p < 2^i := by
    apply Nat.lt_of_not_ge
    intro big
    obtain ⟨j,ge,on⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow big
    have jm : j < i+1 := Nat.lt_of_not_ge (fun g =>
      (Nat.not_le.mpr (Nat.mod_lt z hp)) (Nat.le_trans
        (Nat.pow_le_pow_right (by decide) g) (Nat.ge_two_pow_of_testBit on)))
    obtain rfl : j = i := by omega
    simp [p,h] at on
  have fit : z % p + 2^i < 2^(i+1) := by rw [Nat.pow_succ]; omega
  have small : z % p + 2^i = z % p ||| 2^i := by
    have a := Nat.two_pow_add_eq_or_of_lt rem 1
    rw [Nat.mul_one] at a
    rw [Nat.add_comm,a,Nat.or_comm]
  have div := Nat.div_add_mod z p
  calc
    z + 2^i = p * (z / p) + (z % p + 2^i) := by rw [← Nat.add_assoc,div]
    _ = p * (z / p) ||| (z % p + 2^i) := Nat.two_pow_add_eq_or_of_lt fit _
    _ = z ||| 2^i := by
      rw [small,← Nat.or_assoc,← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt z hp),div]

private theorem offBit {z i : Nat} (h : z.testBit i = true) :
    (z - 2^i).testBit i = false ∧ (z - 2^i) + 2^i = z := by
  have le := Nat.ge_two_pow_of_testBit h
  have a := Nat.testBit_two_pow_add_eq (z - 2^i) i
  rw [Nat.add_sub_of_le le,h] at a
  exact ⟨by simpa using a.symm,Nat.sub_add_cancel le⟩

private theorem high {z n : Nat} (h : z < 2^n) (i : Nat) :
    (2^n + z).testBit i = (decide (n=i) || z.testBit i) := by
  rw [Nat.add_comm,addBit (Nat.testBit_lt_two_pow h),Nat.testBit_or,
    Nat.testBit_two_pow,Bool.or_comm]

def combine (n a b : Nat) := a % (2^(2^n)) ||| (b <<< (2^n))
def allBits (n : Nat) := 2^(2^n) - 1

private theorem lo {n z : Nat} (a b : Nat) (h : z < 2^n) :
    (combine n a b).testBit z = a.testBit z := by
  simp [combine,h,Nat.not_le.mpr h]

private theorem hi {n : Nat} (a b z : Nat) :
    (combine n a b).testBit (2^n+z) = b.testBit z := by
  simp [combine,show ¬ 2^n + z < 2^n by omega]

def recursiveStripe : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => if i = n then allBits n <<< 2^n
    else let a := recursiveStripe n i; combine n a a

theorem recursiveStripeBit {z : Nat} (hz : z < 2^n) (i : W n) :
    (recursiveStripe n i.val).testBit z = z.testBit i.val := by
  induction n generalizing z with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Nat.pow_succ] at hz
    by_cases eq : i.val = n
    · rw [recursiveStripe,if_pos eq,eq]
      by_cases l : z < 2^n
      · simp [Nat.testBit_lt_two_pow l,Nat.not_le.mpr l]
      · obtain ⟨r,rfl,hr⟩ : ∃ r, z = 2^n+r ∧ r < 2^n := ⟨z-2^n,by omega,by omega⟩
        simp [allBits,high hr,hr]
    · have lt : i.val < n := by omega
      rw [recursiveStripe,if_neg eq]
      dsimp
      by_cases l : z < 2^n
      · rw [lo _ _ l]; exact ih l ⟨_,lt⟩
      · obtain ⟨r,rfl,hr⟩ : ∃ r, z = 2^n+r ∧ r < 2^n := ⟨z-2^n,by omega,by omega⟩
        rw [hi,high hr]; simp [Ne.symm eq]
        exact ih hr ⟨_,lt⟩


/-- A closed form for the repeating masks at the three widths in this file.
Its agreement with the general recursion is proved before use. -/
def stripes (n i : Nat) := (allBits n / (2^(2^i)+1)) <<< (2^i)

def stripe (n i : Nat) :=
  if n = 9 ∨ n = 11 ∨ n = 13 then stripes n i else recursiveStripe n i

theorem stripeBit {z : Nat} (hz : z < 2^n) (i : W n) :
    (stripe n i.val).testBit z = z.testBit i.val := by
  apply Eq.trans _ (recursiveStripeBit hz i)
  unfold stripe
  split
  · rename_i alt
    have e : ∀ j : W n, stripes n j.val = recursiveStripe n j.val := by
      rcases alt with rfl | rfl | rfl <;> decide +kernel
    rw [e]
  · rfl

def recursiveInputs : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => combine n (recursiveInputs n k) (if k = 0 then 0 else recursiveInputs n (k-1))

def weight (x : Row (W n)) := ((List.finRange n).filter x).length

private theorem weightStep (x : Row (W (n+1))) :
    weight x = weight (fun i : W n => x i.castSucc) + (x (Fin.last n)).toNat := by
  simp [weight,List.finRange_succ_last,List.filter_map,Function.comp_def]
  cases last : x (Fin.last n) <;> simp [last]

theorem recursiveInputsBit {z : Nat} (hz : z < 2^n) (k : Nat) :
    (recursiveInputs n k).testBit z = true ↔ weight (bits n z) = k := by
  induction n generalizing z k with
  | zero =>
    have : z = 0 := by simpa using hz
    subst z
    cases k <;> simp [recursiveInputs,weight]
  | succ n ih =>
    rw [Nat.pow_succ] at hz
    rw [recursiveInputs,weightStep]
    by_cases sm : z < 2^n
    · rw [lo _ _ sm,ih sm]
      have last : bits (n+1) z (Fin.last n) = false := Nat.testBit_lt_two_pow sm
      rw [last]
      rfl
    · obtain ⟨r,rfl,hr⟩ : ∃ r, z = 2^n+r ∧ r < 2^n := ⟨z-2^n,by omega,by omega⟩
      have last : bits (n+1) (2^n+r) (Fin.last n) = true := by simp [bits,high hr]
      have early : (fun i : W n => bits (n+1) (2^n+r) i.castSucc) = bits n r := by
        funext i
        simp [bits,high hr,Ne.symm (Nat.ne_of_lt i.isLt)]
      rw [hi,early,last]
      cases k <;> simp [ih hr]

/-- The three starting masks are cached. The next theorem checks them against
the weight recursion with kernel reduction. -/
def inputs (n k : Nat) :=
  if n = 9 ∧ k = 4 then 0x1000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000 else
  if n = 11 ∧ k = 5 then 0x10000000100010116000000010001011600010116011616680000000100010116000101160116166800010116011616680116166816686880000000010001011600010116011616680001011601161668011616681668688000010116011616680116166816686880011616681668688016686880688080000000000100010116000101160116166800010116011616680116166816686880000101160116166801161668166868800116166816686880166868806880800000010116011616680116166816686880011616681668688016686880688080000116166816686880166868806880800016686880688080006880800080000000 else
  if n = 13 ∧ k = 6 then 0x1000000000000000100000001000101160000000000000001000000010001011600000001000101160001011601161668000000000000000100000001000101160000000100010116000101160116166800000001000101160001011601161668000101160116166801161668166868800000000000000001000000010001011600000001000101160001011601161668000000010001011600010116011616680001011601161668011616681668688000000001000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000000000000000000100000001000101160000000100010116000101160116166800000001000101160001011601161668000101160116166801161668166868800000000100010116000101160116166800010116011616680116166816686880000101160116166801161668166868800116166816686880166868806880800000000001000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000000101160116166801161668166868800116166816686880166868806880800001161668166868801668688068808000166868806880800068808000800000000000000000000001000000010001011600000001000101160001011601161668000000010001011600010116011616680001011601161668011616681668688000000001000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000000000010001011600010116011616680001011601161668011616681668688000010116011616680116166816686880011616681668688016686880688080000001011601161668011616681668688001161668166868801668688068808000011616681668688016686880688080001668688068808000688080008000000000000001000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000000101160116166801161668166868800116166816686880166868806880800001161668166868801668688068808000166868806880800068808000800000000001011601161668011616681668688001161668166868801668688068808000011616681668688016686880688080001668688068808000688080008000000001161668166868801668688068808000166868806880800068808000800000001668688068808000688080008000000068808000800000008000000000000000 else
  recursiveInputs n k

private theorem expanded : inputs n k = recursiveInputs n k := by
  unfold inputs
  split
  · rename_i h; obtain ⟨rfl,rfl⟩ := h; decide +kernel
  split
  · rename_i h; obtain ⟨rfl,rfl⟩ := h; decide +kernel
  split
  · rename_i h; obtain ⟨rfl,rfl⟩ := h; decide +kernel
  · rfl

theorem inputsBit {z : Nat} (hz : z < 2^n) (k : Nat) :
    (inputs n k).testBit z = true ↔ weight (bits n z) = k := by
  rw [expanded,recursiveInputsBit hz]

theorem encode (x : Row (W n)) : ∃ z, z < 2^n ∧ bits n z = x := by
  induction n with
  | zero => exact ⟨0,by decide,funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    obtain ⟨z,hz,h⟩ := ih (fun i => x i.castSucc)
    refine ⟨if x (Fin.last n) then 2^n+z else z, ?_, ?_⟩
    · rw [Nat.pow_succ]; split <;> omega
    funext i
    induction i using Fin.lastCases with
    | last =>
      cases x (Fin.last n) <;> simp [bits,high hz,Nat.testBit_lt_two_pow hz]
    | cast i =>
      have e := congrFun h i
      change z.testBit i.val = x i.castSucc at e
      split <;> simp [bits,high hz,Ne.symm (Nat.ne_of_lt i.isLt),e]

theorem inputView (k : Nat) (x : Row (W n)) :
    View n (inputs n k) x ↔ weight x = k := by
  constructor
  · rintro ⟨z,hz,h,rfl⟩
    exact (inputsBit hz k).mp h
  · intro h
    obtain ⟨z,hz,rfl⟩ := encode x
    exact ⟨z,hz,(inputsBit hz k).mpr h,rfl⟩

end Packed

namespace Packed
open LayerCuts
variable {n : Nat}

def source (M : Nat) (a b : W n) :=
  let t := M &&& stripe n a.val
  (t ^^^ (t &&& stripe n b.val)) &&& allBits n

def shifted (s : Nat) (a b : W n) := (s >>> 2^a.val) <<< 2^b.val

def push (M : Nat) (g : G n) :=
  let s := source M g.1 g.2
  (M ^^^ s) ||| shifted s g.1 g.2

def exchange (M : Nat) (g : G n) :=
  let s := source M g.1 g.2
  let t := source M g.2 g.1
  (M ^^^ s ^^^ t) ||| shifted s g.1 g.2 ||| shifted t g.2 g.1

theorem sourceBit (M : Nat) (a b : W n) (z : Nat) :
    (source M a b).testBit z = true ↔
    z < 2^n ∧ M.testBit z = true ∧ (bits n z) a = true ∧ (bits n z) b = false := by
  by_cases l : z < 2^n
  · simp only [bits,source,allBits,Nat.testBit_and,Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one,stripeBit l a,stripeBit l b,l,decide_true]
    cases M.testBit z <;> cases z.testBit a.val <;> cases z.testBit b.val <;> decide
  · simp [source,allBits,l]

private def trans (a b : W n) := (identity : Label (W n)).flip a b

private theorem arithmetic {z : Nat} (hz : z < 2^n) (a b : W n)
    (on : bits n z a = true) (off : bits n z b = false) :
    z - 2^a.val + 2^b.val < 2^n ∧
    bits n (z - 2^a.val + 2^b.val) = bits n z ∘ (trans a b).idx := by
  have ne : a ≠ b := fun e => by subst a; simp_all
  obtain ⟨ha,ea⟩ := offBit (show z.testBit a.val = true from on)
  have rm : z - 2^a.val ||| 2^a.val = z := by rw [← addBit ha,ea]
  have orig (i : W n) : bits n z i = ((z - 2^a.val).testBit i.val || decide (a=i)) := by
    have u := congrArg (fun w => w.testBit i.val) rm
    simp [Nat.testBit_two_pow] at u
    simpa [bits,Fin.ext_iff] using u.symm
  have hb : (z - 2^a.val).testBit b.val = false := by
    simpa [orig,ne] using off
  rw [addBit hb]
  refine ⟨Nat.or_lt_two_pow (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz) (Nat.pow_lt_pow_of_lt (by decide) b.isLt),?_⟩
  funext i
  change _ = bits n z (if i = a then b else if i = b then a else i)
  by_cases e : i = a
  · subst i
    simp [bits,show b.val ≠ a.val from fun f => ne (Fin.ext f.symm),ha]
    exact off
  by_cases f : i = b
  · subst i
    simp [e, on]
    simp [bits]
  rw [if_neg e,if_neg f,orig]
  simp [bits,show b.val ≠ i.val from fun h => f (Fin.ext h.symm),Ne.symm e]

private theorem moveView (M : Nat) (a b : W n) (y : Row (W n)) :
    View n (shifted (source M a b) a b) y ↔
      ∃ x, View n M x ∧ x a = true ∧ x b = false ∧ x ∘ (trans a b).idx = y := by
  constructor
  · rintro ⟨w,_,h,rfl⟩
    rw [shifted,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_shiftRight,sourceBit] at h
    obtain ⟨ge,l,mem,u,v⟩ := h
    have eq := (arithmetic l a b u v).2
    rw [show 2^a.val + (w-2^b.val) - 2^a.val + 2^b.val = w by omega] at eq
    exact ⟨_,⟨_,l,mem,rfl⟩,u,v,eq.symm⟩
  · rintro ⟨_,⟨z,l,mem,rfl⟩,u,v,rfl⟩
    obtain ⟨small,eq⟩ := arithmetic l a b u v
    have ge : z ≥ 2^a.val := Nat.ge_two_pow_of_testBit u
    refine ⟨_,small,?_,eq⟩
    rw [shifted,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_shiftRight,sourceBit,show 2^a.val + (z - 2^a.val + 2^b.val - 2^b.val) = z by omega]
    exact ⟨by omega,l,mem,u,v⟩

private theorem orView (M P : Nat) (y : Row (W n)) :
    View n (M ||| P) y ↔ View n M y ∨ View n P y := by
  simp only [View,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · rintro ⟨z,l,h | h,rfl⟩
    · exact .inl ⟨z,l,h,rfl⟩
    · exact .inr ⟨z,l,h,rfl⟩
  · rintro (⟨z,l,h,rfl⟩ | ⟨z,l,h,rfl⟩)
    · exact ⟨z,l,.inl h,rfl⟩
    · exact ⟨z,l,.inr h,rfl⟩

private theorem stay (M : Nat) (a b : W n) (y : Row (W n)) :
    View n (M ^^^ source M a b) y ↔ View n M y ∧ ¬ (y a = true ∧ y b = false) := by
  have rel (z : Nat) (l : z < 2^n) :
      (M ^^^ source M a b).testBit z = true ↔
        M.testBit z = true ∧ ¬ (bits n z a = true ∧ bits n z b = false) := by
    rw [Nat.testBit_xor]
    have u := sourceBit M a b z
    cases h : M.testBit z <;> cases i : bits n z a <;> cases j : bits n z b <;>
      simp [h,i,j,l] at u ⊢ <;> simp_all
  constructor
  · rintro ⟨z,l,h,rfl⟩
    exact ⟨⟨z,l,((rel z l).mp h).1,rfl⟩,((rel z l).mp h).2⟩
  · rintro ⟨⟨z,l,h,rfl⟩,d⟩
    exact ⟨z,l,(rel z l).mpr ⟨h,d⟩,rfl⟩

private theorem changed {a b : W n} {x : Row (W n)} (on : x a = true) (off : x b = false) :
    step (a,b) x = x ∘ (trans a b).idx := by
  funext i
  change _ = x (if i = a then b else if i = b then a else i)
  by_cases u : i = a <;> by_cases v : i = b <;> simp_all [step]

private theorem kept {a b : W n} {x : Row (W n)} (h : ¬ (x a = true ∧ x b = false)) :
    step (a,b) x = x := by
  funext i
  by_cases u : i = a <;> by_cases v : i = b <;> cases m : x a <;>
    cases k : x b <;> simp_all [step]

theorem pushView (M : Nat) (g : G n) (y : Row (W n)) :
    View n (push M g) y ↔ ∃ x, View n M x ∧ step g x = y := by
  rcases g with ⟨a,b⟩
  simp only [push,orView,stay,moveView]
  constructor
  · rintro (⟨h,e⟩ | ⟨x,h,u,v,rfl⟩)
    · exact ⟨_,h,kept e⟩
    · exact ⟨_,h,changed u v⟩
  · rintro ⟨x,h,rfl⟩
    by_cases e : x a = true ∧ x b = false
    · exact .inr ⟨_,h,e.1,e.2,(changed e.1 e.2).symm⟩
    · rw [kept e]
      exact .inl ⟨h,e⟩

theorem exchangeView {M : Nat} {x : Row (W n)} (h : View n M x) (a b : W n) :
    View n (exchange M (a,b)) (x ∘ (trans a b).idx) := by
  simp only [exchange,orView,moveView]
  by_cases u : x a = true ∧ x b = false
  · exact .inl (.inr ⟨_,h,u.1,u.2,rfl⟩)
  by_cases v : x b = true ∧ x a = false
  · refine .inr ⟨_,h,v.1,v.2,?_⟩
    funext i
    change x (if i = b then a else if i = a then b else i) =
      x (if i = a then b else if i = b then a else i)
    by_cases e : i = a <;> by_cases f : i = b <;> simp_all
  have eq : x a = x b := by cases i : x a <;> cases j : x b <;> simp_all
  have same : x ∘ (trans a b).idx = x := by
    funext i
    change x (if i = a then b else if i = b then a else i) = x i
    by_cases e : i = a <;> by_cases f : i = b <;> simp_all
  rw [same]
  left; left
  obtain ⟨z,l,m,rfl⟩ := h
  have sa : (source M a b).testBit z = false := by
    apply Bool.eq_false_iff.mpr; intro f; have k := (sourceBit _ _ _ _).mp f; simp [eq] at k
  have sb : (source M b a).testBit z = false := by
    apply Bool.eq_false_iff.mpr; intro f; have k := (sourceBit _ _ _ _).mp f; simp [eq] at k
  exact ⟨z,l,by simp [sa,sb,m],rfl⟩

end Packed

/-! Sufficient checks for each gate of a prefix. -/
namespace Packed
open LayerCuts
variable {n : Nat}

/-- The packed image after a network. -/
def eval (r : Nat) : N n → Nat
  | [] => r
  | g :: p => eval (push r g) p

theorem evalView (r : Nat) (p : N n) :
    View n (eval r p) = Image p (View n r) := by
  induction p generalizing r with
  | nil =>
    funext y
    simp [eval,Image,run]
  | cons g p ih =>
    rw [eval,ih]
    funext y
    apply propext
    constructor
    · rintro ⟨x,h,rfl⟩
      obtain ⟨u,hu,rfl⟩ := (pushView _ _ _).mp h
      exact ⟨_,hu,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact ⟨_,(pushView _ _ _).mpr ⟨_,h,rfl⟩,rfl⟩

/-- Bit i marks a path reaching i after at least d comparisons. The
update removes both endpoints and sends qualifying paths to the
appropriate exit. Completeness of this representation is unnecessary. -/
private def track (e : Bool) (g : G n) (curr prior : Nat) : Nat :=
  let touched := 2^g.1.val ||| 2^g.2.val
  let rest := curr ^^^ (curr &&& touched)
  if prior.testBit g.1.val || prior.testBit g.2.val then rest ||| 2^(dest e g).val else rest

private def reaches (p : N n) (e : Bool) (d s : Nat) :=
  ∀ i : W n, s.testBit i.val = true → ∃ w, d ≤ (path e w p).2 ∧ (path e w p).1 = i

private theorem tracked {p : N n} {e : Bool} {d f c b : Nat} (g : G n)
    (now : reaches p e d c) (prev : reaches p e f b) (lt : d ≤ f+1) :
    reaches (p ++ [g]) e d (track e g c b) := by
  intro i h
  have stepHit (j : W n) (hit : Hit j g) (m : b.testBit j.val = true) :
      ∃ w, d ≤ (path e w (p ++ [g])).2 ∧ (path e w (p ++ [g])).1 = dest e g := by
    obtain ⟨w,le,eq⟩ := prev j m
    exact ⟨w,by simp only [PathBounds.pathJoin,eq,path,if_pos hit];exact ⟨by omega,trivial⟩⟩
  have keep (a : (c ^^^ (c &&& (2^g.1.val ||| 2^g.2.val))).testBit i.val = true) :
      ∃ w, d ≤ (path e w (p ++ [g])).2 ∧ (path e w (p ++ [g])).1 = i := by
    simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow] at a
    have miss : ¬ Hit i g := by
      rintro (rfl|rfl) <;> simp at a
    have one : c.testBit i.val = true := by
      cases u : c.testBit i.val
      · simp [u] at a
      · rfl
    obtain ⟨w,le,eq⟩ := now i one
    exact ⟨w,by simp [PathBounds.pathJoin,eq,path,miss,le]⟩
  simp only [track] at h
  split at h
  · rename_i ok
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | eq
    · apply keep; simpa only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] using h
    · rw [← Fin.ext eq]
      exact (Bool.or_eq_true _ _).mp ok |>.elim (stepHit _ (.inl rfl)) (stepHit _ (.inr rfl))
  · exact keep h

private def advance (e : Bool) (s : Nat × Nat × Nat) (g : G n) :=
  (track e g s.1 s.1, track e g s.2.1 s.1, track e g s.2.2 s.2.1)

private def targets (p : N n) (e : Bool) :=
  p.foldl (advance e) (2^n-1,0,0)

private theorem trackedAll (p : N n) (e : Bool) :
    reaches p e 0 (targets p e).1 ∧ reaches p e 1 (targets p e).2.1 ∧
    reaches p e 2 (targets p e).2.2 := by
  rw [← List.reverse_reverse p]
  generalize p.reverse = l
  induction l with
  | nil =>
    refine ⟨fun i _ => ⟨i,by simp [path]⟩,?_,?_⟩ <;> intro i h <;> simp [targets] at h
  | cons g l ih =>
    rw [List.reverse_cons]
    have eq : targets (l.reverse ++ [g]) e = advance e (targets l.reverse e) g := by
      simp [targets,List.foldl_append]
    rw [eq]
    exact ⟨tracked g ih.1 ih.1 (by decide),tracked g ih.2.1 ih.1 (by decide),
      tracked g ih.2.2 ih.2.1 (by decide)⟩

def routes (p : N n) (e : Bool) :=
  let s := targets p e
  if e then s.2.2 else s.2.1

private theorem routeWitness (p : N n) (e : Bool) :
    reaches p e (1+e.toNat) (routes p e) := by
  cases e
  · exact (trackedAll p false).2.1
  · exact (trackedAll p true).2.2

def both (M : Nat) (g : G n) (e : Bool) :=
  let a := stripe n g.1.val
  let b := stripe n g.2.val
  let all := allBits n
  if e then (M &&& all) &&& (a &&& b)
  else (M &&& all) &&& (all ^^^ (a ||| b))

private theorem bothWitness {M : Nat} {g : G n} {e : Bool} (h : both M g e ≠ 0) :
    ∃ x, View n M x ∧ x g.1 = e ∧ x g.2 = e := by
  obtain ⟨z,hz⟩ := Nat.exists_testBit_ne_of_ne h
  have f : z < 2^n := by
    apply Nat.lt_of_not_ge
    intro le
    cases e <;> simp [both,allBits,Nat.not_lt.mpr le] at hz
  cases e <;> simp [both,allBits,f,stripeBit f] at hz <;>
    exact ⟨_,⟨z,f,hz.1,rfl⟩,hz.2⟩

def starts (n k : Nat) := View n (inputs n k)

structure Bounds (n k B : Nat) : Prop where
  basic : ∀ p : N n, Collapses p (starts n k) → B ≤ p.length
  remove : ∀ (i : W n) (e : Bool), Smaller (starts n k) i e (B - (2 + e.toNat))

def expensive (M : Nat) (g : G n) (mask : Nat) (e : Bool) : Bool :=
  (mask.testBit g.1.val || mask.testBit g.2.val) && (both M g (!e) != 0)

theorem over {k B : Nat} (bounds : Bounds n k B)
    {p q : N n} {M : Nat} {g : G n} (e : Bool) (exactRows : View n M = Image p (starts n k))
    (use : Useful (View n M) g)
    (fee : expensive M g (routes p e) e = true)
    (ok : Collapses ((p ++ [g]) ++ q) (starts n k))
    (cap : ((p ++ [g]) ++ q).length ≤ B) : False := by
  simp only [expensive,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at fee
  have charged : ∃ w : W n,
      2 + e.toNat ≤ (path e w (p ++ [g])).2 ∧
      (path e w (p ++ [g])).1 = dest e g := by
    have h (i : W n) (hit : Hit i g)
        (hh : (routes p e).testBit i.val = true) :
        ∃ w, 2 + e.toNat ≤ (path e w (p ++ [g])).2 ∧
          (path e w (p ++ [g])).1 = dest e g := by
      obtain ⟨w,c,eq⟩ := routeWitness _ _ _ hh
      refine ⟨w,?_⟩
      simp only [PathBounds.pathJoin,eq,path,if_pos hit]
      exact ⟨by omega,trivial⟩
    exact fee.1.elim (h _ (.inl rfl)) (h _ (.inr rfl))
  obtain ⟨w,c,eq⟩ := charged
  obtain ⟨x,hx,u,v⟩ := bothWitness fee.2
  obtain ⟨y,hy,a,b⟩ := use true
  have ne : g.2 ≠ g.1 := fun t => by rw [t,a] at b; contradiction
  have image (z : Row (W n)) (hz : View n M z) :
      Image (p ++ [g]) (starts n k) (step g z) := by
    rw [exactRows] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact ⟨_,ht,by rw [runAppend]; rfl⟩
  have mixed : Varies (Image (p ++ [g]) (starts n k)) (path e w (p ++ [g])).1 := by
    refine ⟨_,_,image _ hx,image _ hy,?_⟩
    rw [eq]
    cases e <;> simp_all [step,dest]
  have h := (costCut _ _ _ _ _ _ ok (bounds.remove w e)).2 mixed
  omega

def active (M : Nat) (g : G n) : Bool :=
  (source M g.1 g.2 != 0) && (source M g.2 g.1 != 0)

theorem activeOfUseful {M : Nat} {g : G n} (use : Useful (View n M) g) :
    active M g = true := by
  have present {a b : W n} {x : Row (W n)} (hx : View n M x) (s : x a = true)
      (t : x b = false) : source M a b ≠ 0 := by
    obtain ⟨z,hz,h,rfl⟩ := hx
    have on := (sourceBit M a b z).mpr ⟨hz,h,s,t⟩
    intro e
    simp [e] at on
  obtain ⟨x,hx,a,b⟩ := use true
  obtain ⟨y,hy,c,d⟩ := use false
  simp only [active,Bool.and_eq_true,bne_iff_ne]
  exact ⟨present hx a b,present hy d c⟩

def mixed (M : Nat) (i : W n) : Bool :=
  let v := M &&& allBits n
  let o := v &&& stripe n i.val
  (o != 0) && (o != v)

theorem witnessMixed {M : Nat} {i : W n} (h : mixed M i = true) : Varies (View n M) i := by
  simp only [mixed,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨a,x⟩ := Nat.exists_testBit_ne_of_ne h.1
  obtain ⟨b,y⟩ := Nat.exists_testBit_ne_of_ne h.2
  have ax : a < 2^n := by
    apply Nat.lt_of_not_ge; intro e; simp [allBits,Nat.not_lt.mpr e] at x
  have by' : b < 2^n := by
    apply Nat.lt_of_not_ge; intro e; simp [allBits,Nat.not_lt.mpr e] at y
  simp [allBits,ax,stripeBit ax i] at x
  have w : M.testBit b = true ∧ b.testBit i.val = false := by
    simp only [allBits,Nat.testBit_and,Nat.testBit_two_pow_sub_one,stripeBit by' i,
      by',decide_true,Bool.and_true] at y
    cases h₁ : M.testBit b <;> cases h₂ : b.testBit i.val <;> simp_all
  exact ⟨_,_,⟨a,ax,x.1,rfl⟩,⟨b,by',w.1,rfl⟩,by simp [bits,x.2,w.2]⟩

end Packed

namespace Packed
open LayerCuts
variable {n k B : Nat} [NeZero n]

/-- Codes store gates in bytes with the earliest gate in the low byte.
The checker needs no uniqueness of codes. -/
def gate (n : Nat) [NeZero n] (c : Nat) : G n :=
  (Fin.ofNat n (c / 16 % 16), Fin.ofNat n (c % 16))

def network (n : Nat) [NeZero n] : Nat → Nat → N n
  | 0, _ => []
  | d+1, c => if c = 0 then [] else gate n c :: network n d (c / 256)

def rearrange (r : Nat) : N n → Nat
  | [] => r
  | g :: p => rearrange (exchange r g) p

omit [NeZero n] in
theorem send (r : Nat) (p q : N n) (ok : Collapses q (View n (rearrange r p))) :
    ∃ q' : N n, q'.length = q.length ∧ Collapses q' (View n r) := by
  induction p generalizing r with
  | nil => exact ⟨q,rfl,ok⟩
  | cons g p ih =>
    obtain ⟨t,len,h⟩ := ih (exchange r g) ok
    let u := (identity : Label (W n)).flip g.1 g.2
    exact ⟨t.map u.rename, by simp [len], reuse u _ _ (fun _ hx => exchangeView hx g.1 g.2) _ h⟩

/-- The suffix property of a proved node. -/
def Excludes (n k B c : Nat) [NeZero n] :=
  ∀ q : N n, ((network n B c) ++ q).length ≤ B →
    Collapses (network n B c ++ q) (starts n k) → False

abbrev Link := Nat × Nat × Nat

def Required (n k B : Nat) [NeZero n] : List Link → Prop
  | [] => True
  | l :: ls => Excludes n k B l.2.2 ∧ Required n k B ls

theorem requiredAt {ls : List Link} (h : Required n k B ls) (l : Link) (hl : l ∈ ls) :
    Excludes n k B l.2.2 := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    rw [Required] at h
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h.1
    · exact ih h.2 hl

def checkLink (n : Nat) [NeZero n] (k B d M : Nat) (short : Bool) (l : Link) :=
  let p := network n B l.2.2
  let x := eval (inputs n k) p
  (if short then decide (p.length < d) else decide (p.length ≤ d)) &&
    (rearrange x (network n n l.2.1) == push M (gate n l.1))

private theorem linked (lb : Bounds n k B) {p q : N n} {M : Nat}
    (matchRow : View n M = Image p (starts n k)) (s : Bool) (l : Link)
    (h : checkLink n k B (p.length+1) M s l = true)
    (prior : s = false → Excludes n k B l.2.2)
    (ok : Collapses ((p ++ [gate n l.1]) ++ q) (starts n k))
    (cap : ((p ++ [gate n l.1]) ++ q).length ≤ B) : False := by
  simp only [checkLink,Bool.and_eq_true,beq_iff_eq] at h
  have eq : View n (push M (gate n l.1)) = Image (p ++ [gate n l.1]) (starts n k) := by
    funext y
    apply propext
    rw [pushView,matchRow]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,hx,by rw [runAppend]; rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨_,hx,rfl⟩,by rw [runAppend]; rfl⟩
  have works := (suffix _ _ _).mp ok
  rw [← eq,← h.2] at works
  obtain ⟨q',len,good⟩ := send _ _ _ works
  rw [evalView] at good
  have yes := (suffix _ _ _).mpr good
  cases s
  · apply prior rfl q' _ yes
    simp only [List.length_append,List.length_cons,List.length_nil] at cap ⊢
    have le : (network n B l.2.2).length ≤ p.length+1 := by simpa using h.1
    omega
  · have bound := lb.basic _ yes
    have lt : (network n B l.2.2).length < p.length+1 := by simpa using h.1
    simp only [List.length_append,List.length_cons,List.length_nil] at cap bound
    omega

def covered (n M low high : Nat) [NeZero n] (links short : List Link) (t : Nat) : Bool :=
  let g := gate n t
  expensive M g low false || expensive M g high true || !active M g ||
    links.any (fun l => l.1 == t) || short.any (fun l => l.1 == t)

abbrev Complete (n : Nat) [NeZero n] (pairs : List Nat) :=
  ∀ a b : W n, a.val < b.val → ∃ t ∈ pairs, gate n t = (a,b)

end Packed

namespace Packed
open LayerCuts PathBounds
variable {n k B : Nat}

abbrev EnumW (n : Nat) := (List.finRange n).Nodup ∧ ∀ i : W n, i ∈ List.finRange n

theorem richInputs (en : EnumW n) : Rich (starts n k) (List.finRange n) k := by
  intro b nb len _
  let x : Row (W n) := fun i => decide (i ∈ b)
  have perm : ((List.finRange n).filter x).Perm b := by
    apply List.perm_iff_count.mpr
    intro i
    have nd : ((List.finRange n).filter x).Nodup := en.1.sublist List.filter_sublist
    simp only [nd.count,nb.count,List.mem_filter,en.2,true_and,x,decide_eq_true_eq]
  exact ⟨x,(inputView _ _).mpr (perm.length_eq.trans len),fun _ _ => by simp [x]⟩

theorem bounds (en : EnumW n) (size : 2 ≤ k ∧ k < n)
    (low : Bound (W n) (n-1) k (B-2)) (high : Bound (W n) (n-1) (k-1) (B-3)) :
    Bounds n k B := by
  have basic := raiseBound n k (B-2) 2 false (by omega) (Or.inr ⟨rfl,size.1⟩) low
  constructor
  · intro p ok
    have r := basic _ _ p en.1 List.length_finRange (richInputs en)
      (fun i h => (h (en.2 i)).elim) ok
    omega
  · intro i e p avoid ok
    have prev : Bound (W n) (n-1) (k-e.toNat) (B-(2+e.toNat)) := by
      cases e
      · exact low
      · exact high
    refine prev _ _ p (en.1.erase i) (by rw [List.length_erase_of_mem (en.2 i),List.length_finRange])
      (restrict en.1 (richInputs en) i (en.2 i) e (by cases e <;> simp <;> omega)) ?_ ok
    intro j h
    by_cases eq : j = i
    · subst j; exact avoid
    · exact (h (en.1.mem_erase_iff.mpr ⟨eq,en.2 j⟩)).elim

theorem atRoot [NeZero n] (h : Excludes n k B 0) (p : N n)
    (ok : Collapses p (starts n k)) : B+1 ≤ p.length := by
  have eq : network n B 0 = [] := by cases B <;> simp [network]
  by_cases cap : p.length ≤ B
  · exact (h p (by simpa [eq]) (by simpa [eq])).elim
  · omega

private theorem complement (xs : List (W n)) (f : Row (W n)) :
    (xs.filter (fun i => !(f i))).length + (xs.filter f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : f i <;> simp [h] <;> omega

variable {ι : Type} [DecidableEq ι]

def outside (dual : Bool) (b : Bool) := if dual then !b else b
def readRow (dual : Bool) (f : W n → ι) (x : Row ι) : Row (W n) :=
  fun i => outside dual (x (f i))

/-- Restrict an active network to the chosen labelling. Complementation
reverses each comparison without changing the number of gates. -/
theorem restrictRun (A : List ι) (gs : Net ι) (inside : Inside gs A)
    (f : W n → ι) (inj : ∀ {i j}, f i = f j → i = j) (all : ∀ a ∈ A, ∃ i, f i = a)
    (dual : Bool) :
    ∃ p : N n, p.length = gs.length ∧ ∀ x, run p (readRow dual f x) = readRow dual f (run gs x) := by
  induction gs with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨p,len,hp⟩ := ih (fun a ha v hv => inside a ha v (List.mem_cons_of_mem _ hv))
    have ha : g.1 ∈ A := Classical.byContradiction fun h =>
      (inside _ h g List.mem_cons_self).1 rfl
    have hb : g.2 ∈ A := Classical.byContradiction fun h =>
      (inside _ h g List.mem_cons_self).2 rfl
    obtain ⟨a,ea⟩ := all _ ha
    obtain ⟨b,eb⟩ := all _ hb
    let edge : G n := if dual then (b,a) else (a,b)
    refine ⟨edge :: p, by simp [len], ?_⟩
    intro x
    have eq : step edge (readRow dual f x) = readRow dual f (step g x) := by
      funext i
      have h1 : f i = g.1 ↔ i = a := by rw [← ea]; exact ⟨inj, congrArg _⟩
      have h2 : f i = g.2 ↔ i = b := by rw [← eb]; exact ⟨inj, congrArg _⟩
      by_cases u : i = a <;> by_cases v : i = b <;> cases dual <;>
        simp [step, edge, readRow, outside, h1, h2, ea, eb, u, v,
          Bool.and_comm, Bool.or_comm] <;> simp_all
    rw [run, eq, hp, run]

theorem lift (L : Nat) (enum : EnumW n) (closed : ∀ p : N n, Collapses p (starts n k) → L ≤ p.length)
    (dual : Bool) : Bound ι n (if dual then n-k else k) L := by
  intro A Y gs nd len rich inside ok
  let f : W n → ι := fun i => A[i.val]'(by omega)
  have inj : ∀ {i j}, f i = f j → i = j := by
    intro i j hij
    have pw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
    apply Fin.ext
    by_cases lt : i.val < j.val
    · exact (pw _ _ (by omega) (by omega) lt hij).elim
    by_cases gt : j.val < i.val
    · exact (pw _ _ (by omega) (by omega) gt hij.symm).elim
    omega
  have all : ∀ a ∈ A, ∃ i, f i = a := by
    intro a ha
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨i,by omega⟩,eq⟩
  obtain ⟨p,pl,simulate⟩ := restrictRun A gs inside f inj all dual
  have realize (x : Row (W n)) (hx : starts n k x) : ∃ u, Y u ∧ readRow dual f u = x := by
    let t := (List.finRange n).filter (fun i => outside dual (x i))
    have size : t.length = (if dual then n-k else k) := by
      have wt := (inputView _ _).mp hx
      unfold weight at wt
      have sum := complement (List.finRange n) x
      rw [List.length_finRange,wt] at sum
      cases dual
      · exact wt
      · change ((List.finRange n).filter (fun i => !(x i))).length = n-k
        omega
    have nn : (t.map f).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne e => ne (inj e)) (enum.1.sublist List.filter_sublist)
    obtain ⟨u,hu,e⟩ := rich (t.map f) nn (by rw [List.length_map]; exact size)
      (by
        intro a ha
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        exact List.getElem_mem _)
    refine ⟨u,hu,?_⟩
    funext i
    have hit : u (f i) = true ↔ outside dual (x i) = true := by
      rw [e _ (List.getElem_mem _), List.mem_map]
      constructor
      · rintro ⟨j,hj,h⟩
        obtain rfl := inj h
        exact (List.mem_filter.mp hj).2
      · exact fun h => ⟨i,List.mem_filter.mpr ⟨enum.2 i,h⟩,rfl⟩
    unfold readRow
    cases dual <;> cases a : u (f i) <;> cases b : x i <;> simp_all [outside]
  rw [← pl]
  apply closed
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := realize x hx
  obtain ⟨v,hv,rfl⟩ := realize y hy
  rw [simulate,simulate,ok _ hu _ hv]

end Packed

/-!
On a restricted class of inputs a gate with only one possible order can be
eliminated. There is also a future charge: every wire still varying on the
full class but fixed to the same bit on the restriction needs another
eliminable gate. A gate touching two such wires leaves at least one of them.
-/
namespace PinCuts
open LayerCuts Packed
variable {n : Nat}

def BoundOn (X : Family (W n)) (b : Nat) := ∀ p : N n, Collapses p X → b ≤ p.length

/-- The step consumes no comparison on the restricted problem when it
acts there as a fixed permutation. -/
theorem skip {X : Family (W n)} {g : G n} {q : N n} (bad : ¬ Useful X g)
    (ok : Collapses q (Image [g] X)) : ∃ t : N n, Collapses t X ∧ t.length ≤ q.length := by
  apply Classical.byContradiction
  intro no
  apply bad
  have u := usefulInShortest [] q g X ((suffix [g] q X).mpr ok) (by
    intro r h
    have gt : ¬ r.length ≤ q.length := fun le => no ⟨r,h,le⟩
    simp; omega)
  simpa [Useful,Image,run] using u

def Marked (X Y : Family (W n)) (e : Bool) (i : W n) :=
  Varies X i ∧ ∀ x, Y x → x i = e

private theorem blocked {X Y : Family (W n)} {i : W n} {g : G n} {e : Bool}
    (h : Marked X Y e i) (hit : Hit i g) : ¬ Useful Y g := by
  intro ok
  rcases hit with rfl | rfl
  · obtain ⟨x,hx,v,_⟩ := ok (!e)
    rw [h.2 x hx] at v
    cases e <;> contradiction
  · obtain ⟨x,hx,_,v⟩ := ok e
    rw [h.2 x hx] at v
    cases e <;> contradiction

private theorem unchanged {X Y : Family (W n)} {i : W n} {g : G n} {e : Bool}
    (h : Marked X Y e i) (miss : ¬ Hit i g) :
    Marked (Image [g] X) (Image [g] Y) e i := by
  have same (x : Row (W n)) : step g x i = x i := by
    simp [step,show i ≠ g.1 from fun r => miss (.inl r),show i ≠ g.2 from fun r => miss (.inr r)]
  constructor
  · obtain ⟨x,y,hx,hy,v⟩ := h.1
    exact ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,by simp [run,same,v]⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (same x).trans (h.2 _ hx)

private theorem survives {X Y : Family (W n)} {g : G n} {e : Bool}
    (sub : ∀ x, Y x → X x) (someY : ∃ x, Y x)
    (lo : Marked X Y e (dest e g)) (hi : Marked X Y e (dest (!e) g)) :
    Marked (Image [g] X) (Image [g] Y) e (dest (!e) g) := by
  have fixed (x : Row (W n)) (hx : Y x) : step g x (dest (!e) g) = e := by
    have a := lo.2 _ hx
    have b := hi.2 _ hx
    cases e <;> by_cases neq : g.2 = g.1 <;> simp_all [step,dest]
  obtain ⟨x,hx⟩ := someY
  have pick : ∃ y, X y ∧ y (dest e g) ≠ e := by
    obtain ⟨u,v,hu,hv,ne⟩ := lo.1
    by_cases h : u (dest e g) = e
    · exact ⟨v,hv,fun eq => ne (h.trans eq.symm)⟩
    · exact ⟨u,hu,h⟩
  obtain ⟨y,hy,yb⟩ := pick
  have opp : step g y (dest (!e) g) ≠ e := by
    cases e <;> by_cases neq : g.2 = g.1 <;> simp_all [step,dest]
  refine ⟨⟨_,_,⟨y,hy,rfl⟩,⟨x,sub _ hx,rfl⟩,?_⟩,?_⟩
  · simp only [run,fixed _ hx]; exact opp
  · rintro _ ⟨u,hu,rfl⟩; exact fixed _ hu

theorem suffixCharge (q : N n) (X Y : Family (W n))
    (sub : ∀ x, Y x → X x) (someY : ∃ x, Y x) (e : Bool)
    (S : List (W n)) (nd : S.Nodup) (mark : ∀ i ∈ S, Marked X Y e i)
    (ok : Collapses q X) :
    ∃ t : N n, Collapses t Y ∧ t.length + S.length ≤ q.length := by
  induction q generalizing X Y S with
  | nil =>
    have emp : S = [] := by
      cases S with
      | nil => rfl
      | cons i s =>
        obtain ⟨x,y,hx,hy,ne⟩ := (mark _ List.mem_cons_self).1
        exact (ne (congrFun (ok _ hx _ hy) _)).elim
    exact ⟨[],fun x hx y hy => ok x (sub x hx) y (sub y hy),by simp [emp]⟩
  | cons g q ih =>
    have sub' : ∀ x, Image [g] Y x → Image [g] X x := by
      rintro _ ⟨x,hx,rfl⟩; exact ⟨x,sub x hx,rfl⟩
    have some' : ∃ x, Image [g] Y x := by
      obtain ⟨x,hx⟩ := someY; exact ⟨_,x,hx,rfl⟩
    have works := (suffix [g] q X).mp ok
    by_cases any : ∃ i ∈ S, Hit i g
    · obtain ⟨i,hi,hit⟩ := any
      let a := dest e g
      let b := dest (!e) g
      have which (w : W n) (h : Hit w g) : w = a ∨ w = b := by
        rcases h with rfl | rfl <;> cases e <;> simp [a,b,dest]
      let j := if a ∈ S then a else b
      have hj : j ∈ S := by
        unfold j; split
        · assumption
        · rename_i no
          rcases which i hit with rfl | rfl
          · contradiction
          · exact hi
      have keep : ∀ w ∈ S.erase j, Marked (Image [g] X) (Image [g] Y) e w := by
        intro w hw
        obtain ⟨ne,old⟩ := nd.mem_erase_iff.mp hw
        by_cases h : Hit w g
        · rcases which _ h with left | right
          · exact (ne (by simp [j,left,show a ∈ S from left ▸ old])).elim
          · have aa : a ∈ S := by
              apply Classical.byContradiction
              intro no; exact ne (by simp [j,no,right])
            rw [right]
            exact survives sub someY (mark _ aa) (mark b (by rw [← right]; exact old))
        · exact unchanged (mark _ old) h
      obtain ⟨t,collapse,paid⟩ := ih _ _ sub' some' _ (nd.erase j) keep works
      obtain ⟨v,yes,le⟩ := skip (blocked (mark _ hi) hit) collapse
      rw [List.length_erase_of_mem hj] at paid
      exact ⟨v,yes,by rw [List.length_cons];omega⟩
    · have keep : ∀ i ∈ S, Marked (Image [g] X) (Image [g] Y) e i :=
        fun i hi => unchanged (mark i hi) (fun h => any ⟨i,hi,h⟩)
      obtain ⟨t,collapse,paid⟩ := ih _ _ sub' some' _ nd keep works
      exact ⟨g :: t,(suffix [g] t Y).mpr collapse,by simp;omega⟩

/-- Number of gates already removable from the prefix, and its image. -/
def paid (M : Nat) : N n → Nat × Nat
  | [] => (0,M)
  | g :: q =>
    let r := paid (push M g) q
    (r.1 + (if active M g then 0 else 1), r.2)

theorem paidImage (M : Nat) (p : N n) : View n (paid M p).2 = Image p (View n M) := by
  have eq : (paid M p).2 = eval M p := by
    induction p generalizing M with
    | nil => rfl
    | cons g p ih => exact ih (push M g)
  rw [eq,evalView]

theorem prefixCharge (p q : N n) (M : Nat)
    (endOK : Collapses q (View n (paid M p).2)) :
    ∃ t : N n, Collapses t (View n M) ∧ t.length + (paid M p).1 ≤ p.length + q.length := by
  induction p generalizing M with
  | nil => exact ⟨q,endOK,by simp [paid]⟩
  | cons g p ih =>
    obtain ⟨a,ha,len⟩ := ih (push M g) endOK
    have eq : View n (push M g) = Image [g] (View n M) := evalView M [g]
    rw [eq] at ha
    rw [paid,List.length_cons]
    by_cases u : active M g = true
    · exact ⟨g :: a,(suffix [g] a _).mpr ha,by simp [u];omega⟩
    · obtain ⟨t,ok,le⟩ := skip (fun h => u (activeOfUseful h)) ha
      exact ⟨t,ok,by simp [u];omega⟩

theorem feeLower (p q : N n) (X : Family (W n)) (M L : Nat)
    (sub : ∀ x, View n M x → X x) (someY : ∃ x, View n M x)
    (lb : BoundOn (View n M) L) (e : Bool) (S : List (W n)) (nd : S.Nodup)
    (mark : ∀ i ∈ S, Marked (Image p X) (View n (paid M p).2) e i)
    (ok : Collapses (p ++ q) X) :
    L + (paid M p).1 + S.length ≤ (p ++ q).length := by
  have inc : ∀ x, View n (paid M p).2 x → Image p X x := by
    rw [paidImage]
    rintro _ ⟨x,hx,rfl⟩;exact ⟨x,sub _ hx,rfl⟩
  have non : ∃ x, View n (paid M p).2 x := by
    rw [paidImage]
    obtain ⟨x,hx⟩ := someY; exact ⟨_,x,hx,rfl⟩
  obtain ⟨u,hu,le⟩ := suffixCharge q _ _ inc non e S nd mark ((suffix _ _ _).mp ok)
  obtain ⟨v,hv,le'⟩ := prefixCharge p u _ hu
  have lower := lb v hv
  rw [List.length_append];omega

#print axioms skip
#print axioms suffixCharge
#print axioms prefixCharge
#print axioms feeLower
end PinCuts

namespace PinCuts
open Packed LayerCuts PathBounds

variable {n k B : Nat}

private theorem applyLayer {X : Family (W n)} {A : List (W n)} {r b : Nat}
    (low : Bound (W n) A.length r b) (nd : A.Nodup) (rich : Rich X A r)
    (pad : ∀ i, i ∉ A → ¬ Varies X i) : BoundOn X b := by
  intro p ok
  obtain ⟨q,len,h⟩ := TreeSound.shortest X p.length p (Nat.le_refl _) ok
  have inside : Inside q A := by
    intro i hi
    apply TreeSound.idle X [] q h i
    rintro ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,ne⟩
    exact pad i hi ⟨x,y,hx,hy,ne⟩
  exact Nat.le_trans (low A X q nd rfl rich inside h.1) len

def singlePrice (e : Bool) := 2+e.toNat
def pairPrice (n : Nat) (e f : Bool) :=
  if e && f then (if n = 9 then 6 else 7) else 5

structure Costs (n k B : Nat) : Prop where
  core : Bounds n k B
  single : ∀ (i : W n) (e : Bool),
    BoundOn (Fixed (starts n k) i e) (B - singlePrice e)
  pair : ∀ (i j : W n) (e f : Bool), i ≠ j →
    BoundOn (Fixed (Fixed (starts n k) i e) j f) (B - pairPrice n e f)

theorem costs (en : EnumW n) (s : 2 ≤ k ∧ k < n)
    (l : Bound (W n) (n-1) k (B-2)) (h : Bound (W n) (n-1) (k-1) (B-3))
    (ll : Bound (W n) (n-2) k (B-5)) (lh : Bound (W n) (n-2) (k-1) (B-5))
    (hh : Bound (W n) (n-2) (k-2) (B-(if n = 9 then 6 else 7))) :
    Costs n k B := by
  have one (i : W n) (e : Bool) : Rich (Fixed (starts n k) i e)
      ((List.finRange n).erase i) (k-e.toNat) :=
    restrict en.1 (richInputs en) i (en.2 i) e (by cases e <;> simp <;> omega)
  have len (i : W n) : ((List.finRange n).erase i).length = n-1 := by
    rw [List.length_erase_of_mem (en.2 i),List.length_finRange]
  refine ⟨bounds en s l h,?_,?_⟩
  · intro i e
    refine applyLayer ?_ (en.1.erase i) (one i e) ?_
    · rw [len]
      cases e
      · exact l
      · exact h
    · intro w hw
      have eq : w = i := Classical.byContradiction fun ne =>
        hw (en.1.mem_erase_iff.mpr ⟨ne,en.2 _⟩)
      rintro ⟨x,y,hx,hy,ne⟩
      exact ne (by rw [eq,hx.2,hy.2])
  · intro i j e f ne
    have jmem := en.1.mem_erase_iff.mpr ⟨Ne.symm ne,en.2 j⟩
    have r := restrict (en.1.erase _) (one i e) j jmem f
      (by cases e <;> cases f <;> simp <;> omega)
    refine applyLayer ?_ ((en.1.erase i).erase j) r ?_
    · rw [List.length_erase_of_mem jmem,len]
      cases e <;> cases f
      · exact ll
      · exact lh
      · exact lh
      · exact hh
    · rintro w hw ⟨x,y,hx,hy,v⟩
      by_cases a : w = i
      · exact v (by rw [a,hx.1.2,hy.1.2])
      by_cases b : w = j
      · exact v (by rw [b,hx.2,hy.2])
      exact hw ((en.1.erase i).mem_erase_iff.mpr
        ⟨b,en.1.mem_erase_iff.mpr ⟨a,en.2 w⟩⟩)

/-- Restriction is on the input row, before any comparison. -/
def filterRows (M : Nat) (i : W n) (e : Bool) :=
  let one := M &&& stripe n i.val
  if e then one else M ^^^ one

private theorem filterView (M : Nat) (i : W n) (e : Bool) :
    View n (filterRows M i e) = Fixed (View n M) i e := by
  have spec (z : Nat) (hz : z < 2^n) :
      (filterRows M i e).testBit z = true ↔ M.testBit z = true ∧ bits n z i = e := by
    cases e <;> simp [filterRows,bits,stripeBit hz i] <;> cases M.testBit z <;> cases z.testBit i.val <;> decide
  funext x
  apply propext
  constructor
  · rintro ⟨z,hz,on,rfl⟩
    obtain ⟨m,v⟩ := (spec z hz).mp on
    exact ⟨⟨z,hz,m,rfl⟩,v⟩
  · rintro ⟨⟨z,hz,m,rfl⟩,v⟩
    exact ⟨z,hz,(spec z hz).mpr ⟨m,v⟩,rfl⟩

def initial (k : Nat) (i j : W n) (e f : Bool) :=
  let s := filterRows (inputs n k) i e
  if i = j then s else filterRows s j f

def price (i j : W n) (e f : Bool) :=
  if i = j then singlePrice e else pairPrice n e f

private theorem pinLower (cost : Costs n k B) (i j : W n) (e f : Bool) :
    BoundOn (View n (initial k i j e f)) (B-price i j e f) ∧
      ∀ x, View n (initial k i j e f) x → starts n k x := by
  by_cases eq : i = j
  · simp only [initial,price,if_pos eq,filterView]
    exact ⟨cost.single i e,fun _ h => h.1⟩
  · simp only [initial,price,if_neg eq,filterView]
    exact ⟨cost.pair i j e f eq,fun _ h => h.1.1⟩

private theorem notEmpty {m : Nat} (h : m &&& allBits n ≠ 0) : ∃ x, View n m x := by
  obtain ⟨z,hz⟩ := Nat.exists_testBit_ne_of_ne h
  simp [allBits] at hz
  exact ⟨_,z,hz.1,hz.2,rfl⟩

def constant (m : Nat) (i : W n) (e : Bool) :=
  (m &&& stripe n i.val) == (if e then m else 0)

private theorem fixedColumn {m : Nat} {i : W n} {e : Bool}
    (h : constant m i e = true) : ∀ x, View n m x → x i = e := by
  rintro _ ⟨z,hz,on,rfl⟩
  simp only [constant,beq_iff_eq] at h
  have a := congrArg (fun r => r.testBit z) h
  cases e <;> simpa [bits,on,stripeBit hz i] using a

/-- Gate, two pin codes, common frozen value, and charged wires.
Repeated pin index means one pin. Codes at least 16 fix a one. -/
abbrev Cut := Nat × Nat × Nat × Bool × List Nat
variable [NeZero n]

def index (n : Nat) [NeZero n] (d : Nat) : W n := Fin.ofNat n (d % 16)
def side (d : Nat) : Bool := decide (16 ≤ d)

def feeTest (k : Nat) (p : N n) (M : Nat) (c : Cut) : Bool :=
  let i := index n c.2.1
  let j := index n c.2.2.1
  let e := side c.2.1
  let f := side c.2.2.1
  let g := gate n c.1
  let s := initial k i j e f
  let u := paid s (p ++ [g])
  let ws := c.2.2.2.2.map (index n)
  (s &&& allBits n != 0) &&
    decide (price i j e f < u.1 + ws.length) &&
    decide ws.Nodup &&
    ws.all (fun w => mixed (push M g) w && constant u.2 w c.2.2.2.1)

theorem feeSound (cost : Costs n k B) {p q : N n} {M : Nat}
    (matchRow : View n M = Image p (starts n k))
    (c : Cut) (test : feeTest k p M c = true)
    (ok : Collapses ((p ++ [gate n c.1]) ++ q) (starts n k))
    (cap : ((p ++ [gate n c.1]) ++ q).length ≤ B) : False := by
  rcases c with ⟨g,a,b,v,ws⟩
  let r := p ++ [gate n g]
  let i := index n a
  let j := index n b
  let s := initial k i j (side a) (side b)
  have eq : View n (push M (gate n g)) = Image r (starts n k) := by
    funext y
    apply propext
    rw [pushView,matchRow]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,hx,by unfold r; rw [runAppend];rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨_,hx,rfl⟩,by unfold r; rw [runAppend];rfl⟩
  simp only [feeTest,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,List.all_eq_true] at test
  obtain ⟨⟨⟨non,expensive⟩,nd⟩,all⟩ := test
  obtain ⟨lb,sub⟩ := pinLower cost i j (side a) (side b)
  have m : ∀ w ∈ ws.map (index n), Marked (Image r (starts n k)) (View n (paid s r).2) v w := by
    intro w hw
    obtain ⟨u,h⟩ := all w hw
    exact ⟨by rw [← eq]; exact witnessMixed u, fixedColumn h⟩
  have bad := feeLower r q _ s _ sub (notEmpty non) lb v _ nd m ok
  change price i j (side a) (side b) < (paid s r).1 + (ws.map (index n)).length at expensive
  change (r ++ q).length ≤ B at cap
  omega

#print axioms costs
#print axioms feeSound
end PinCuts

namespace Packed
open LayerCuts
variable {n k B : Nat} [NeZero n]

def checkNode (n k B : Nat) [NeZero n] (pairs : List Nat) (c i : Nat)
    (links short : List Link) (cuts : List PinCuts.Cut) : Bool :=
  let p := network n B c
  let M := eval (inputs n k) p
  let low := routes p false
  let high := routes p true
  mixed M (Fin.ofNat n i) &&
    (decide (B ≤ p.length) || pairs.all (fun z =>
      covered n M low high links short z || cuts.any (fun c => c.1 == z))) &&
    links.all (checkLink n k B (p.length+1) M false) &&
    short.all (checkLink n k B (p.length+1) M true) &&
    cuts.all (PinCuts.feeTest k p M)

theorem node {pairs : List Nat} (cost : PinCuts.Costs n k B) (full : Complete n pairs)
    (c i : Nat) (links short : List Link) (cuts : List PinCuts.Cut)
    (h : checkNode n k B pairs c i links short cuts = true)
    (kids : Required n k B links) : Excludes n k B c := by
  have lb := cost.core
  let p := network n B c
  let M := eval (inputs n k) p
  have exactRows : View n M = Image p (starts n k) := evalView _ _
  simp only [checkNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨mix,all⟩,strong⟩,weak⟩,fees⟩ := h
  have asc (a b : W n) (lt : a.val < b.val) (t : N n)
      (ok : Collapses ((p ++ [(a,b)]) ++ t) (starts n k))
      (cap : ((p ++ [(a,b)]) ++ t).length ≤ B) : False := by
    have best : ∀ r, Collapses r (starts n k) → ((p ++ [(a,b)]) ++ t).length ≤ r.length :=
      fun r good => Nat.le_trans cap (lb.basic r good)
    have u := usefulInShortest _ _ _ _ ok best
    rw [← exactRows] at u
    obtain ⟨z,hz,eq⟩ := full a b lt
    rcases all with done | all
    · change B ≤ p.length at done
      simp only [List.length_append,List.length_cons,List.length_nil] at cap
      omega
    have kept := all z hz
    simp only [covered,eq,Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true,
      beq_iff_eq] at kept
    rcases kept with ((((low | high) | bad) | ⟨l,hl,rfl⟩) | ⟨l,hl,rfl⟩) | ⟨c,hc,rfl⟩
    · exact over lb false exactRows u low ok cap
    · exact over lb true exactRows u high ok cap
    · change active M (a,b) = false at bad
      rw [activeOfUseful u] at bad
      contradiction
    · rw [← eq] at ok cap
      exact linked lb exactRows false l (strong l hl) (fun _ => requiredAt kids l hl) ok cap
    · rw [← eq] at ok cap
      exact linked lb exactRows true l (weak l hl) (by simp) ok cap
    · rw [← eq] at ok cap
      exact PinCuts.feeSound cost exactRows c (fees c hc) ok cap
  intro q cap ok
  change Collapses (p ++ q) (starts n k) at ok
  change (p ++ q).length ≤ B at cap
  cases q with
  | nil =>
    have v := witnessMixed mix
    rw [exactRows] at v
    obtain ⟨x,y,⟨u,hu,rfl⟩,⟨w,hw,rfl⟩,ne⟩ := v
    rw [List.append_nil] at ok
    exact ne (congrFun (ok u hu w hw) _)
  | cons g q =>
    rw [show p ++ g :: q = (p ++ [g]) ++ q by simp] at ok cap
    by_cases lt : g.1.val < g.2.val
    · exact asc _ _ lt q ok cap
    have best : ∀ r, Collapses r (starts n k) → ((p ++ [g]) ++ q).length ≤ r.length :=
      fun r good => Nat.le_trans cap (lb.basic r good)
    obtain ⟨x,_,u,v⟩ := usefulInShortest _ _ _ _ ok best true
    have ne : g.1.val ≠ g.2.val := fun e => by rw [Fin.ext e,v] at u; contradiction
    obtain ⟨q',len,works⟩ := reverseGate _ _ _ _ ok
    exact asc _ _ (by omega : g.2.val < g.1.val) q' works (by simpa [len] using cap)

end Packed

namespace PinCuts
open LayerCuts Packed PathBounds
variable {ι : Type} [DecidableEq ι]

abbrev Solved (n k B : Nat) [NeZero n] := Costs n k B → Excludes n k B 0
abbrev Nine := Solved 9 4 16
abbrev Eleven := Solved 11 5 22
abbrev Thirteen := Solved 13 6 28

private theorem twoOfSeven : Bound ι 7 2 10 := by
  have a : Bound ι 2 1 1 := by
    apply raiseBound 2 1 0 1 false (by decide) (by decide)
    intro _ _ _ _ _ _ _ _
    exact Nat.zero_le _
  have b : Bound ι 3 2 2 := raiseBound 3 2 1 1 true (by decide) (by decide) a
  have c : Bound ι 4 2 4 := raiseBound 4 2 2 2 false (by decide) (by decide) b
  have d : Bound ι 5 2 6 := raiseBound 5 2 4 2 false (by decide) (by decide) c
  have e : Bound ι 6 2 8 := raiseBound 6 2 6 2 false (by decide) (by decide) d
  exact raiseBound 7 2 8 2 false (by decide) (by decide) e

private theorem a8 : Bound ι 8 3 13 := threeStep 8 11 (by decide) (LiftSeven.base false)
private theorem m8 : Bound ι 8 4 14 :=
  three 8 4 11 (by decide) (LiftSeven.base true) (LiftSeven.base false)
private theorem a9 : Bound ι 9 3 15 := threeStep 9 13 (by decide) a8

theorem m9 (c : Nine) (dual : Bool) : Bound ι 9 (if dual then 5 else 4) 17 := by
  have en : EnumW 9 := by decide +kernel
  exact lift 17 en (atRoot (c (costs en (by decide) m8 a8
    (LiftSeven.base true) (LiftSeven.base false) twoOfSeven))) dual

private theorem m10 (c : Nine) : Bound ι 10 5 20 :=
  three 10 5 17 (by decide) (m9 c true) (m9 c false)
private theorem a10 (c : Nine) : Bound ι 10 4 19 :=
  raiseBound 10 4 17 2 false (by decide) (by decide) (m9 c false)
private theorem a11 (c : Nine) : Bound ι 11 4 21 :=
  raiseBound 11 4 19 2 false (by decide) (by decide) (a10 c)

theorem m11 (c : Nine) (d : Eleven) (dual : Bool) :
    Bound ι 11 (if dual then 6 else 5) 23 := by
  have en : EnumW 11 := by decide +kernel
  exact lift 23 en (atRoot (d (costs en (by decide) (m10 c) (a10 c)
    (m9 c true) (m9 c false) a9))) dual

private theorem m12 (c : Nine) (d : Eleven) : Bound ι 12 6 26 :=
  three 12 6 23 (by decide) (m11 c d true) (m11 c d false)
private theorem a12 (c : Nine) (d : Eleven) : Bound ι 12 5 25 :=
  raiseBound 12 5 23 2 false (by decide) (by decide) (m11 c d false)

theorem m13 (c : Nine) (d : Eleven) (e : Thirteen) : Bound ι 13 6 29 := by
  have en : EnumW 13 := by decide +kernel
  exact lift 29 en (atRoot (e (costs en (by decide) (m12 c d) (a12 c d)
    (m11 c d true) (m11 c d false) (a11 c)))) false

theorem plus27 (c : Nine) : Bound ι 13 6 27 := by
  have l11 : Bound ι 11 5 22 := raiseBound 11 5 20 2 false (by decide) (by decide) (m10 c)
  have h11 : Bound ι 11 6 22 := raiseBound 11 6 20 2 true (by decide) (by decide) (m10 c)
  have b12 : Bound ι 12 6 25 := three 12 6 22 (by decide) h11 l11
  exact raiseBound 13 6 25 2 false (by decide) (by decide) b12

theorem plus28 (c : Nine) (d : Eleven) : Bound ι 13 6 28 :=
  raiseBound 13 6 26 2 false (by decide) (by decide) (m12 c d)

#print axioms Packed.inputView
#print axioms Packed.pushView
#print axioms Packed.exchangeView
#print axioms Packed.evalView
#print axioms Packed.over
#print axioms Packed.node
#print axioms Packed.lift
#print axioms m9
#print axioms m11
#print axioms m13

end PinCuts
