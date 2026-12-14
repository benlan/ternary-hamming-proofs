import QFaces
namespace Seven
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 4000

abbrev T := W 3
abbrev Set7 := T → Bool
abbrev X := cube 3 7
abbrev Y := cube 3 6
abbrev masks := BinaryWalsh.words 7
abbrev U := BinaryWalsh.oneAt 7
def Cap (A B : Set7) := ∀ c ∈ X, B c = false → load 7 3 A c ≤ 14

theorem corr (A B : Set7) (sa : balancedSize 7 1 A) (sb : balancedSize 7 1 B)
    (cap : Cap A B) : 249318 ≤ inner 7 (mark 1 B) (ball 7 3 (mark 1 A)) := by
  let h := ball 7 3 (mark 1 A)
  have total : sum h X = 0 := by
    unfold h X; rw [ballSum,mean _ _ _ sa,Int.mul_zero]
  have outside (c) (hc : c ∈ X) (b : B c=false) : h c ≤ -57 := by
    unfold h; rw [markBall 7 3 1 A c hc]
    change 3 * load 7 3 A c - 1 * 99 ≤ -57
    have := cap c hc b; omega
  have point (x) (hx : x ∈ X) :
      2*h x + 171*ind (!(B x)) ≤ mark 1 B x*h x := by
    cases b : B x with
    | true => simp [mark,ind,b]
    | false => have := outside x hx b; simp [mark,ind,b]; omega
  have e := sum_le X _ _ point
  rw [sum_add,sum_scale,sum_scale,total] at e
  have v := outsideCount 7 1 B sb
  change 3 * sum (fun x=>ind (!(B x))) X = (3-1)*2187 at v
  have vn : sum (fun x=>ind (!(B x))) X = 1458 := by omega
  rw [vn] at e
  exact e

def energy (f : T→Int) (s : List Bool) := inner 7 (part 7 s f) (part 7 s f)
def first (f : T→Int) := sum (energy f) (masks.filter (fun s=>s.count true == 1))

theorem energyPos (f : T→Int) (s : List Bool) : 0 ≤ energy f s :=
  sumNonnegative X _ (fun x _=>BinaryWalsh.sq_nonneg (part 7 s f x))

theorem allEnergy (f : T→Int) : sum (energy f) masks = 4782969*inner 7 f f :=
  parseval 7 f f

theorem firstEq (f : T→Int) :
    first f = sum (fun i=>energy f (U i)) (List.range 7).reverse := by
  have e : masks.filter (fun s=>s.count true == 1) = (List.range 7).reverse.map U := by decide
  unfold first; rw [e,sum_map]

theorem filterEq {α} (l : List α) (p : α→Bool) (v : α→Int) :
    sum (fun x=>if p x then v x else 0) l = sum v (l.filter p) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases z:p x <;> simp [sum,z,ih]

theorem spectrum : ∀ s ∈ masks, s ≠ BinaryWalsh.zero 7 →
    eigen 3 s 3 * eigen 3 s 3 ≤ 900 + (if s.count true == 1 then 2700 else 0) := by
  decide +kernel

theorem localSq (v a b L : Int) (h : v*v ≤ L) :
    114*(v*(b*a)) ≤ 3249*(b*b) + L*(a*a) := by
  have e := BinaryWalsh.sq_nonneg (57*b-v*a)
  have d := Int.mul_nonneg (show 0 ≤ L-v*v by omega) (BinaryWalsh.sq_nonneg a)
  grind

theorem spectral (f g : T→Int) (hf : sum f X = 0) :
    114*(4782969*inner 7 g (ball 7 3 f)) ≤
    3249*(4782969*inner 7 g g) + 900*(4782969*inner 7 f f) + 2700*first f := by
  let p := fun s : List Bool => s.count true == 1
  have per (s) (hs : s ∈ masks) :
      114*(eigen 3 s 3*inner 7 (part 7 s g) (part 7 s f)) ≤
      3249*energy g s + 900*energy f s + 2700*(if p s then energy f s else 0) := by
    have h (x) (hx : x ∈ X) :
        114*(eigen 3 s 3*(part 7 s g x*part 7 s f x)) ≤
        3249*(part 7 s g x*part 7 s g x) +
        (900 + if p s then 2700 else 0)*(part 7 s f x*part 7 s f x) := by
      by_cases z : s = BinaryWalsh.zero 7
      · subst s; rw [zeroPart f x hx,hf]
        have := BinaryWalsh.sq_nonneg (part 7 (BinaryWalsh.zero 7) g x)
        simp only [Int.mul_zero,Int.add_zero]; omega
      · exact localSq _ _ _ _ (spectrum s hs z)
    have d := sum_le X _ _ h
    rw [sum_scale,sum_scale,sum_add,sum_scale,sum_scale] at d
    change 114*(eigen 3 s 3*inner 7 (part 7 s g) (part 7 s f)) ≤
      3249*energy g s + (900 + if p s then 2700 else 0)*energy f s at d
    cases eq:p s <;> simp only [eq, Bool.false_eq_true, ite_false, ite_true] at d ⊢ <;> omega
  have d := sum_le masks _ _ per
  rw [sum_scale,parsevalBall,sum_add,sum_add,sum_scale,sum_scale,sum_scale,
      allEnergy,allEnergy,filterEq] at d
  exact d

theorem lower (A B : Set7) (sa : balancedSize 7 1 A) (sb : balancedSize 7 1 B)
    (cap : Cap A B) : 308236*59049 ≤ first (mark 1 A) + 12991 := by
  have e := spectral (mark 1 A) (mark 1 B) (mean _ _ _ sa)
  rw [markSize _ _ _ sa,markSize _ _ _ sb] at e
  change 114*(4782969*inner 7 (mark 1 B) (ball 7 3 (mark 1 A))) ≤
    3249*(4782969*4374) + 900*(4782969*4374) + 2700*first (mark 1 A) at e
  have := corr A B sa sb cap
  omega
end Seven

